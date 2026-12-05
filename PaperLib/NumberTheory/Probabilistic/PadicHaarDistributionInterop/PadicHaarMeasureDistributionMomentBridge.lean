/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.CohenLenstra.PadicHaarMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Transform

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.Disc
import TauCeti.NumberTheory.Padics.Measure.Dirac
import TauCeti.NumberTheory.Padics.Measure.MahlerDuality
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
import TauCeti.Topology.ContinuousMap.FiberIndicator

/-!
# $p$-Adic Haar Measures, Matrix Euler Products, Volkenborn Moments, and Order-$0$ Distributions

This module bridges additive Haar probability measures on $\mathbb{Z}_p$ and $p$-adic matrix
spaces (`PaperLib.NumberTheory.CohenLenstra.padicIntHaarProb`, `padicMatrixHaarProb`) with locally
constant functions, Volkenborn Riemann averages, Mahler moments, and `TauCeti`'s locally analytic
distributions (`TauCeti.LocallyAnalyticDistribution`). All results are proved under standard Lean
axioms without `sorry` or custom axioms.

## Main declarations

* **Coset Haar measures and symmetries**:
  `NumberTheory.AmiceModifiedMahlerInterop.padicInt_coset_eq_preimage_toZModPow`,
  `padicInt_coset_eq_closedBall`, `padicInt_preimage_toZModPow_eq_closedBall`,
  `padicIntHaarProb_coset_eq_invPow`,
  `padicIntHaarProb_real_coset_eq_invPow`, `padicIntHaarProb_coset_add_left`,
  `padicIntHaarProb_unit_smul`, `padicIntHaarProb_pow_smul`.
* **Square and rectangular $p$-adic matrix Euler products**:
  `padicMatrixHaarProb_fullColSpan_eulerProd`, `padicRectMatrixHaarProb`,
  `measurable_rectMatrix_map_toZModPow`, `padicRectMatrixHaarProb_fullColRank_eulerProd`,
  `padicRectMatrixHaarProb_fullColRank_eq_zero_of_lt`.
* **Locally constant Haar/Volkenborn bridge and order-$0$ distribution comparison**:
  `padicRiemannAvg`, `exists_level_locallyConstant`,
  `padicHaar_locallyConstant_volterraMoment`, `tendsto_padicRiemannAvg_mahler`,
  `haarLevelMeasure`, `norm_toCLMEquiv_haarLevelMeasure`,
  `volkenbornDist`, `mem_range_ofMeasure_iff_bddAbove_coeff_amiceTransform`,
  `mem_range_ofMeasure_iff_bddAbove_stageSeminorm`,
  `volkenbornDist_notMem_range_ofMeasure`, `not_exists_abstractMeasure_padicHaar_ball`.
-/

public section

namespace NumberTheory.AmiceModifiedMahlerInterop

open PaperLib.NumberTheory.CohenLenstra MeasureTheory ProbabilityTheory Filter Topology
open TauCeti TauCeti.LocallyAnalyticDistribution
open scoped ENNReal NNReal AbstractMeasure Pointwise ZeroAtInfty

/-! ### 1. Private helpers -/

section PrivateHelpers

private lemma eq_uniformOn_univ_of_forall_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ν : Measure Ω)
    (h : ∀ x : Ω, ν {x} = (Fintype.card Ω : ℝ≥0∞)⁻¹) : ν = uniformOn Set.univ := by
  classical
  ext s _
  let sFin := s.toFinite.toFinset
  have h1 : ν s = (sFin.card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    rw [show s = ⋃ x ∈ sFin, ({x} : Set Ω) by ext x; simp [sFin],
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        fun _ _ ↦ .singleton _]
    simp_rw [h, Finset.sum_const, nsmul_eq_mul]
  rw [h1, uniformOn_univ, Measure.count_apply_finite s s.toFinite, div_eq_mul_inv]

private instance instMeasurableSingletonClassRectMatrix {m n α : Type*} [Countable m] [Countable n]
    [MeasurableSpace α] [MeasurableSingletonClass α] : MeasurableSingletonClass (Matrix m n α) :=
  ⟨fun A ↦ (show ({A} : Set (Matrix m n α)) = (Matrix.ofMeasurableEquiv m n α).symm ⁻¹'
        (Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ {A i j}) by ext B; simp [Matrix.ext_iff]) ▸
      (Matrix.ofMeasurableEquiv m n α).symm.measurable
        (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ .singleton _)⟩

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (M Q : ℕ) :
    ∑ k ∈ Finset.range (M * Q), g k =
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range Q, g (r + M * j) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (M * Q) r]

private lemma sum_range_pow_eq_sum_zmod {p : ℕ} [hp : Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (n : ℕ) (g : ℕ → M) :
    ∑ a ∈ Finset.range (p ^ n), g a = ∑ a : ZMod (p ^ n), g a.val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  exact Finset.sum_bij (fun a _ ↦ (a : ZMod (p ^ n))) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ h₁ _ h₂ e ↦ by
      have hv := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp h₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp h₂)] at hv)
    (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩)
    (fun a ha ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)])

private lemma sum_range_choose_eq (M m : ℕ) :
    ∑ k ∈ Finset.range M, k.choose m = M.choose (m + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma mul_mahler_succ {p : ℕ} [Fact p.Prime] (k : ℕ) (x : ℤ_[p]) :
    ((k + 1 : ℕ) : ℤ_[p]) * mahler (k + 1) x = x * mahler k (x - 1) := by
  have h := Ring.choose_smul_choose x (n := k + 1) (k := 1) (Nat.le_add_left 1 k)
  simpa only [Nat.choose_one_right, nsmul_eq_mul, ← mahler_apply, Ring.choose_one_right,
    Nat.cast_one, Nat.add_sub_cancel] using h

private lemma mahler_neg_one {p : ℕ} [Fact p.Prime] (k : ℕ) :
    mahler k (-1 : ℤ_[p]) = (-1 : ℤ_[p]) ^ k := by
  rw [mahler_apply, Ring.choose_neg', Ring.multichoose_one, Units.smul_def,
    Int.coe_negOnePow_natCast, zsmul_eq_mul, mul_one]
  push_cast
  rfl

private lemma padicInt_haar_comap_mulLeft {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] {c : ℤ_[p]} (hc : c ≠ 0) (s : Set ℤ_[p]) :
    padicIntHaarProb p (c • s) =
      padicIntHaarProb p (Set.range fun x : ℤ_[p] ↦ c * x) * padicIntHaarProb p s := by
  let f : ℤ_[p] →+ ℤ_[p] := AddMonoidHom.mulLeft c
  have hfm : MeasurableEmbedding f :=
    (continuous_const.mul continuous_id).isClosedEmbedding (fun _ _ h ↦ mul_left_cancel₀ hc h)
      |>.measurableEmbedding
  let ν : Measure ℤ_[p] := (padicIntHaarProb p).comap f
  have hinv : ν.IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap (padicIntHaarProb p) hfm
  have hfin : IsFiniteMeasure ν := ⟨by
    change (padicIntHaarProb p).comap f Set.univ < ⊤
    rw [hfm.comap_apply, Set.image_univ]
    exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  have huniq : ν = ν (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]) • padicIntHaarProb p := by
    simpa [padicIntHaarProb_def] using
      Measure.addHaarMeasure_unique ν (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p])
  have hcs : c • s = f '' s := by
    ext y; simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_image, f, AddMonoidHom.coe_mulLeft]
  have hν_s : ν s = padicIntHaarProb p (c • s) := hcs ▸ hfm.comap_apply (padicIntHaarProb p) s
  have hν_top : ν (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]) =
      padicIntHaarProb p (Set.range fun x : ℤ_[p] ↦ c * x) := by
    rw [TopologicalSpace.PositiveCompacts.coe_top, hfm.comap_apply, Set.image_univ]; rfl
  simpa only [smul_apply, smul_eq_mul, hν_s,
    hν_top] using congrArg (fun μ : Measure ℤ_[p] ↦ μ s) huniq

private lemma abstractMeasure_sum_apply {ι X K : Type*} [TopologicalSpace X] [NormedField K]
    (s : Finset ι) (μ : ι → AbstractMeasure X K K) (f : C(X, K)) :
    (∑ i ∈ s, μ i) f = ∑ i ∈ s, μ i f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← AbstractMeasure.coe_toCLMEquiv, map_zero,
      zero_apply]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

end PrivateHelpers

/-! ### 2. Clopen ball and coset Haar measures, translation invariance, and scaling laws -/

section CosetHaarMeasures

variable {p : ℕ} [hp : Fact p.Prime]

/-- A coset `a + p^n ℤ_p` equals the fiber of `PadicInt.toZModPow n` at `a`. -/
theorem padicInt_coset_eq_preimage_toZModPow (n : ℕ) (a : ℤ_[p]) :
    {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a} =
      PadicInt.toZModPow n ⁻¹' {PadicInt.toZModPow n a} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  rw [← PadicInt.toZModPow_eq_iff_dvd_sub, eq_comm]

/-- A coset `a + p^n ℤ_p` equals the closed ultrametric ball of radius `p^(-n)` around `a`. -/
theorem padicInt_coset_eq_closedBall (n : ℕ) (a : ℤ_[p]) :
    {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a} = Metric.closedBall a ((p : ℝ) ^ (-(n : ℤ))) := by
  ext x; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

/-- Every fiber of `PadicInt.toZModPow n` equals the closed ultrametric ball of radius
`p^(-n)`. -/
theorem padicInt_preimage_toZModPow_eq_closedBall (n : ℕ) (a : ℤ_[p]) :
    PadicInt.toZModPow n ⁻¹' {PadicInt.toZModPow n a} =
      Metric.closedBall a ((p : ℝ) ^ (-(n : ℤ))) := by
  rw [← padicInt_coset_eq_preimage_toZModPow, padicInt_coset_eq_closedBall]

/-- Every coset `a + p^n ℤ_p` is clopen in `ℤ_[p]`. -/
theorem isClopen_padicInt_coset (n : ℕ) (a : ℤ_[p]) :
    IsClopen {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a} := by
  rw [padicInt_coset_eq_closedBall]
  exact ⟨Metric.isClosed_closedBall, IsUltrametricDist.isOpen_closedBall a
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))⟩

/-- Every coset `a + p^n ℤ_p` is measurable in `ℤ_[p]`. -/
theorem measurableSet_padicInt_coset [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]]
    (n : ℕ) (a : ℤ_[p]) : MeasurableSet {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a} :=
  (isClopen_padicInt_coset n a).isOpen.measurableSet

/-- **Haar probability of a $p$-adic coset**: `(padicIntHaarProb p) (a + p^n ℤ_p) = (p^n)⁻¹`. -/
@[simp]
theorem padicIntHaarProb_coset_eq_invPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) (a : ℤ_[p]) :
    padicIntHaarProb p {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a} = ((p : ℝ≥0∞) ^ n)⁻¹ := by
  rw [padicInt_coset_eq_preimage_toZModPow,
    ← Measure.map_apply (measurable_toZModPow p n) (.singleton _)]
  exact map_toZModPow_padicIntHaarProb_singleton p n (PadicInt.toZModPow n a)

/-- Real-valued Haar probability of a coset `a + p^n ℤ_p`. -/
@[simp]
theorem padicIntHaarProb_real_coset_eq_invPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) (a : ℤ_[p]) :
    (padicIntHaarProb p).real {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a} = ((p : ℝ) ^ n)⁻¹ := by
  rw [Measure.real_def, padicIntHaarProb_coset_eq_invPow, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- Haar probability of a closed ultrametric ball `Metric.closedBall a (p ^ (-n))`. -/
theorem padicIntHaarProb_closedBall_eq_invPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) (a : ℤ_[p]) :
    padicIntHaarProb p (Metric.closedBall a ((p : ℝ) ^ (-(n : ℤ)))) = ((p : ℝ≥0∞) ^ n)⁻¹ := by
  rw [← padicInt_coset_eq_closedBall, padicIntHaarProb_coset_eq_invPow]

/-- Real-valued Haar probability of `Metric.closedBall a (p ^ (-n))`. -/
theorem padicIntHaarProb_real_closedBall_eq_invPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) (a : ℤ_[p]) :
    (padicIntHaarProb p).real (Metric.closedBall a ((p : ℝ) ^ (-(n : ℤ)))) =
      ((p : ℝ) ^ n)⁻¹ := by
  rw [← padicInt_coset_eq_closedBall, padicIntHaarProb_real_coset_eq_invPow]

/-- Haar probability of any residue fiber `PadicInt.toZModPow n ⁻¹' {a₀}`. -/
@[simp]
theorem padicIntHaarProb_toZModPow_fiber_eq_invPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) (a₀ : ZMod (p ^ n)) :
    padicIntHaarProb p (PadicInt.toZModPow n ⁻¹' {a₀}) = ((p : ℝ≥0∞) ^ n)⁻¹ := by
  rw [← Measure.map_apply (measurable_toZModPow p n) (.singleton _)]
  exact map_toZModPow_padicIntHaarProb_singleton p n a₀

/-- Real-valued Haar probability of any residue fiber `PadicInt.toZModPow n ⁻¹' {a₀}`. -/
@[simp]
theorem padicIntHaarProb_real_toZModPow_fiber_eq_invPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) (a₀ : ZMod (p ^ n)) :
    (padicIntHaarProb p).real (PadicInt.toZModPow n ⁻¹' {a₀}) = ((p : ℝ) ^ n)⁻¹ := by
  rw [Measure.real_def, padicIntHaarProb_toZModPow_fiber_eq_invPow, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- Coset translation invariance of `padicIntHaarProb p`. -/
theorem padicIntHaarProb_coset_add_left [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) (b a : ℤ_[p]) :
    padicIntHaarProb p {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - (b + a)} =
      padicIntHaarProb p {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a} := by
  rw [padicIntHaarProb_coset_eq_invPow, padicIntHaarProb_coset_eq_invPow]

/-- General left-translation preimage invariance of `padicIntHaarProb p`. -/
theorem padicIntHaarProb_preimage_add [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (b : ℤ_[p]) (s : Set ℤ_[p]) :
    padicIntHaarProb p ((fun x : ℤ_[p] ↦ b + x) ⁻¹' s) = padicIntHaarProb p s :=
  measure_preimage_add (padicIntHaarProb p) b s

/-- Preimage translation invariance of `padicIntHaarProb p` on cosets `a + p^n ℤ_p`. -/
theorem padicIntHaarProb_preimage_add_coset [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) (b a : ℤ_[p]) :
    padicIntHaarProb p ((fun x : ℤ_[p] ↦ b + x) ⁻¹' {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a}) =
      padicIntHaarProb p {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a} :=
  padicIntHaarProb_preimage_add b _

/-- Fiber translation invariance for `PadicInt.toZModPow`. -/
theorem padicIntHaarProb_toZModPow_fiber_add [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) (b₀ a₀ : ZMod (p ^ n)) :
    padicIntHaarProb p (PadicInt.toZModPow n ⁻¹' {b₀ + a₀}) =
      padicIntHaarProb p (PadicInt.toZModPow n ⁻¹' {a₀}) := by
  rw [padicIntHaarProb_toZModPow_fiber_eq_invPow, padicIntHaarProb_toZModPow_fiber_eq_invPow]

/-- Multiplication by any $p$-adic unit `u : ℤ_[p]ˣ` preserves `padicIntHaarProb p`. -/
theorem padicIntHaarProb_unit_smul [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (u : ℤ_[p]ˣ) (s : Set ℤ_[p]) :
    padicIntHaarProb p ((u : ℤ_[p]) • s) = padicIntHaarProb p s := by
  have hrange : Set.range (fun x : ℤ_[p] ↦ (u : ℤ_[p]) * x) = Set.univ := by
    ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * y, ?_⟩⟩
    change (u : ℤ_[p]) * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * y) = y
    simp [← mul_assoc]
  rw [padicInt_haar_comap_mulLeft u.ne_zero s, hrange, measure_univ, one_mul]

/-- Coset scaling invariance under a $p$-adic unit `u : ℤ_[p]ˣ`. -/
theorem padicIntHaarProb_coset_unit_smul [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (u : ℤ_[p]ˣ) (n : ℕ) (a : ℤ_[p]) :
    padicIntHaarProb p ((u : ℤ_[p]) • {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a}) =
      padicIntHaarProb p {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a} :=
  padicIntHaarProb_unit_smul u _

/-- Scaling a set by `p^k` scales its `padicIntHaarProb p` measure by `(p^k)⁻¹`. -/
theorem padicIntHaarProb_pow_smul [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (k : ℕ) (s : Set ℤ_[p]) :
    padicIntHaarProb p (((p : ℤ_[p]) ^ k) • s) = ((p : ℝ≥0∞) ^ k)⁻¹ * padicIntHaarProb p s := by
  have hpk : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hrange : Set.range (fun x : ℤ_[p] ↦ (p : ℤ_[p]) ^ k * x) =
      {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x - 0} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq, sub_zero, dvd_iff_exists_eq_mul_right,
      eq_comm]
  rw [padicInt_haar_comap_mulLeft hpk s, hrange, padicIntHaarProb_coset_eq_invPow]

/-- Scaling a coset `a + p^n ℤ_p` by `p^k` gives Haar measure `(p ^ (n + k))⁻¹`. -/
theorem padicIntHaarProb_coset_pow_smul [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (k n : ℕ) (a : ℤ_[p]) :
    padicIntHaarProb p (((p : ℤ_[p]) ^ k) • {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x - a}) =
      ((p : ℝ≥0∞) ^ (n + k))⁻¹ := by
  have htop_k : (p : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  have htop_n : (p : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  rw [padicIntHaarProb_pow_smul, padicIntHaarProb_coset_eq_invPow,
    ← ENNReal.mul_inv (Or.inr htop_n) (Or.inl htop_k), ← pow_add, add_comm k n]

/-- Real-valued `p^k`-scaling law for `padicIntHaarProb p`. -/
theorem padicIntHaarProb_real_pow_smul [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (k : ℕ) (s : Set ℤ_[p]) :
    (padicIntHaarProb p).real (((p : ℤ_[p]) ^ k) • s) =
      ((p : ℝ) ^ k)⁻¹ * (padicIntHaarProb p).real s := by
  rw [Measure.real_def, padicIntHaarProb_pow_smul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, Measure.real_def]

end CosetHaarMeasures

/-! ### 3. Full-rank square and rectangular $p$-adic matrix Euler products -/

section MatrixEulerProducts

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Square full-column-span Euler product**:
`(padicMatrixHaarProb p n).real {B | padicMatrixColSpan B = ⊤} = ∏ j < n, (1 - p^(j - n))`. -/
theorem padicMatrixHaarProb_fullColSpan_eulerProd [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) :
    (padicMatrixHaarProb p n).real {B | padicMatrixColSpan B = ⊤} =
      ∏ j ∈ Finset.range n, (1 - (p : ℝ) ^ ((j : ℤ) - n)) := by
  have htop : (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p])).toAddSubgroup.index = p ^ 0 := by
    rw [Submodule.top_toAddSubgroup, AddSubgroup.index_top, pow_zero]
  have h := padicMatrixHaarProb_real_colSpan_eq p (n := n) (m := 0) htop
  simp only [pow_zero, inv_one, one_pow, one_mul] at h
  rw [h, ← Finset.prod_range_reflect (fun j ↦ 1 - ((p : ℝ) ^ (j + 1))⁻¹) n]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  rw [show n - 1 - j + 1 = n - j by omega, ← zpow_natCast, ← zpow_neg,
    show -(n - j : ℕ) = (j : ℤ) - n by rw [Nat.cast_sub hjn.le]; ring]

/-- Equivalence between `∏ j < n, (1 - p^(j - n))` and `∏ j < n, (1 - (p^(j + 1))⁻¹)`. -/
theorem padicMatrixHaarProb_fullColSpan_eq_invPow_eulerProd [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (n : ℕ) :
    (padicMatrixHaarProb p n).real {B | padicMatrixColSpan B = ⊤} =
      ∏ j ∈ Finset.range n, (1 - ((p : ℝ) ^ (j + 1))⁻¹) := by
  have htop : (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p])).toAddSubgroup.index = p ^ 0 := by
    rw [Submodule.top_toAddSubgroup, AddSubgroup.index_top, pow_zero]
  simpa using padicMatrixHaarProb_real_colSpan_eq p (n := n) (m := 0) htop

/-- Equivalent determinant-unit formulation of `padicMatrixHaarProb_fullColSpan_eulerProd`. -/
theorem padicMatrixHaarProb_isUnit_det_toZMod_eulerProd [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n : ℕ) :
    (padicMatrixHaarProb p n).real
        {B : Matrix (Fin n) (Fin n) ℤ_[p] | IsUnit (B.map PadicInt.toZMod).det} =
      ∏ j ∈ Finset.range n, (1 - (p : ℝ) ^ ((j : ℤ) - n)) := by
  rw [show {B : Matrix (Fin n) (Fin n) ℤ_[p] | IsUnit (B.map PadicInt.toZMod).det} =
      {B | padicMatrixColSpan B = ⊤} by
    ext B; exact (padicMatrixColSpan_eq_top_iff_isUnit_toZMod_det B).symm]
  exact padicMatrixHaarProb_fullColSpan_eulerProd n

/-- Positivity of the square full-column-span probability. -/
theorem padicMatrixHaarProb_fullColSpan_pos [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ) :
    0 < (padicMatrixHaarProb p n).real {B | padicMatrixColSpan B = ⊤} := by
  rw [padicMatrixHaarProb_fullColSpan_eq_invPow_eulerProd]
  exact Finset.prod_pos fun j _ ↦ sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (mod_cast hp.out.one_lt) (Nat.succ_ne_zero j)))

end

/-- Normalized additive Haar probability measure on rectangular $n \times k$ matrices over
$\mathbb{Z}_p$. -/
noncomputable def padicRectMatrixHaarProb (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (n k : ℕ) : Measure (Matrix (Fin n) (Fin k) ℤ_[p]) :=
  (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ padicIntHaarProb p).map
    (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℤ_[p])

/-- Definitional unfolding of `padicRectMatrixHaarProb`. -/
theorem padicRectMatrixHaarProb_def (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (n k : ℕ) :
    padicRectMatrixHaarProb p n k =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ padicIntHaarProb p).map
        (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℤ_[p]) := by
  rw [padicRectMatrixHaarProb]

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- At `k = n`, `padicRectMatrixHaarProb p n n` agrees with `padicMatrixHaarProb p n`. -/
theorem padicRectMatrixHaarProb_self [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n : ℕ) :
    padicRectMatrixHaarProb p n n = padicMatrixHaarProb p n := by
  rw [padicRectMatrixHaarProb_def, padicMatrixHaarProb_def]

/-- `padicRectMatrixHaarProb p n k` is a probability measure on $M_{n \times k}(\mathbb{Z}_p)$. -/
instance instIsProbabilityMeasurePadicRectMatrixHaarProb [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (n k : ℕ) : IsProbabilityMeasure (padicRectMatrixHaarProb p n k) :=
  ⟨by rw [padicRectMatrixHaarProb_def,
        Measure.map_apply (Matrix.ofMeasurableEquiv _ _ _).measurable .univ,
        Set.preimage_univ, measure_univ]⟩

/-- Entrywise reduction modulo $p^m$ on rectangular matrices $M_{n \times k}(\mathbb{Z}_p)$ is
measurable. -/
theorem measurable_rectMatrix_map_toZModPow [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]]
    (n k m : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin k) ℤ_[p] ↦ M.map (PadicInt.toZModPow m)) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ (measurable_toZModPow p m).comp Matrix.measurable_apply

/-- Entrywise reduction modulo $p$ on rectangular matrices $M_{n \times k}(\mathbb{Z}_p)$ is
measurable. -/
theorem measurable_rectMatrix_map_toZMod [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]]
    (n k : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin k) ℤ_[p] ↦ M.map PadicInt.toZMod) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ fun s _ ↦
    ((isOpen_discrete s).preimage PadicInt.continuous_toZMod).measurableSet.preimage
      Matrix.measurable_apply

/-- Pushing `padicRectMatrixHaarProb p n k` forward along mod-$p^m$ reduction assigns measure
$(p^m)^{-nk}$ to every singleton matrix. -/
theorem map_toZModPow_padicRectMatrixHaarProb_singleton [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (n k m : ℕ) (A₀ : Matrix (Fin n) (Fin k) (ZMod (p ^ m))) :
    (padicRectMatrixHaarProb p n k).map (fun M ↦ M.map (PadicInt.toZModPow m)) {A₀} =
      (((p : ℝ≥0∞) ^ m) ^ (n * k))⁻¹ := by
  have hm := measurable_rectMatrix_map_toZModPow (p := p) n k m
  have he := (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℤ_[p]).measurable
  rw [padicRectMatrixHaarProb_def, Measure.map_map hm he,
    Measure.map_apply (hm.comp he) (.singleton A₀),
    show ((fun M : Matrix (Fin n) (Fin k) ℤ_[p] ↦ M.map (PadicInt.toZModPow m)) ∘
          ⇑(Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℤ_[p])) ⁻¹' {A₀} =
        Set.univ.pi fun i : Fin n ↦ Set.univ.pi fun j : Fin k ↦
          (PadicInt.toZModPow m) ⁻¹' {A₀ i j} by
      ext g; simp only [Set.mem_preimage, Function.comp_apply, Matrix.coe_ofMeasurableEquiv,
        Set.mem_singleton_iff, Set.mem_univ_pi]
      exact ⟨fun h i j ↦ by rw [← h]; rfl, fun h ↦ Matrix.ext fun i j ↦ h i j⟩, Measure.pi_pi]
  simp_rw [Measure.pi_pi, padicIntHaarProb_toZModPow_fiber_eq_invPow, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  rw [← pow_mul ((p : ℝ≥0∞)⁻¹ ^ m) k n, mul_comm k n]

/-- Pushing `padicRectMatrixHaarProb p n k` forward along mod-$p^m$ reduction yields the uniform
probability measure on $M_{n \times k}(\mathbb{Z}/p^m\mathbb{Z})$. -/
theorem map_toZModPow_padicRectMatrixHaarProb [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n k m : ℕ) :
    (padicRectMatrixHaarProb p n k).map (fun M ↦ M.map (PadicInt.toZModPow m)) =
      uniformOn Set.univ := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  refine eq_uniformOn_univ_of_forall_singleton _ fun A₀ ↦ ?_
  rw [map_toZModPow_padicRectMatrixHaarProb_singleton, show Fintype.card
      (Matrix (Fin n) (Fin k) (ZMod (p ^ m))) = (p ^ m) ^ (n * k) by
    change Fintype.card (Fin n → Fin k → ZMod (p ^ m)) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul, mul_comm k n], Nat.cast_pow, Nat.cast_pow]

/-- Pushing `padicRectMatrixHaarProb p n k` forward along mod-$p$ reduction assigns measure
$p^{-nk}$ to every singleton matrix in $M_{n \times k}(\mathbb{Z}/p\mathbb{Z})$. -/
theorem map_toZMod_padicRectMatrixHaarProb_singleton [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n k : ℕ) (A₀ : Matrix (Fin n) (Fin k) (ZMod p)) :
    (padicRectMatrixHaarProb p n k).map (fun M ↦ M.map PadicInt.toZMod) {A₀} =
      ((p : ℝ≥0∞) ^ (n * k))⁻¹ := by
  have hm := measurable_rectMatrix_map_toZMod (p := p) n k
  have he := (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℤ_[p]).measurable
  have hfib (a₀ : ZMod p) :
      padicIntHaarProb p (PadicInt.toZMod ⁻¹' {a₀}) = ((p : ℝ≥0∞) ^ 1)⁻¹ := by
    rw [show (PadicInt.toZMod ⁻¹' {a₀} : Set ℤ_[p]) =
        {x : ℤ_[p] | (p : ℤ_[p]) ^ 1 ∣ x - (a₀.val : ℤ_[p])} by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, pow_one,
        ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_natCast, ZMod.natCast_zmod_val,
        sub_eq_zero], padicIntHaarProb_coset_eq_invPow]
  rw [padicRectMatrixHaarProb_def, Measure.map_map hm he,
    Measure.map_apply (hm.comp he) (.singleton A₀),
    show ((fun M : Matrix (Fin n) (Fin k) ℤ_[p] ↦ M.map PadicInt.toZMod) ∘
          ⇑(Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℤ_[p])) ⁻¹' {A₀} =
        Set.univ.pi fun i : Fin n ↦ Set.univ.pi fun j : Fin k ↦
          PadicInt.toZMod ⁻¹' {A₀ i j} by
      ext g; simp only [Set.mem_preimage, Function.comp_apply, Matrix.coe_ofMeasurableEquiv,
        Set.mem_singleton_iff, Set.mem_univ_pi]
      exact ⟨fun h i j ↦ by rw [← h]; rfl, fun h ↦ Matrix.ext fun i j ↦ h i j⟩, Measure.pi_pi]
  simp_rw [Measure.pi_pi, hfib, pow_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.inv_pow, ← pow_mul, mul_comm k n]

/-- Pushing `padicRectMatrixHaarProb p n k` forward along mod-$p$ reduction yields the uniform
probability measure on $M_{n \times k}(\mathbb{Z}/p\mathbb{Z})$. -/
theorem map_toZMod_padicRectMatrixHaarProb [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n k : ℕ) :
    (padicRectMatrixHaarProb p n k).map (fun M ↦ M.map PadicInt.toZMod) = uniformOn Set.univ := by
  refine eq_uniformOn_univ_of_forall_singleton _ fun A₀ ↦ ?_
  rw [map_toZMod_padicRectMatrixHaarProb_singleton, show Fintype.card
      (Matrix (Fin n) (Fin k) (ZMod p)) = p ^ (n * k) by
    change Fintype.card (Fin n → Fin k → ZMod p) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul, mul_comm k n], Nat.cast_pow]

private lemma injective_snoc_iff {F : Type*} [Field F] {n k : ℕ}
    (M₀ : Matrix (Fin n) (Fin k) F) (v : Fin n → F) :
    Function.Injective (Matrix.mulVecLin (Matrix.of fun i ↦ Fin.snoc (M₀ i) (v i))) ↔
      Function.Injective (Matrix.mulVecLin M₀) ∧ v ∉ LinearMap.range (Matrix.mulVecLin M₀) := by
  let M : Matrix (Fin n) (Fin (k + 1)) F := Matrix.of fun i ↦ Fin.snoc (M₀ i) (v i)
  have hmulVec (x₀ : Fin k → F) (c : F) : M.mulVec (Fin.snoc x₀ c) = M₀.mulVec x₀ + c • v := by
    ext i; simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.of_apply,
      Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · intro hM
    refine ⟨fun x y hxy ↦ ?_, ?_⟩
    · have heq := hM (show Matrix.mulVecLin M (Fin.snoc x 0) = Matrix.mulVecLin M (Fin.snoc y 0) by
        simp only [Matrix.mulVecLin_apply, hmulVec, zero_smul, add_zero]
        simpa [Matrix.mulVecLin_apply] using hxy)
      ext j; simpa using congr_fun heq j.castSucc
    · rintro ⟨x₀, hx₀⟩
      have h0 : Matrix.mulVecLin M (Fin.snoc x₀ (-1)) = Matrix.mulVecLin M 0 := by
        rw [map_zero, Matrix.mulVecLin_apply, hmulVec, show M₀.mulVec x₀ = v from hx₀]
        ext i; simp
      have hne := congr_fun (hM h0) (Fin.last k); simp at hne
  · rintro ⟨hM₀, hv⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hsnoc : x = Fin.snoc (Fin.init x) (x (Fin.last k)) := (Fin.snoc_init_self x).symm
    rw [hsnoc, Matrix.mulVecLin_apply, hmulVec] at hx
    have hlast : x (Fin.last k) = 0 := by
      by_contra hc; apply hv; refine ⟨-(x (Fin.last k))⁻¹ • Fin.init x, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]; ext i
      have hi := congr_fun hx i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      rw [eq_neg_of_add_eq_zero_left hi, neg_mul, mul_neg, neg_neg, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]
    rw [hlast, zero_smul, add_zero] at hx
    have hinit : Fin.init x = 0 := hM₀ (by simpa [Matrix.mulVecLin_apply] using hx)
    rw [hsnoc, hinit, hlast]; ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j

end

/-- **Exact count of full-column-rank $n \times k$ matrices over $\mathbb{F}_p$**: for $k \le n$,
the number of $n \times k$ matrices over $\mathbb{Z}/p\mathbb{Z}$ with injective `mulVecLin` is
$\prod_{j=0}^{k-1} (p^n - p^j)$. -/
theorem card_injective_mulVecLin_zmod (p n : ℕ) [hp : Fact p.Prime] :
    ∀ k ≤ n,
      Nat.card {M : Matrix (Fin n) (Fin k) (ZMod p) // Function.Injective (Matrix.mulVecLin M)} =
        ∏ j ∈ Finset.range k, (p ^ n - p ^ j)
  | 0, _ => by
    have : Unique {M : Matrix (Fin n) (Fin 0) (ZMod p) //
        Function.Injective (Matrix.mulVecLin M)} :=
      ⟨⟨⟨0, Function.injective_of_subsingleton _⟩⟩,
        fun a ↦ Subtype.ext (Matrix.ext fun _ j ↦ Fin.elim0 j)⟩
    rw [Finset.prod_range_zero, Nat.card_unique]
  | k + 1, hkn => by
    classical
    let S (r : ℕ) :=
      {M : Matrix (Fin n) (Fin r) (ZMod p) // Function.Injective (Matrix.mulVecLin M)}
    let Minit : Matrix (Fin n) (Fin (k + 1)) (ZMod p) → Matrix (Fin n) (Fin k) (ZMod p) :=
      fun M ↦ Matrix.of fun i j ↦ M i j.castSucc
    let Mlast : Matrix (Fin n) (Fin (k + 1)) (ZMod p) → (Fin n → ZMod p) :=
      fun M i ↦ M i (Fin.last k)
    let Mjoin : Matrix (Fin n) (Fin k) (ZMod p) → (Fin n → ZMod p) →
        Matrix (Fin n) (Fin (k + 1)) (ZMod p) :=
      fun M₀ v ↦ Matrix.of fun i ↦ Fin.snoc (M₀ i) (v i)
    have hMjoin_init (M₀ : Matrix (Fin n) (Fin k) (ZMod p)) (v : Fin n → ZMod p) :
        Minit (Mjoin M₀ v) = M₀ := by ext i j; simp [Minit, Mjoin]
    have hMjoin_last (M₀ : Matrix (Fin n) (Fin k) (ZMod p)) (v : Fin n → ZMod p) :
        Mlast (Mjoin M₀ v) = v := by ext i; simp [Mlast, Mjoin]
    let E : S (k + 1) ≃
        Σ M₀ : S k, {v : Fin n → ZMod p // v ∉ LinearMap.range (Matrix.mulVecLin M₀.1)} :=
      { toFun := fun ⟨M, hM⟩ ↦
          have hsnoc : Mjoin (Minit M) (Mlast M) = M :=
            Matrix.ext fun i j ↦ Fin.lastCases (by simp [Mjoin, Mlast])
              (by intro r; simp [Mjoin, Minit]) j
          have hpair := (injective_snoc_iff (Minit M) (Mlast M)).mp (by convert hM)
          ⟨⟨Minit M, hpair.1⟩, ⟨Mlast M, hpair.2⟩⟩
        invFun := fun ⟨⟨M₀, hM₀⟩, ⟨v, hv⟩⟩ ↦
          ⟨Mjoin M₀ v, (injective_snoc_iff M₀ v).mpr ⟨hM₀, hv⟩⟩
        left_inv := fun ⟨M, _⟩ ↦ Subtype.ext <| Matrix.ext fun i j ↦
          Fin.lastCases (by simp [Mjoin, Mlast]) (by intro r; simp [Mjoin, Minit]) j
        right_inv := fun ⟨⟨M₀, hM₀⟩, ⟨v, hv⟩⟩ ↦ by
          have h1 : (⟨Minit (Mjoin M₀ v), ((injective_snoc_iff (Minit (Mjoin M₀ v))
              (Mlast (Mjoin M₀ v))).mp (by simpa [hMjoin_init, hMjoin_last] using
                (injective_snoc_iff M₀ v).mpr ⟨hM₀, hv⟩)).1⟩ : S k) = ⟨M₀, hM₀⟩ :=
            Subtype.ext (hMjoin_init M₀ v)
          refine Sigma.ext h1 ?_
          rw [Subtype.heq_iff_coe_eq]
          · exact hMjoin_last M₀ v
          · intro w; rw [congrArg Subtype.val h1] }
    have hfib (M₀ : S k) :
        Nat.card {v : Fin n → ZMod p // v ∉ LinearMap.range (Matrix.mulVecLin M₀.1)} =
          p ^ n - p ^ k := by
      let R := LinearMap.range (Matrix.mulVecLin M₀.1)
      have hR_card : Nat.card R = p ^ k := by
        rw [Nat.card_congr (LinearEquiv.ofInjective (Matrix.mulVecLin M₀.1) M₀.2).toEquiv.symm,
          Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      have htot := Nat.card_congr (Equiv.Set.sumCompl (R : Set (Fin n → ZMod p)))
      rw [Nat.card_sum, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at htot
      change Nat.card R + Nat.card {v : Fin n → ZMod p // v ∉ R} = p ^ n at htot
      rw [hR_card] at htot
      exact (Nat.sub_eq_of_eq_add (htot.symm.trans (add_comm (p ^ k) _))).symm
    rw [Nat.card_congr E, Nat.card_sigma]
    simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    change Nat.card {M : Matrix (Fin n) (Fin k) (ZMod p) //
        Function.Injective (Matrix.mulVecLin M)} * (p ^ n - p ^ k) = _
    rw [card_injective_mulVecLin_zmod p n k (Nat.le_of_succ_le hkn), Finset.prod_range_succ]

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Rectangular full-column-rank Euler product**: for $k \le n$, the probability that
`M.map PadicInt.toZMod` has injective `mulVecLin` is `∏ j < k, (1 - p^(j - n))`. -/
theorem padicRectMatrixHaarProb_fullColRank_eulerProd [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {n k : ℕ} (hkn : k ≤ n) :
    (padicRectMatrixHaarProb p n k).real
        {M | Function.Injective (Matrix.mulVecLin (M.map PadicInt.toZMod))} =
      ∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ ((j : ℤ) - n)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  let S : Set (Matrix (Fin n) (Fin k) (ZMod p)) :=
    {A | Function.Injective (Matrix.mulVecLin A)}
  have hpre : {M : Matrix (Fin n) (Fin k) ℤ_[p] |
      Function.Injective (Matrix.mulVecLin (M.map PadicInt.toZMod))} =
      (fun M : Matrix (Fin n) (Fin k) ℤ_[p] ↦ M.map PadicInt.toZMod) ⁻¹' S := rfl
  rw [hpre, Measure.real_def, ← Measure.map_apply (measurable_rectMatrix_map_toZMod (p := p) n k)
      S.toFinite.countable.measurableSet, map_toZMod_padicRectMatrixHaarProb, uniformOn_univ]
  classical
  rw [Measure.count_apply_finite S S.toFinite, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Set.Finite.card_toFinset]
  have hS_fin : (Fintype.card ↑S : ℝ) =
      ∏ j ∈ Finset.range k, ((p : ℝ) ^ n - (p : ℝ) ^ j) := by
    rw [← Nat.card_eq_fintype_card]
    change (Nat.card {A : Matrix (Fin n) (Fin k) (ZMod p) //
      Function.Injective (Matrix.mulVecLin A)} : ℝ) = _
    rw [card_injective_mulVecLin_zmod p n k hkn, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j hj ↦ by
      have hjn : j ≤ n := (Finset.mem_range.mp hj).le.trans hkn
      rw [Nat.cast_sub (Nat.pow_le_pow_right hp.out.pos hjn), Nat.cast_pow, Nat.cast_pow]
  have htot_card : (Fintype.card (Matrix (Fin n) (Fin k) (ZMod p)) : ℝ) =
      ∏ _j ∈ Finset.range k, (p : ℝ) ^ n := by
    change (Fintype.card (Fin n → Fin k → ZMod p) : ℝ) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_pow, Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul,
      mul_comm k n]
  rw [hS_fin, htot_card, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpn0 : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n hp_pos.ne'
  rw [sub_div, div_self hpn0, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hp_pos.ne']

/-- When $n < k$, no $n \times k$ matrix over $\mathbb{Z}/p\mathbb{Z}$ has injective `mulVecLin`,
so the full-column-rank probability vanishes. -/
theorem padicRectMatrixHaarProb_fullColRank_eq_zero_of_lt [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] {n k : ℕ} (hnk : n < k) :
    (padicRectMatrixHaarProb p n k).real
        {M | Function.Injective (Matrix.mulVecLin (M.map PadicInt.toZMod))} = 0 := by
  have hempty : {M : Matrix (Fin n) (Fin k) ℤ_[p] |
      Function.Injective (Matrix.mulVecLin (M.map PadicInt.toZMod))} = ∅ := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle; omega
  rw [hempty, measureReal_empty]

/-- Consistency of rectangular full-column-rank probability at $k = n$ with the square
full-column-span Euler product. -/
theorem padicRectMatrixHaarProb_self_fullColRank_eq_fullColSpan [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (n : ℕ) :
    (padicRectMatrixHaarProb p n n).real
        {M | Function.Injective (Matrix.mulVecLin (M.map PadicInt.toZMod))} =
      (padicMatrixHaarProb p n).real {B | padicMatrixColSpan B = ⊤} := by
  rw [padicRectMatrixHaarProb_fullColRank_eulerProd le_rfl,
    padicMatrixHaarProb_fullColSpan_eulerProd]

end

end MatrixEulerProducts

/-! ### 4. Locally constant Haar / Volkenborn Riemann-sum moment bridge -/

section MomentBridge

/-- The $N$-th $p$-adic Riemann / Volkenborn average
$p^{-N} \sum_{k=0}^{p^N - 1} f(k) \in \mathbb{Q}_p$. -/
noncomputable def padicRiemannAvg (p : ℕ) [Fact p.Prime] (f : ℤ_[p] → ℚ_[p]) (N : ℕ) : ℚ_[p] :=
  ((p : ℚ_[p]) ^ N)⁻¹ * ∑ k ∈ Finset.range (p ^ N), f (k : ℤ_[p])

/-- Definitional unfolding of `padicRiemannAvg`. -/
theorem padicRiemannAvg_def (p : ℕ) [Fact p.Prime] (f : ℤ_[p] → ℚ_[p]) (N : ℕ) :
    padicRiemannAvg p f N = ((p : ℚ_[p]) ^ N)⁻¹ * ∑ k ∈ Finset.range (p ^ N), f (k : ℤ_[p]) := by
  rw [padicRiemannAvg]

section

variable {p : ℕ} [hp : Fact p.Prime]

@[simp]
theorem padicRiemannAvg_zero (f : ℤ_[p] → ℚ_[p]) : padicRiemannAvg p f 0 = f 0 := by
  simp [padicRiemannAvg_def]

@[simp]
theorem padicRiemannAvg_add (f g : ℤ_[p] → ℚ_[p]) (N : ℕ) :
    padicRiemannAvg p (fun x ↦ f x + g x) N = padicRiemannAvg p f N + padicRiemannAvg p g N := by
  simp only [padicRiemannAvg_def, Finset.sum_add_distrib, mul_add]

@[simp]
theorem padicRiemannAvg_smul (c : ℚ_[p]) (f : ℤ_[p] → ℚ_[p]) (N : ℕ) :
    padicRiemannAvg p (fun x ↦ c * f x) N = c * padicRiemannAvg p f N := by
  simp only [padicRiemannAvg_def, ← Finset.mul_sum]; ring

@[simp]
theorem padicRiemannAvg_const (c : ℚ_[p]) (N : ℕ) :
    padicRiemannAvg p (fun _ : ℤ_[p] ↦ c) N = c := by
  have hp0 : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  simp only [padicRiemannAvg_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_assoc, inv_mul_cancel₀ hp0, one_mul]

/-- Every locally constant function on the compact ultrametric space $\mathbb{Z}_p$ factors
through `PadicInt.toZModPow n` for some finite level $n \in \mathbb{N}$. -/
theorem exists_level_locallyConstant {α : Type*} (f : LocallyConstant ℤ_[p] α) :
    ∃ n : ℕ, ∃ g : ZMod (p ^ n) → α, ∀ x : ℤ_[p], f x = g (PadicInt.toZModPow n x) := by
  have hcover : ∀ x : ℤ_[p], ∃ k : ℕ,
      ∀ y ∈ Metric.closedBall x ((p : ℝ) ^ (-(k : ℤ))), f y = f x := fun x ↦ by
    obtain ⟨U, hUopen, hxU, hUeq⟩ := (IsLocallyConstant.iff_exists_open f).mp f.isLocallyConstant x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    exact ⟨k, fun y hy ↦ hUeq y (hball ((Metric.mem_closedBall.mp hy).trans_lt hk))⟩
  choose k hk using hcover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ℤ_[p] ↦ Metric.closedBall x ((p : ℝ) ^ (-(k x : ℤ))))
    (fun x ↦ IsUltrametricDist.isOpen_closedBall x
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_closedBall_self (zpow_nonneg (Nat.cast_nonneg p) _)⟩
  let n : ℕ := s.sup k
  refine ⟨n, fun a ↦ f (a.val : ℤ_[p]), fun x ↦ ?_⟩
  obtain ⟨c, hcs, hxc⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  let y : ℤ_[p] := ((PadicInt.toZModPow n x).val : ℤ_[p])
  have hxy : ‖y - x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton,
      ← PadicInt.toZModPow_eq_iff_dvd_sub]
    simp only [y, map_natCast, ZMod.natCast_zmod_val]
  have hyc : y ∈ Metric.closedBall c ((p : ℝ) ^ (-(k c : ℤ))) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hxc ⊢
    rw [show y - c = (y - x) + (x - c) by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hxy.trans
      (zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le) (neg_le_neg (mod_cast Finset.le_sup hcs))))
      hxc)
  exact (hk c x hxc).trans (hk c y hyc).symm

/-- For a function factoring through `PadicInt.toZModPow n`, its $N$-th $p$-adic Riemann
average stabilizes for all $N \ge n$ to the rational average over $\mathbb{Z}/p^n\mathbb{Z}$. -/
theorem padicRiemannAvg_locallyConstant_eq_of_le (f : ℤ_[p] → ℚ) (n : ℕ) (g : ZMod (p ^ n) → ℚ)
    (hg : ∀ x : ℤ_[p], f x = g (PadicInt.toZModPow n x)) {N : ℕ} (hN : n ≤ N) :
    padicRiemannAvg p (fun x ↦ (f x : ℚ_[p])) N =
      (((p ^ n : ℚ)⁻¹ * ∑ a : ZMod (p ^ n), g a : ℚ) : ℚ_[p]) := by
  have hpNm0 : (p : ℚ_[p]) ^ (N - n) ≠ 0 :=
    pow_ne_zero (N - n) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hsplit : p ^ N = p ^ n * p ^ (N - n) := by rw [← pow_add, Nat.add_sub_cancel' hN]
  have hsum : ∑ k ∈ Finset.range (p ^ N), ((f (k : ℤ_[p]) : ℚ) : ℚ_[p]) =
      (p : ℚ_[p]) ^ (N - n) * ∑ a : ZMod (p ^ n), (g a : ℚ_[p]) := by
    rw [hsplit, sum_range_mul_split]
    have hinner (r : ℕ) : ∑ j ∈ Finset.range (p ^ (N - n)),
        ((f ((r + p ^ n * j : ℕ) : ℤ_[p]) : ℚ) : ℚ_[p]) =
        (p : ℚ_[p]) ^ (N - n) * (g (r : ZMod (p ^ n)) : ℚ_[p]) := by
      have hconst (j : ℕ) : f ((r + p ^ n * j : ℕ) : ℤ_[p]) = g (r : ZMod (p ^ n)) := by
        rw [hg]; congr 1
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      simp_rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
    simp_rw [hinner, ← Finset.mul_sum, sum_range_pow_eq_sum_zmod (p := p) n, ZMod.natCast_zmod_val]
  rw [padicRiemannAvg_def, hsum, show (p : ℚ_[p]) ^ N =
      (p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ (N - n) by rw [← pow_add, Nat.add_sub_cancel' hN],
    mul_inv_rev, mul_comm ((p : ℚ_[p]) ^ (N - n))⁻¹, mul_assoc,
    ← mul_assoc ((p : ℚ_[p]) ^ (N - n))⁻¹, inv_mul_cancel₀ hpNm0, one_mul]
  push_cast; rfl

/-- **Haar/Volkenborn locally constant moment bridge**: for any `f : LocallyConstant ℤ_[p] ℚ`
factoring through `PadicInt.toZModPow n` via `g : ZMod (p ^ n) → ℚ`, both the real Lebesgue
integral against `padicIntHaarProb p` and the limit of `padicRiemannAvg` equal
$p^{-n} \sum_{a \in \mathbb{Z}/p^n\mathbb{Z}} g(a)$. -/
theorem padicHaar_locallyConstant_volterraMoment [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (f : LocallyConstant ℤ_[p] ℚ) (n : ℕ) (g : ZMod (p ^ n) → ℚ)
    (hg : ∀ x : ℤ_[p], f x = g (PadicInt.toZModPow n x)) :
    (∫ x, (f x : ℝ) ∂(padicIntHaarProb p) =
        (((p ^ n : ℚ)⁻¹ * ∑ a : ZMod (p ^ n), g a : ℚ) : ℝ)) ∧
      Filter.Tendsto (padicRiemannAvg p (fun x ↦ (f x : ℚ_[p]))) Filter.atTop
        (𝓝 (((p ^ n : ℚ)⁻¹ * ∑ a : ZMod (p ^ n), g a : ℚ) : ℚ_[p])) := by
  classical
  have hreal : ∫ x, (f x : ℝ) ∂(padicIntHaarProb p) =
      (((p ^ n : ℚ)⁻¹ * ∑ a : ZMod (p ^ n), g a : ℚ) : ℝ) := by
    have hsum_fn : (fun x : ℤ_[p] ↦ (f x : ℝ)) =
        fun x ↦ ∑ a : ZMod (p ^ n),
          (PadicInt.toZModPow n ⁻¹' {a}).indicator (fun _ ↦ (g a : ℝ)) x := by
      ext x; simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
      rw [Finset.sum_eq_single (PadicInt.toZModPow n x)]
      · simp [hg x]
      · intro b _ hne; simp [hne.symm]
      · simp
    rw [hsum_fn, integral_finsetSum _ fun a _ ↦
        (integrable_const (g a : ℝ)).indicator (measurable_toZModPow p n (.singleton a))]
    simp_rw [integral_indicator_const _ (measurable_toZModPow p n (.singleton _)),
      padicIntHaarProb_real_toZModPow_fiber_eq_invPow (p := p) n, smul_eq_mul, ← Finset.mul_sum]
    push_cast; rfl
  refine ⟨hreal, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun N hN ↦ ?_⟩)⟩
  exact (padicRiemannAvg_locallyConstant_eq_of_le (fun x ↦ f x) n g hg hN).symm

/-- Rational equality of the real Haar integral and the $p$-adic Volkenborn Riemann-average limit
for an arbitrary `f : LocallyConstant ℤ_[p] ℚ`. -/
theorem exists_rat_padicHaar_locallyConstant_eq_riemannAvg [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (f : LocallyConstant ℤ_[p] ℚ) :
    ∃ q : ℚ, ∫ x, (f x : ℝ) ∂(padicIntHaarProb p) = (q : ℝ) ∧
      Filter.Tendsto (padicRiemannAvg p (fun x ↦ (f x : ℚ_[p]))) Filter.atTop (𝓝 (q : ℚ_[p])) := by
  obtain ⟨n, g, hg⟩ := exists_level_locallyConstant f
  exact ⟨(p ^ n : ℚ)⁻¹ * ∑ a : ZMod (p ^ n), g a,
    padicHaar_locallyConstant_volterraMoment f n g hg⟩

/-- Exact truncated polynomial power moment evaluation for
`x ↦ ((PadicInt.toZModPow n x).val : ℚ) ^ k` in both $\mathbb{R}$ and $\mathbb{Q}_p$. -/
theorem padicHaar_truncatedPow_volterraMoment [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n k : ℕ) :
    ∃ f : LocallyConstant ℤ_[p] ℚ,
      (∀ x : ℤ_[p], f x = ((PadicInt.toZModPow n x).val : ℚ) ^ k) ∧
      (∫ x, (f x : ℝ) ∂(padicIntHaarProb p) =
          (((p ^ n : ℚ)⁻¹ * ∑ a ∈ Finset.range (p ^ n), (a : ℚ) ^ k : ℚ) : ℝ)) ∧
        Filter.Tendsto (padicRiemannAvg p (fun x ↦ (f x : ℚ_[p]))) Filter.atTop
          (𝓝 (((p ^ n : ℚ)⁻¹ * ∑ a ∈ Finset.range (p ^ n), (a : ℚ) ^ k : ℚ) : ℚ_[p])) := by
  let f : LocallyConstant ℤ_[p] ℚ :=
    ⟨fun x ↦ ((PadicInt.toZModPow n x).val : ℚ) ^ k,
      ((IsLocallyConstant.iff_continuous _).mpr
        (PadicInt.continuous_toZModPow n)).comp fun a : ZMod (p ^ n) ↦ (a.val : ℚ) ^ k⟩
  have hsum : ∑ a : ZMod (p ^ n), (a.val : ℚ) ^ k = ∑ a ∈ Finset.range (p ^ n), (a : ℚ) ^ k :=
    (sum_range_pow_eq_sum_zmod (p := p) n (fun a : ℕ ↦ (a : ℚ) ^ k)).symm
  have h := padicHaar_locallyConstant_volterraMoment f n (fun a : ZMod (p ^ n) ↦ (a.val : ℚ) ^ k)
    fun _ ↦ rfl
  rw [hsum] at h
  exact ⟨f, fun _ ↦ rfl, h⟩

/-- **Volkenborn Mahler moment limit**: directly from the hockey-stick identity on binomial
coefficients, `padicRiemannAvg p (fun x ↦ ((mahler m x : ℤ_[p]) : ℚ_[p])) N` converges to
$(-1)^m / (m + 1)$ in $\mathbb{Q}_p$. -/
theorem tendsto_padicRiemannAvg_mahler (m : ℕ) :
    Filter.Tendsto (padicRiemannAvg p (fun x ↦ ((mahler m x : ℤ_[p]) : ℚ_[p]))) Filter.atTop
      (𝓝 ((-1 : ℚ_[p]) ^ m / (m + 1 : ℚ_[p]))) := by
  have hp_pow : Tendsto (fun N : ℕ ↦ (p : ℤ_[p]) ^ N) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  have hsub : Tendsto (fun N : ℕ ↦ (p : ℤ_[p]) ^ N - 1) atTop (𝓝 (-1)) := by
    simpa only [zero_sub] using hp_pow.sub tendsto_const_nhds
  have hlim : Tendsto (fun N : ℕ ↦ ((m + 1 : ℕ) : ℚ_[p])⁻¹ *
      ((mahler m ((p : ℤ_[p]) ^ N - 1) : ℤ_[p]) : ℚ_[p])) atTop
      (𝓝 (((m + 1 : ℕ) : ℚ_[p])⁻¹ * ((mahler m (-1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) :=
    (((PadicInt.isEmbedding_coe_ringHom.continuous.comp (mahler m).continuous).tendsto
      (-1 : ℤ_[p])).comp hsub).const_mul _
  rw [show ((m + 1 : ℕ) : ℚ_[p])⁻¹ * ((mahler m (-1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
      (-1 : ℚ_[p]) ^ m / (m + 1 : ℚ_[p]) by rw [mahler_neg_one]; push_cast; ring] at hlim
  refine hlim.congr fun N ↦ Eq.symm ?_
  have hpN0 : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [padicRiemannAvg_def, show ∑ k ∈ Finset.range (p ^ N),
      ((mahler m (k : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
        ((mahler (m + 1) ((p : ℤ_[p]) ^ N) : ℤ_[p]) : ℚ_[p]) by
      simp_rw [mahler_natCast_eq, PadicInt.coe_natCast]
      rw [← Nat.cast_sum, sum_range_choose_eq, ← Nat.cast_pow, mahler_natCast_eq,
        PadicInt.coe_natCast]]
  refine (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).mpr ?_
  have habs := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (mul_mahler_succ m ((p : ℤ_[p]) ^ N))
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow] at habs
  rw [mul_left_comm, habs, inv_mul_cancel_left₀ hpN0]

end

/-- The level-$n$ Haar average measure on $\mathbb{Z}_p$ with coefficients in $K$. -/
noncomputable def haarLevelMeasure (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K] (n : ℕ) :
    AbstractMeasure ℤ_[p] K K :=
  ((p : K) ^ n)⁻¹ • ∑ a : ZMod (p ^ n), AbstractMeasure.dirac K (a.val : ℤ_[p])

/-- Definitional unfolding of `haarLevelMeasure`. -/
theorem haarLevelMeasure_def (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K] (n : ℕ) :
    haarLevelMeasure p K n =
      ((p : K) ^ n)⁻¹ • ∑ a : ZMod (p ^ n), AbstractMeasure.dirac K (a.val : ℤ_[p]) := by
  rw [haarLevelMeasure]

/-- Evaluating `haarLevelMeasure p K n` on a continuous function `f : C(ℤ_[p], K)`. -/
@[simp]
theorem haarLevelMeasure_apply (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K] (n : ℕ)
    (f : C(ℤ_[p], K)) :
    haarLevelMeasure p K n f = ((p : K) ^ n)⁻¹ * ∑ a : ZMod (p ^ n), f (a.val : ℤ_[p]) := by
  rw [haarLevelMeasure_def, IsSMulApply.smul_apply, smul_eq_mul, abstractMeasure_sum_apply]
  simp only [AbstractMeasure.dirac_apply]

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- Exact agreement of `haarLevelMeasure p ℚ_[p] n` with `padicRiemannAvg` and `padicIntHaarProb`
on any level-$n$ locally constant function `f : LocallyConstant ℤ_[p] ℚ`. -/
theorem haarLevelMeasure_locallyConstant_eq [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (f : LocallyConstant ℤ_[p] ℚ) (n : ℕ) (g : ZMod (p ^ n) → ℚ)
    (hg : ∀ x : ℤ_[p], f x = g (PadicInt.toZModPow n x)) :
    let fQ : C(ℤ_[p], ℚ_[p]) :=
      ⟨fun x ↦ (f x : ℚ_[p]), (f.isLocallyConstant.comp Rat.cast).continuous⟩
    haarLevelMeasure p ℚ_[p] n fQ = (((p ^ n : ℚ)⁻¹ * ∑ a : ZMod (p ^ n), g a : ℚ) : ℚ_[p]) ∧
      Filter.Tendsto (padicRiemannAvg p (fun x ↦ (f x : ℚ_[p]))) Filter.atTop
        (𝓝 (haarLevelMeasure p ℚ_[p] n fQ)) ∧
      ∫ x, (f x : ℝ) ∂(padicIntHaarProb p) =
        (((p ^ n : ℚ)⁻¹ * ∑ a : ZMod (p ^ n), g a : ℚ) : ℝ) := by
  intro fQ
  have hval : haarLevelMeasure p ℚ_[p] n fQ =
      (((p ^ n : ℚ)⁻¹ * ∑ a : ZMod (p ^ n), g a : ℚ) : ℚ_[p]) := by
    rw [haarLevelMeasure_apply]
    have hpt (a : ZMod (p ^ n)) : fQ (a.val : ℤ_[p]) = (g a : ℚ_[p]) := by
      change (f (a.val : ℤ_[p]) : ℚ_[p]) = (g a : ℚ_[p])
      rw [hg, map_natCast, ZMod.natCast_zmod_val]
    simp_rw [hpt]; push_cast; rfl
  have hbridge := padicHaar_locallyConstant_volterraMoment f n g hg
  exact ⟨hval, by simpa only [hval] using hbridge.2, hbridge.1⟩

/-- Exact Mahler moments (Amice transform coefficients) of `haarLevelMeasure p K n`. -/
theorem coeff_amiceTransform_haarLevelMeasure (K : Type*) [NormedField K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] (n m : ℕ) :
    (AbstractMeasure.amiceTransform (haarLevelMeasure p K n)).coeff m =
      ((p : K) ^ n)⁻¹ * ∑ a : ZMod (p ^ n), ((a.val.choose m : ℕ) : K) := by
  rw [AbstractMeasure.coeff_amiceTransform, haarLevelMeasure_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (mahler m (a.val : ℤ_[p])) • (1 : K) = _
  rw [mahler_natCast_eq, Algebra.smul_def, mul_one, map_natCast]

/-- Exact evaluation of `ofMeasure (haarLevelMeasure p K n)` on a stage-$n$ locally constant
coefficient vector `∑ a, single (a, 0) (g a)`. -/
theorem ofMeasure_haarLevelMeasure_ofStage_const (K : Type*) [NontriviallyNormedField K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K]
    [CompleteSpace K] (n : ℕ) (g : ZMod (p ^ n) → K) :
    (ofMeasure (haarLevelMeasure p K n) : Module.Dual K (LocallyAnalytic p K K))
        (LocallyAnalytic.ofStage K n
          (∑ a : ZMod (p ^ n), ZeroAtInftyContinuousMap.single (a, 0) (g a))) =
      ((p : K) ^ n)⁻¹ * ∑ a : ZMod (p ^ n), g a := by
  rw [coe_ofMeasure_apply, LocallyAnalytic.eval_ofStage, haarLevelMeasure_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [AnalyticStage.eval_apply (p := p) K _ (a.val : ℤ_[p])]
  have hsingle : ∀ m ≠ 0,
      ((PadicInt.discHomeomorph p n).symm (a.val : ℤ_[p])).2 ^ m •
        (∑ b : ZMod (p ^ n), ZeroAtInftyContinuousMap.single (b, 0) (g b))
          (PadicInt.toZModPow n (a.val : ℤ_[p]), m) = 0 := by
    intro m hm; simp [ZeroAtInftyContinuousMap.single_apply, hm]
  rw [tsum_eq_single 0 hsingle, pow_zero, one_smul, map_natCast, ZMod.natCast_zmod_val]
  simp only [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
    ZeroAtInftyContinuousMap.single_apply, Prod.mk.injEq, and_true]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba.symm]
  · simp

/-- **Exact operator norm of `haarLevelMeasure p ℚ_[p] n`**:
`‖AbstractMeasure.toCLMEquiv (haarLevelMeasure p ℚ_[p] n)‖ = (p : ℝ) ^ n`. -/
theorem norm_toCLMEquiv_haarLevelMeasure (n : ℕ) :
    ‖AbstractMeasure.toCLMEquiv (haarLevelMeasure p ℚ_[p] n)‖ = (p : ℝ) ^ n := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hnorm_inv : ‖((p : ℚ_[p]) ^ n)⁻¹‖ = (p : ℝ) ^ n := by
    rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    rw [AbstractMeasure.coe_toCLMEquiv, haarLevelMeasure_apply, norm_mul, hnorm_inv]
    exact mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (norm_nonneg f) fun a _ ↦ f.norm_coe_le_norm _) (by positivity)
  · let χ : C(ℤ_[p], ℚ_[p]) :=
      ContinuousMap.fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
        (0 : ZMod (p ^ n))
    have hχ_norm : ‖χ‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
      simp only [χ, ContinuousMap.fiberIndicator_apply, ContinuousMap.coe_mk]
      split_ifs <;> simp
    have hχ_eval : haarLevelMeasure p ℚ_[p] n χ = ((p : ℚ_[p]) ^ n)⁻¹ := by
      rw [haarLevelMeasure_apply, Finset.sum_eq_single (0 : ZMod (p ^ n))]
      · simp [χ, ContinuousMap.fiberIndicator_apply]
      · intro b _ hb0; simp [χ, ContinuousMap.fiberIndicator_apply, hb0]
      · simp
    have hle := (AbstractMeasure.toCLMEquiv (haarLevelMeasure p ℚ_[p] n)).unit_le_opNorm χ hχ_norm
    rw [AbstractMeasure.coe_toCLMEquiv, hχ_eval, hnorm_inv] at hle
    exact hle

end

end MomentBridge

/-! ### 5. Volkenborn locally analytic distribution, order-0 comparison, and $p = 3$ witnesses -/

section OrderZeroComparison

/-- The Volkenborn Mahler moment series
$\sum_{m \ge 0} \frac{(-1)^m}{m + 1} T^m \in \mathbb{Q}_p⟦T⟧$. -/
noncomputable def volkenbornSeries (p : ℕ) [Fact p.Prime] : PowerSeries ℚ_[p] :=
  PowerSeries.mk fun m ↦ (-1 : ℚ_[p]) ^ m / (m + 1 : ℚ_[p])

/-- Definitional unfolding of `volkenbornSeries`. -/
theorem volkenbornSeries_def (p : ℕ) [Fact p.Prime] :
    volkenbornSeries p = PowerSeries.mk fun m ↦ (-1 : ℚ_[p]) ^ m / (m + 1 : ℚ_[p]) := by
  rw [volkenbornSeries]

section

variable {p : ℕ} [hp : Fact p.Prime]

@[simp]
theorem coeff_volkenbornSeries (m : ℕ) :
    (volkenbornSeries p).coeff m = (-1 : ℚ_[p]) ^ m / (m + 1 : ℚ_[p]) := by
  simp [volkenbornSeries_def]

/-- `volkenbornSeries p` converges on the open unit disc. -/
theorem onOpenDisc_volkenbornSeries : (volkenbornSeries p).OnOpenDisc 1 := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr hr1
  rw [PowerSeries.isRestricted_iff']
  have hlim := ((NormedField.tendsto_norm_inv_natCast_mul_pow ℚ_[p] hr.le hr1).comp
    (tendsto_add_atTop_nat 1)).const_mul r⁻¹
  rw [mul_zero] at hlim
  refine hlim.congr fun m ↦ ?_
  simp only [Function.comp_apply, coeff_volkenbornSeries, norm_div, norm_pow, norm_neg, norm_one,
    one_pow, one_div]
  rw [show (m : ℚ_[p]) + 1 = ((m + 1 : ℕ) : ℚ_[p]) by push_cast; ring, ← norm_inv, pow_succ']
  field_simp [hr.ne']

end

/-- The **Volkenborn locally analytic distribution** on $\mathbb{Z}_p$ with values in
$\mathbb{Q}_p$, defined via Amice's theorem from `volkenbornSeries p`. -/
noncomputable def volkenbornDist (p : ℕ) [Fact p.Prime] : LocallyAnalyticDistribution p ℚ_[p] :=
  ofOnOpenDisc p (onOpenDisc_volkenbornSeries (p := p))

/-- Definitional unfolding of `volkenbornDist`. -/
theorem volkenbornDist_def (p : ℕ) [Fact p.Prime] :
    volkenbornDist p = ofOnOpenDisc p (onOpenDisc_volkenbornSeries (p := p)) := by
  rw [volkenbornDist]

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- The $m$-th Amice transform coefficient (Mahler moment) of `volkenbornDist p` is
$(-1)^m / (m + 1)$. -/
theorem coeff_amiceTransform_volkenbornDist (m : ℕ) :
    (amiceTransform (volkenbornDist p)).coeff m = (-1 : ℚ_[p]) ^ m / (m + 1 : ℚ_[p]) := by
  rw [volkenbornDist_def, amiceTransform_ofOnOpenDisc, coeff_volkenbornSeries]

/-- Agreement of the Mahler moments of `volkenbornDist p` with the Volkenborn Riemann-average
limits of `mahler m`. -/
theorem tendsto_padicRiemannAvg_mahler_eq_coeff_volkenbornDist (m : ℕ) :
    Filter.Tendsto (padicRiemannAvg p (fun x ↦ ((mahler m x : ℤ_[p]) : ℚ_[p]))) Filter.atTop
      (𝓝 ((amiceTransform (volkenbornDist p)).coeff m)) := by
  rw [coeff_amiceTransform_volkenbornDist]
  exact tendsto_padicRiemannAvg_mahler m

/-- Every order-$0$ measure distribution `ofMeasure μ` has stage seminorms uniformly bounded by
`‖AbstractMeasure.toCLMEquiv μ‖`. -/
theorem stageSeminorm_ofMeasure_le_norm {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
    [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
    (μ : AbstractMeasure ℤ_[p] K K) (h : ℕ) :
    stageSeminorm h (ofMeasure μ) ≤ ‖AbstractMeasure.toCLMEquiv μ‖ :=
  stageSeminorm_ofMeasure_le μ h

/-- Stage seminorms of `ofMeasure (haarLevelMeasure p ℚ_[p] n)` are bounded by `p ^ n`. -/
theorem stageSeminorm_ofMeasure_haarLevelMeasure_le (n h : ℕ) :
    stageSeminorm h (ofMeasure (haarLevelMeasure p ℚ_[p] n)) ≤ (p : ℝ) ^ n :=
  (stageSeminorm_ofMeasure_le_norm _ h).trans_eq (norm_toCLMEquiv_haarLevelMeasure n)

/-- **Order-$0$ Mahler moment criterion**: a locally analytic distribution `ν` comes from a bounded
measure (`ofMeasure μ`) if and only if its Mahler moments `(amiceTransform ν).coeff n` are
uniformly bounded. -/
theorem mem_range_ofMeasure_iff_bddAbove_coeff_amiceTransform {K : Type*}
    [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K]
    [CompleteSpace K] (ν : LocallyAnalyticDistribution p K) :
    ν ∈ LinearMap.range (ofMeasure (p := p) (K := K)) ↔
      BddAbove (Set.range fun n ↦ ‖(amiceTransform ν).coeff n‖) := by
  constructor
  · rintro ⟨μ, rfl⟩
    rw [amiceTransform_ofMeasure]
    exact AbstractMeasure.bddAbove_norm_coeff_amiceTransform μ
  · intro hbdd
    obtain ⟨μ, hμ⟩ :=
      (AbstractMeasure.mem_range_amiceTransform_iff (p := p) (amiceTransform ν)).mpr hbdd
    refine ⟨μ, amiceTransform_injective ?_⟩
    rw [amiceTransform_ofMeasure, hμ]

/-- **Order-$0$ stage-seminorm criterion**: a locally analytic distribution `ν` comes from a
bounded measure if and only if its stage seminorms `stageSeminorm h ν` are uniformly bounded. -/
theorem mem_range_ofMeasure_iff_bddAbove_stageSeminorm {K : Type*} [NontriviallyNormedField K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
    (ν : LocallyAnalyticDistribution p K) :
    ν ∈ LinearMap.range (ofMeasure (p := p) (K := K)) ↔
      BddAbove (Set.range fun h ↦ stageSeminorm h ν) := by
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨‖AbstractMeasure.toCLMEquiv μ‖,
      Set.forall_mem_range.mpr fun h ↦ stageSeminorm_ofMeasure_le μ h⟩
  · rintro ⟨C, hC⟩
    rw [mem_range_ofMeasure_iff_bddAbove_coeff_amiceTransform]
    refine ⟨C, Set.forall_mem_range.mpr fun n ↦ ?_⟩
    obtain ⟨h, hh⟩ : ∃ h : ℕ, n < p ^ h := ⟨n, Nat.lt_pow_self hp.out.one_lt⟩
    have hterm : ‖(amiceTransform ν).coeff n‖ * ‖(Nat.factorial (n / p ^ h) : K)‖ ≤
        stageSeminorm h ν := by
      rw [stageSeminorm_eq_iSup]
      exact le_ciSup (bddAbove_norm_coeff_amiceTransform_mul_norm_factorial ν h) n
    rw [Nat.div_eq_of_lt hh, Nat.factorial_zero, Nat.cast_one, norm_one, mul_one] at hterm
    exact hterm.trans (hC ⟨h, rfl⟩)

/-- Exact growth of the Volkenborn Mahler moments along $m = p^k - 1$:
`‖(amiceTransform (volkenbornDist p)).coeff (p ^ k - 1)‖ = (p : ℝ) ^ k`. -/
theorem norm_coeff_amiceTransform_volkenbornDist_pow_sub_one (k : ℕ) :
    ‖(amiceTransform (volkenbornDist p)).coeff (p ^ k - 1)‖ = (p : ℝ) ^ k := by
  have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
  rw [coeff_amiceTransform_volkenbornDist, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    one_div, show ((p ^ k - 1 : ℕ) : ℚ_[p]) + 1 = ((p : ℚ_[p]) ^ k) by
      rw [Nat.cast_sub h1]; push_cast; ring,
    norm_pow, Padic.norm_p, inv_pow, inv_inv]

/-- `volkenbornDist p` is NOT an order-$0$ measure distribution: its Mahler moments have unbounded
norms $p^k \to \infty$ at $m = p^k - 1$. -/
theorem volkenbornDist_notMem_range_ofMeasure :
    volkenbornDist p ∉ LinearMap.range (ofMeasure (p := p) (K := ℚ_[p])) := by
  rw [mem_range_ofMeasure_iff_bddAbove_coeff_amiceTransform]
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (Nat.one_lt_cast.mpr hp.out.one_lt)
  refine hk.not_ge ?_
  simpa only [norm_coeff_amiceTransform_volkenbornDist_pow_sub_one] using hC ⟨p ^ k - 1, rfl⟩

/-- For every $n \in \mathbb{N}$, the indicator of $0 + p^n\mathbb{Z}_p$ is realized by a
continuous map `C(ℤ_[p], ℚ_[p])`. -/
theorem exists_continuousMap_padicHaar_ball (n : ℕ) :
    ∃ f : C(ℤ_[p], ℚ_[p]), ∀ x : ℤ_[p],
      ((p : ℤ_[p]) ^ n ∣ x → f x = 1) ∧ (¬ (p : ℤ_[p]) ^ n ∣ x → f x = 0) := by
  refine ⟨ContinuousMap.fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
    (0 : ZMod (p ^ n)), fun x ↦ ?_⟩
  by_cases hx : (p : ℤ_[p]) ^ n ∣ x <;>
    simp [ContinuousMap.fiberIndicator_apply, PadicInt.toZModPow_eq_zero_iff_dvd, hx]

/-- **Non-existence of a bounded $\mathbb{Q}_p$-valued Haar measure**: no bounded abstract measure
$\mu \in D(\mathbb{Z}_p, \mathbb{Q}_p)$ can assign $p^{-n}$ to every ball indicator
$0 + p^n\mathbb{Z}_p$. -/
theorem not_exists_abstractMeasure_padicHaar_ball :
    ¬ ∃ μ : AbstractMeasure ℤ_[p] ℚ_[p] ℚ_[p],
      ∀ (n : ℕ) (f : C(ℤ_[p], ℚ_[p])),
        (∀ x : ℤ_[p], ((p : ℤ_[p]) ^ n ∣ x → f x = 1) ∧ (¬ (p : ℤ_[p]) ^ n ∣ x → f x = 0)) →
        μ f = ((p : ℚ_[p]) ^ n)⁻¹ := by
  rintro ⟨μ, hμ⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖AbstractMeasure.toCLMEquiv μ‖
    (Nat.one_lt_cast.mpr hp.out.one_lt)
  obtain ⟨f, hf⟩ := exists_continuousMap_padicHaar_ball (p := p) k
  have hf_norm : ‖f‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
    by_cases hx : (p : ℤ_[p]) ^ k ∣ x
    · rw [(hf x).1 hx, norm_one]
    · rw [(hf x).2 hx, norm_zero]; exact zero_le_one
  have hbound : ‖μ f‖ ≤ ‖AbstractMeasure.toCLMEquiv μ‖ := by
    rw [← AbstractMeasure.coe_toCLMEquiv]
    exact (AbstractMeasure.toCLMEquiv μ).unit_le_opNorm f hf_norm
  rw [hμ k f hf, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at hbound
  exact hk.not_ge hbound

end

section Witnesses

local instance instFactPrimeThreePHDM : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Local Borel measurable space on `ℤ_[3]` used for concrete witness theorems. -/
noncomputable local instance instMeasurableSpacePadicIntThreePHDM : MeasurableSpace ℤ_[3] :=
  borel ℤ_[3]

local instance instBorelSpacePadicIntThreePHDM : BorelSpace ℤ_[3] := ⟨rfl⟩

/-- Concrete $3$-adic coset Haar measure witness: $\mu(1 + 3\mathbb{Z}_3) = 3^{-1}$. -/
theorem padicIntHaarProb_three_coset_one :
    padicIntHaarProb 3 {x : ℤ_[3] | (3 : ℤ_[3]) ^ 1 ∣ x - 1} = (3 : ℝ≥0∞)⁻¹ := by
  simpa only [Nat.cast_ofNat, pow_one] using padicIntHaarProb_coset_eq_invPow (p := 3) 1 1

/-- Concrete $3$-adic real coset Haar measure witness:
$\mu_{\mathbb{R}}(1 + 3\mathbb{Z}_3) = 3^{-1}$. -/
theorem padicIntHaarProb_real_three_coset_one :
    (padicIntHaarProb 3).real {x : ℤ_[3] | (3 : ℤ_[3]) ^ 1 ∣ x - 1} = (3 : ℝ)⁻¹ := by
  simpa only [Nat.cast_ofNat, pow_one] using padicIntHaarProb_real_coset_eq_invPow (p := 3) 1 1

/-- Concrete $3$-adic $2 \times 2$ full-column-span probability witness:
$(1 - 3^{-1})(1 - 3^{-2}) = 16/27$. -/
theorem padicMatrixHaarProb_three_two_fullColSpan :
    (padicMatrixHaarProb 3 2).real {B | padicMatrixColSpan B = ⊤} = 16 / 27 := by
  rw [padicMatrixHaarProb_fullColSpan_eulerProd, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

/-- Concrete $3$-adic rectangular $3 \times 2$ full-column-rank probability witness:
$(1 - 3^{-3})(1 - 3^{-2}) = 208/243$. -/
theorem padicRectMatrixHaarProb_three_three_two_fullColRank :
    (padicRectMatrixHaarProb 3 3 2).real
        {M | Function.Injective (Matrix.mulVecLin (M.map PadicInt.toZMod))} = 208 / 243 := by
  rw [padicRectMatrixHaarProb_fullColRank_eulerProd (by decide), Finset.prod_range_succ,
    Finset.prod_range_one]
  norm_num

/-- Concrete $3$-adic Volkenborn Mahler moment witness:
`‖(amiceTransform (volkenbornDist 3)).coeff 2‖ = 3`. -/
theorem norm_coeff_amiceTransform_volkenbornDist_three_two :
    ‖(amiceTransform (volkenbornDist 3)).coeff 2‖ = 3 := by
  simpa using norm_coeff_amiceTransform_volkenbornDist_pow_sub_one (p := 3) 1

/-- Concrete $3$-adic Volkenborn distribution witness on `mahlerTerm 3 ℚ_[3] 1 2`: norm equals `3`.
-/
theorem norm_volkenbornDist_three_mahlerTerm_two :
    ‖(volkenbornDist 3 : Module.Dual ℚ_[3] (LocallyAnalytic 3 ℚ_[3] ℚ_[3]))
        (LocallyAnalytic.mahlerTerm 3 ℚ_[3] 1 2)‖ = 3 := by
  rw [← coeff_amiceTransform]
  exact norm_coeff_amiceTransform_volkenbornDist_three_two

/-- Concrete $3$-adic level-$2$ Haar average operator norm witness: norm equals `9`. -/
theorem norm_toCLMEquiv_haarLevelMeasure_three_two :
    ‖AbstractMeasure.toCLMEquiv (haarLevelMeasure 3 ℚ_[3] 2)‖ = 9 := by
  rw [norm_toCLMEquiv_haarLevelMeasure]
  norm_num

end Witnesses

end OrderZeroComparison

end NumberTheory.AmiceModifiedMahlerInterop
