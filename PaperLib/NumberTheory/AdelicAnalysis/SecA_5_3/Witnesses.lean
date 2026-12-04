/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.Defs
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.FunctionMaximal
import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.MeasureMaximal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Non-Vacuity Witnesses and Sharpness Counterexamples for D-Sequences

This file constructs concrete, non-degenerate instances of open symmetric D'-sequences with compact
closures on archimedean, non-archimedean, and product locally compact abelian groups, instantiates
the local and global Hardy–Littlewood maximal theorems on concrete functions and singular measures,
and establishes a sharpness counterexample for the finite Vitali covering lemma at `C = 1`.

## Main definitions

* `MeasureTheory.archimedeanHaar`: Lebesgue Haar measure on `Multiplicative ℝ`.
* `MeasureTheory.archimedeanDSeq`: the symmetric open D'-sequence
  `k ↦ Multiplicative.ofAdd '' Set.Ioo (-(2 : ℝ)⁻¹ ^ k) ((2 : ℝ)⁻¹ ^ k)` on `Multiplicative ℝ`
  with doubling constant `C = 2`.
* `MeasureTheory.unitFiltrationDSeq`: the compact open subgroup D'-sequence
  `k ↦ (TauCeti.unitFiltration K k : Set Kˣ)` on the multiplicative group `Kˣ` of any
  non-archimedean local field `K`, with optimal doubling constant `C = 1`.
* `MeasureTheory.localProductDSeq`: the product D'-sequence on `Multiplicative ℝ × Kˣ` with
  doubling constant `C = 2`.

## Main results

* `MeasureTheory.isOpenDSequence_archimedeanDSeq`, `MeasureTheory.isDPrimeSequence_archimedeanDSeq`,
  `MeasureTheory.isSymmetricSeq_archimedeanDSeq`,
  `MeasureTheory.isCompact_closure_archimedeanDSeq_zero`: `archimedeanDSeq` is a symmetric open
  D'-sequence on `Multiplicative ℝ` with compact closure and `C = 2`.
* `MeasureTheory.isOpenDSequence_unitFiltrationDSeq`,
  `MeasureTheory.isDPrimeSequence_unitFiltrationDSeq`,
  `MeasureTheory.isSymmetricSeq_unitFiltrationDSeq`,
  `MeasureTheory.isCompact_closure_unitFiltrationDSeq_zero`: `unitFiltrationDSeq K` is a symmetric
  open D'-sequence on `Kˣ` with compact closure and `C = 1` (instantiated concretely on `ℚ_[2]ˣ`).
* `MeasureTheory.isDPrimeSequence_localProductDSeq`: the product D'-sequence on
  `Multiplicative ℝ × Kˣ` has doubling constant `C = 2` and compact closure.
* `MeasureTheory.exists_no_strict_fin_disjoint_covering_unitFiltration`: sharpness counterexample
  for the finite Vitali covering inequality at `C = 1` on `Kˣ`, showing that for
  `B = (unitFiltration K 0 : Set Kˣ) \ {1}` and `F' = {x • U_k | x ∈ B, x • U_k ⊆ B}`, we have
  `μ B = 1` and every `x ∈ B` is covered by some `x • U_k ∈ F'`, yet every finite pairwise disjoint
  subfamily `{x_i • U_{k_i}} ⊆ F'` satisfies `∑ i, μ (U (k i)) < μ B / 1`.
* `MeasureTheory.archimedean_and_padic_maximal_witness`: active non-vacuity instantiation of the
  global weak-type `(1, 1)`, strong-type `(2, 2)`, and singular-measure (`Measure.dirac 1`) maximal
  theorems on `Multiplicative ℝ`, together with the `ℚ_[2]ˣ` D'-sequence.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Archimedean D'-sequence on `Multiplicative ℝ` -/

section Archimedean

/-- Lebesgue measure transported to the multiplicative type tag `Multiplicative ℝ`. -/
noncomputable abbrev archimedeanHaar : Measure (Multiplicative ℝ) :=
  (volume : Measure ℝ)

private lemma archimedeanHaar_image_ofAdd (s : Set ℝ) :
    archimedeanHaar (Multiplicative.ofAdd '' s) = (volume : Measure ℝ) s := by
  have heq : (Multiplicative.ofAdd '' s : Set (Multiplicative ℝ)) =
      (Multiplicative.toAdd ⁻¹' s : Set (Multiplicative ℝ)) := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa using hr
    · intro hx
      exact ⟨Multiplicative.toAdd x, hx, rfl⟩
  rw [heq]
  rfl

/-- The standard dyadic open symmetric D'-sequence on `Multiplicative ℝ`, given by
`U k = Multiplicative.ofAdd '' Ioo (-(2 : ℝ)⁻¹ ^ k) ((2 : ℝ)⁻¹ ^ k)`. -/
noncomputable def archimedeanDSeq (k : ℕ) : Set (Multiplicative ℝ) :=
  Multiplicative.ofAdd '' Ioo (-((2 : ℝ)⁻¹ ^ k)) ((2 : ℝ)⁻¹ ^ k)

/-- Membership in `archimedeanDSeq k` in terms of `Multiplicative.toAdd`. -/
@[simp]
theorem mem_archimedeanDSeq_iff {k : ℕ} {x : Multiplicative ℝ} :
    x ∈ archimedeanDSeq k ↔
      -((2 : ℝ)⁻¹ ^ k) < Multiplicative.toAdd x ∧ Multiplicative.toAdd x < (2 : ℝ)⁻¹ ^ k := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro hx
    exact ⟨Multiplicative.toAdd x, hx, rfl⟩

/-- `archimedeanDSeq k` is open in `Multiplicative ℝ`. -/
theorem isOpen_archimedeanDSeq (k : ℕ) : IsOpen (archimedeanDSeq k) := by
  have heq : archimedeanDSeq k =
      Multiplicative.toAdd ⁻¹' Ioo (-((2 : ℝ)⁻¹ ^ k)) ((2 : ℝ)⁻¹ ^ k) := by
    ext x
    simp [mem_archimedeanDSeq_iff]
  rw [heq]
  exact (isOpen_Ioo (α := ℝ)).preimage continuous_id

/-- The Haar measure of `archimedeanDSeq k` with respect to `archimedeanHaar` is
`ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k)`. -/
theorem archimedeanHaar_archimedeanDSeq (k : ℕ) :
    archimedeanHaar (archimedeanDSeq k) = ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k) := by
  rw [archimedeanDSeq, archimedeanHaar_image_ofAdd, Real.volume_Ioo]
  ring_nf

/-- `archimedeanDSeq k` is symmetric (`(U k)⁻¹ = U k`). -/
theorem isSymmetricSeq_archimedeanDSeq : IsSymmetricSeq archimedeanDSeq := by
  rw [isSymmetricSeq_iff]
  intro k
  ext x
  simp only [Set.mem_inv, mem_archimedeanDSeq_iff, toAdd_inv, neg_lt, lt_neg, neg_neg]
  exact and_comm

/-- Product of `archimedeanDSeq k` with its inverse equals the doubled dyadic open interval. -/
theorem archimedeanDSeq_mul_inv_eq (k : ℕ) :
    archimedeanDSeq k * (archimedeanDSeq k)⁻¹ =
      Multiplicative.ofAdd '' Ioo (-(2 * (2 : ℝ)⁻¹ ^ k)) (2 * (2 : ℝ)⁻¹ ^ k) := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_archimedeanDSeq_iff] at hx
    rw [Set.mem_inv, mem_archimedeanDSeq_iff, toAdd_inv] at hy
    refine ⟨Multiplicative.toAdd (x * y), ?_, rfl⟩
    rw [toAdd_mul]
    constructor <;> linarith
  · rintro ⟨r, hr, rfl⟩
    refine ⟨Multiplicative.ofAdd (r / 2), ?_, Multiplicative.ofAdd (r / 2), ?_, ?_⟩
    · rw [mem_archimedeanDSeq_iff, toAdd_ofAdd]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · rw [Set.mem_inv, mem_archimedeanDSeq_iff, toAdd_inv, toAdd_ofAdd]
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    · change Multiplicative.ofAdd (r / 2) * Multiplicative.ofAdd (r / 2) = Multiplicative.ofAdd r
      rw [← ofAdd_add, add_halves]

/-- `archimedeanDSeq` is an open D-sequence on `Multiplicative ℝ` with doubling constant `C = 2`. -/
theorem isOpenDSequence_archimedeanDSeq :
    IsOpenDSequence archimedeanHaar archimedeanDSeq 2 := by
  refine IsOpenDSequence.mk' ?_ isOpen_archimedeanDSeq ?_ ?_ ?_
  · intro k l hkl x hx
    rw [mem_archimedeanDSeq_iff] at hx ⊢
    have hpow : (2 : ℝ)⁻¹ ^ l ≤ (2 : ℝ)⁻¹ ^ k :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hkl
    exact ⟨by linarith, by linarith⟩
  · intro k
    rw [archimedeanHaar_archimedeanDSeq]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  · intro k
    rw [archimedeanHaar_archimedeanDSeq]
    exact ENNReal.ofReal_ne_top
  · intro k
    rw [archimedeanDSeq_mul_inv_eq, archimedeanHaar_image_ofAdd, Real.volume_Ioo,
      archimedeanHaar_archimedeanDSeq]
    have htwo : ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [htwo, ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- `archimedeanDSeq` is a D'-sequence on `Multiplicative ℝ` with doubling constant `C = 2`. -/
theorem isDPrimeSequence_archimedeanDSeq :
    IsDPrimeSequence archimedeanHaar archimedeanDSeq 2 := by
  refine ⟨isOpenDSequence_archimedeanDSeq.toIsBorelDSequence, ?_⟩
  intro W hW
  have hW_add : Multiplicative.ofAdd ⁻¹' W ∈ nhds (0 : ℝ) := hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW_add
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨N, fun x hx ↦ ?_⟩
  rw [mem_archimedeanDSeq_iff] at hx
  have hdist : dist (Multiplicative.toAdd x) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hmem : Multiplicative.toAdd x ∈ Multiplicative.ofAdd ⁻¹' W := hball hdist
  simpa using hmem

/-- `closure (archimedeanDSeq 0)` is compact in `Multiplicative ℝ`. -/
theorem isCompact_closure_archimedeanDSeq_zero : IsCompact (closure (archimedeanDSeq 0)) := by
  have hsub : archimedeanDSeq 0 ⊆ Multiplicative.ofAdd '' Icc (-1 : ℝ) 1 := by
    intro x hx
    rw [mem_archimedeanDSeq_iff, pow_zero] at hx
    exact ⟨Multiplicative.toAdd x, ⟨hx.1.le, hx.2.le⟩, rfl⟩
  have hcomp : IsCompact (Multiplicative.ofAdd '' Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image continuous_id
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal hsub hcomp.isClosed)

end Archimedean

/-! ### Non-archimedean D'-sequence on `Kˣ` via the unit filtration -/

section Nonarchimedean

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The compact open subgroup D'-sequence on `Kˣ` given by the unit filtration
`k ↦ (TauCeti.unitFiltration K k : Set Kˣ)`. -/
@[expose] noncomputable def unitFiltrationDSeq (k : ℕ) : Set Kˣ :=
  (TauCeti.unitFiltration K k : Set Kˣ)

/-- Defining formula for `unitFiltrationDSeq`. -/
theorem unitFiltrationDSeq_def (k : ℕ) :
    unitFiltrationDSeq K k = (TauCeti.unitFiltration K k : Set Kˣ) := rfl

/-- `unitFiltrationDSeq K k` is open in `Kˣ`. -/
theorem isOpen_unitFiltrationDSeq (k : ℕ) : IsOpen (unitFiltrationDSeq K k) :=
  TauCeti.isOpen_unitFiltration k

/-- `unitFiltrationDSeq K k` is compact in `Kˣ`. -/
theorem isCompact_unitFiltrationDSeq (k : ℕ) : IsCompact (unitFiltrationDSeq K k) :=
  TauCeti.isCompact_unitFiltration k

/-- `unitFiltrationDSeq K` is symmetric (`(U k)⁻¹ = U k`) since each `U k` is a subgroup. -/
theorem isSymmetricSeq_unitFiltrationDSeq : IsSymmetricSeq (unitFiltrationDSeq K) := by
  rw [isSymmetricSeq_iff]
  intro k
  ext x
  simp [unitFiltrationDSeq_def]

/-- `closure (unitFiltrationDSeq K 0)` is compact in `Kˣ`. -/
theorem isCompact_closure_unitFiltrationDSeq_zero :
    IsCompact (closure (unitFiltrationDSeq K 0)) := by
  rw [(isCompact_unitFiltrationDSeq (K := K) 0).isClosed.closure_eq]
  exact isCompact_unitFiltrationDSeq 0

/-- `unitFiltrationDSeq K` is an open D-sequence on `Kˣ` with optimal doubling constant `C = 1`,
for any Haar measure `μ` on `Kˣ`. -/
theorem isOpenDSequence_unitFiltrationDSeq [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (μ : Measure Kˣ) [μ.IsHaarMeasure] :
    IsOpenDSequence μ (unitFiltrationDSeq K) 1 := by
  refine IsOpenDSequence.mk' ?_ isOpen_unitFiltrationDSeq ?_ ?_ ?_
  · intro k l hkl
    exact TauCeti.unitFiltration_antitone hkl
  · intro k
    exact (isOpen_unitFiltrationDSeq k).measure_pos μ ⟨1, (TauCeti.unitFiltration K k).one_mem⟩
  · intro k
    exact (isCompact_unitFiltrationDSeq k).measure_lt_top.ne
  · intro k
    have hmul : unitFiltrationDSeq K k * (unitFiltrationDSeq K k)⁻¹ = unitFiltrationDSeq K k := by
      ext x
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact (TauCeti.unitFiltration K k).mul_mem ha
          (inv_inv b ▸ (TauCeti.unitFiltration K k).inv_mem hb)
      · intro hx
        exact ⟨x, hx, 1, by simp [unitFiltrationDSeq_def], mul_one x⟩
    rw [hmul, ENNReal.coe_one, one_mul]

/-- `unitFiltrationDSeq K` is a D'-sequence on `Kˣ` with doubling constant `C = 1`. -/
theorem isDPrimeSequence_unitFiltrationDSeq [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (μ : Measure Kˣ) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ (unitFiltrationDSeq K) 1 := by
  refine ⟨(isOpenDSequence_unitFiltrationDSeq μ).toIsBorelDSequence, ?_⟩
  intro W hW
  obtain ⟨N, -, hN⟩ := (TauCeti.hasBasis_nhds_one_unitFiltration (K := K)).mem_iff.mp hW
  exact ⟨N, hN⟩

/-- **Sharpness counterexample for the finite Vitali covering inequality at `C = 1`.**
On `Kˣ` with normalized Haar measure `μ = TauCeti.localMulHaar K` and the `C = 1` D'-sequence
`U = unitFiltrationDSeq K`:
- Let `B = U 0 \ {1}` and `F' = {x • U k | x ∈ B, x • U k ⊆ B}`.
- Then `B` is measurable, `μ (B * U 0) = 1 < ⊤`, `μ B = 1`, and for every `x ∈ B` there exists
  `k : ℕ` with `x • U k ∈ F'`.
- Yet for EVERY finite pairwise disjoint subfamily `{x i • U (k i)}_{i : Fin N}` contained in `F'`,
  `∑ i, μ (U (k i)) < μ B / 1`, demonstrating that strict `>` cannot hold at the sharp constant
  `C = 1`. -/
theorem exists_no_strict_fin_disjoint_covering_unitFiltration
    [MeasurableSpace Kˣ] [BorelSpace Kˣ] :
    let μ := TauCeti.localMulHaar K
    let U := unitFiltrationDSeq K
    let B : Set Kˣ := U 0 \ {1}
    let F' : Set (Set Kˣ) := {S | ∃ x ∈ B, ∃ k : ℕ, S = x • U k ∧ x • U k ⊆ B}
    IsDPrimeSequence μ U 1 ∧
      MeasurableSet B ∧
      μ (B * U 0) ≠ ⊤ ∧
      μ B = 1 ∧
      (∀ x ∈ B, ∃ k : ℕ, x • U k ∈ F') ∧
      (∀ (N : ℕ) (x : Fin N → Kˣ) (k : Fin N → ℕ),
        (∀ i, x i ∈ B) →
        (∀ i, x i • U (k i) ∈ F') →
        Pairwise (fun i j ↦ Disjoint (x i • U (k i)) (x j • U (k j))) →
        ∑ i : Fin N, μ (U (k i)) < μ B / (1 : ℝ≥0)) := by
  intro μ U B F'
  have hU_dp : IsDPrimeSequence μ U 1 := isDPrimeSequence_unitFiltrationDSeq μ
  have hB_meas : MeasurableSet B :=
    (isOpen_unitFiltrationDSeq 0).measurableSet.diff (measurableSet_singleton (1 : Kˣ))
  have hBU_sub : B * U 0 ⊆ U 0 := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (TauCeti.unitFiltration K 0).mul_mem ha.1 hb
  have hU0_meas : μ (U 0) = 1 := TauCeti.localMulHaar_unitFiltration_zero_raw K
  have hBU_ne_top : μ (B * U 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hU0_meas]; exact ENNReal.one_ne_top) (measure_mono hBU_sub)
  have hno_atom : μ {1} = 0 := by
    have hinf : ∀ n : ℕ, μ {1} ≤ μ (U n) := fun n ↦
      measure_mono (Set.singleton_subset_iff.mpr (TauCeti.unitFiltration K n).one_mem)
    have hdiv : ∀ n : ℕ, 2 * μ (U (n + 2)) ≤ μ (U (n + 1)) := by
      intro n
      have hss : TauCeti.unitFiltration K (n + 2) < TauCeti.unitFiltration K (n + 1) :=
        TauCeti.unitFiltration_succ_lt (K := K) (Nat.succ_ne_zero n)
      have hset_ss : U (n + 2) ⊂ U (n + 1) := by
        refine ⟨TauCeti.unitFiltration_antitone (Nat.le_succ (n + 1)), ?_⟩
        intro hsub
        exact hss.not_ge hsub
      obtain ⟨g, hg, hgn⟩ := Set.exists_of_ssubset hset_ss
      have hdisj : Disjoint (U (n + 2)) (g • U (n + 2)) := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        obtain ⟨u, hu, rfl⟩ := hy2
        have hg_mem : g ∈ TauCeti.unitFiltration K (n + 2) := by
          have : g = (g * u) * u⁻¹ := by group
          rw [this]
          exact (TauCeti.unitFiltration K (n + 2)).mul_mem hy1
            ((TauCeti.unitFiltration K (n + 2)).inv_mem hu)
        exact hgn hg_mem
      have hunion : U (n + 2) ∪ g • U (n + 2) ⊆ U (n + 1) := by
        refine Set.union_subset (TauCeti.unitFiltration_antitone (Nat.le_succ (n + 1))) ?_
        rintro _ ⟨u, hu, rfl⟩
        exact (TauCeti.unitFiltration K (n + 1)).mul_mem hg
          (TauCeti.unitFiltration_antitone (Nat.le_succ (n + 1)) hu)
      calc
        2 * μ (U (n + 2)) = μ (U (n + 2)) + μ (U (n + 2)) := two_mul _
        _ = μ (U (n + 2)) + μ (g • U (n + 2)) := by rw [measure_smul μ g]
        _ = μ (U (n + 2) ∪ g • U (n + 2)) :=
              (measure_union hdisj ((isOpen_unitFiltrationDSeq (n + 2)).smul g).measurableSet).symm
        _ ≤ μ (U (n + 1)) := measure_mono hunion
    have hpow : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n * μ (U (n + 1)) ≤ μ (U 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          (2 : ℝ≥0∞) ^ (n + 1) * μ (U (n + 2))
              = (2 : ℝ≥0∞) ^ n * (2 * μ (U (n + 2))) := by ring
          _ ≤ (2 : ℝ≥0∞) ^ n * μ (U (n + 1)) := mul_le_mul_right (hdiv n) _
          _ ≤ μ (U 1) := ih
    have hU1_le : μ (U 1) ≤ 1 := by
      rw [← hU0_meas]
      exact measure_mono (TauCeti.unitFiltration_antitone (Nat.zero_le 1))
    by_contra hpos
    have hne0 : μ {1} ≠ 0 := hpos
    have hle1 : μ {1} ≤ 1 := hU0_meas ▸ hinf 0
    have hfin : μ {1} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (μ {1}).toReal)
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by
      have := Nat.lt_two_pow_self (n := n)
      exact_mod_cast this
    have hreal_pos : 0 < (μ {1}).toReal := ENNReal.toReal_pos hne0 hfin
    have h1 : 1 < (2 : ℝ) ^ n * (μ {1}).toReal := by
      have hgt : 1 / (μ {1}).toReal < (2 : ℝ) ^ n := hn.trans h2n
      rwa [div_lt_iff₀ hreal_pos] at hgt
    have h2 : (2 : ℝ≥0∞) ^ n * μ {1} ≤ 1 := by
      calc
        (2 : ℝ≥0∞) ^ n * μ {1} ≤ (2 : ℝ≥0∞) ^ n * μ (U (n + 1)) := mul_le_mul_right (hinf (n + 1)) _
        _ ≤ μ (U 1) := hpow n
        _ ≤ 1 := hU1_le
    have h3 : (2 : ℝ) ^ n * (μ {1}).toReal ≤ 1 := by
      have hto : ((2 : ℝ≥0∞) ^ n * μ {1}).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top h2
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using hto
    linarith
  have hB_meas_eq : μ B = 1 := by
    have h1_sub : ({1} : Set Kˣ) ⊆ U 0 :=
      Set.singleton_subset_iff.mpr (TauCeti.unitFiltration K 0).one_mem
    change μ (U 0 \ {1}) = 1
    rw [measure_sdiff h1_sub
      (measurableSet_singleton (1 : Kˣ)).nullMeasurableSet
      (by rw [hno_atom]; exact ENNReal.zero_ne_top),
      hU0_meas, hno_atom, tsub_zero]
  have hcov : ∀ x ∈ B, ∃ k : ℕ, x • U k ∈ F' := by
    intro x hx
    have hx1 : x ≠ 1 := fun h ↦ hx.2 (Set.mem_singleton_iff.mpr h)
    have hxinv1 : x⁻¹ ≠ 1 := fun h ↦ hx1 (inv_eq_one.mp h)
    have hopen : IsOpen ({x⁻¹}ᶜ : Set Kˣ) := isClosed_singleton.isOpen_compl
    have hmem : (1 : Kˣ) ∈ ({x⁻¹}ᶜ : Set Kˣ) := by
      simp [Set.mem_compl_iff, Set.mem_singleton_iff, hxinv1.symm]
    obtain ⟨k, hk⟩ := hU_dp.exists_subset_nhds _ (hopen.mem_nhds hmem)
    refine ⟨k, x, hx, k, rfl, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(TauCeti.unitFiltration K 0).mul_mem hx.1
      (TauCeti.unitFiltration_antitone (Nat.zero_le k) hu), ?_⟩
    intro heq
    have hxu : x * u = 1 := Set.mem_singleton_iff.mp heq
    have hu_eq : u = x⁻¹ := eq_inv_of_mul_eq_one_right hxu
    exact hk (hu_eq ▸ hu) (Set.mem_singleton _)
  refine ⟨hU_dp, hB_meas, hBU_ne_top, hB_meas_eq, hcov, ?_⟩
  intro N x k hxB hxF hdisj
  have hS_sub : (⋃ i : Fin N, x i • U (k i)) ⊆ B := by
    refine Set.iUnion_subset fun i ↦ ?_
    obtain ⟨_, _, _, heq, hsub⟩ := hxF i
    rwa [heq]
  have hS_closed : IsClosed (⋃ i : Fin N, x i • U (k i)) :=
    isClosed_iUnion_of_finite fun i ↦
      ((isCompact_unitFiltrationDSeq (k i)).image (continuous_const_mul (x i))).isClosed
  have hS_open_compl : IsOpen ((⋃ i : Fin N, x i • U (k i))ᶜ) := hS_closed.isOpen_compl
  have h1_not_mem : (1 : Kˣ) ∉ ⋃ i : Fin N, x i • U (k i) := fun h ↦ (hS_sub h).2 rfl
  let V : Set Kˣ := U 0 ∩ (⋃ i : Fin N, x i • U (k i))ᶜ
  have hV_open : IsOpen V := (isOpen_unitFiltrationDSeq 0).inter hS_open_compl
  have hV_nonempty : V.Nonempty := ⟨1, (TauCeti.unitFiltration K 0).one_mem, h1_not_mem⟩
  have hV_pos : 0 < μ V := hV_open.measure_pos μ hV_nonempty
  have hV_disj : Disjoint (⋃ i : Fin N, x i • U (k i)) V :=
    Set.disjoint_left.mpr fun _ hy hV ↦ hV.2 hy
  have hunion_sub : (⋃ i : Fin N, x i • U (k i)) ∪ V ⊆ U 0 :=
    Set.union_subset (hS_sub.trans Set.sdiff_subset) Set.inter_subset_left
  have hsum_eq : ∑ i : Fin N, μ (U (k i)) = μ (⋃ i : Fin N, x i • U (k i)) := by
    rw [measure_iUnion hdisj fun i ↦ ((isOpen_unitFiltrationDSeq (k i)).smul (x i)).measurableSet]
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ (measure_smul μ (x i) (U (k i))).symm
  rw [hB_meas_eq, ENNReal.coe_one, div_one, hsum_eq]
  have hadd_le : μ (⋃ i : Fin N, x i • U (k i)) + μ V ≤ 1 := by
    rw [← measure_union hV_disj hV_open.measurableSet, ← hU0_meas]
    exact measure_mono hunion_sub
  have hS_ne_top : μ (⋃ i : Fin N, x i • U (k i)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hadd_le)
  exact lt_of_lt_of_le (ENNReal.lt_add_right hS_ne_top hV_pos.ne') hadd_le

end Nonarchimedean

/-! ### Product D'-sequence on `Multiplicative ℝ × Kˣ` and active maximal witnesses -/

section ProductAndWitnesses

/-- The product D'-sequence on `Multiplicative ℝ × Kˣ`, obtained from `archimedeanDSeq` and
`unitFiltrationDSeq K` with doubling constant `2 * 1 = 2`. -/
noncomputable def localProductDSeq (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (k : ℕ) : Set (Multiplicative ℝ × Kˣ) :=
  archimedeanDSeq k ×ˢ unitFiltrationDSeq K k

/-- `localProductDSeq K` is a symmetric open D'-sequence with compact closure and doubling
constant `2` for the product Haar measure on `Multiplicative ℝ × Kˣ`. -/
theorem isDPrimeSequence_localProductDSeq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace Kˣ] [BorelSpace Kˣ] :
    let μ : Measure (Multiplicative ℝ × Kˣ) :=
      archimedeanHaar.prod (TauCeti.localMulHaar K)
    IsDPrimeSequence μ (localProductDSeq K) 2 ∧
      IsSymmetricSeq (localProductDSeq K) ∧
      IsCompact (closure (localProductDSeq K 0)) := by
  intro μ
  have h1 := isDPrimeSequence_archimedeanDSeq
  have h2 := isDPrimeSequence_unitFiltrationDSeq (K := K) (TauCeti.localMulHaar K)
  have hprod := h1.prod h2
  rw [mul_one] at hprod
  refine ⟨hprod, isSymmetricSeq_archimedeanDSeq.prod isSymmetricSeq_unitFiltrationDSeq, ?_⟩
  change IsCompact (closure (archimedeanDSeq 0 ×ˢ unitFiltrationDSeq K 0))
  rw [closure_prod_eq]
  exact isCompact_closure_archimedeanDSeq_zero.prod isCompact_closure_unitFiltrationDSeq_zero

/-- Active non-vacuity witness instantiating the global weak-type `(1, 1)`, global strong-type
`(2, 2)`, and singular-measure (`Measure.dirac 1`) maximal theorems on `Multiplicative ℝ` with
`archimedeanDSeq`, together with the `p`-adic `ℚ_[2]ˣ` D'-sequence with `C = 1`. -/
theorem archimedean_and_padic_maximal_witness :
    let μ : Measure (Multiplicative ℝ) := archimedeanHaar
    let f : Multiplicative ℝ → ℝ :=
      (Multiplicative.ofAdd '' Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    (∀ α : ℝ, 0 < α →
      μ {x | ENNReal.ofReal α < dSeqMaximal μ archimedeanDSeq f x} ≤
        (2 : ℝ≥0∞) / ENNReal.ofReal α * ∫⁻ x, ‖f x‖ₑ ∂μ) ∧
    (∫⁻ x, dSeqMaximal μ archimedeanDSeq f x ^ (2 : ℝ) ∂μ ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) + 1) / ((2 : ℝ) - 1) ^ (2 : ℝ)) *
        ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ∧
    (∀ᵐ x ∂μ, dSeqMaximalMeasure μ (Measure.dirac (1 : Multiplicative ℝ)) archimedeanDSeq x = 0) ∧
    (let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
     let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ
     have _ : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
     IsDPrimeSequence (TauCeti.localMulHaar ℚ_[2]) (unitFiltrationDSeq ℚ_[2]) 1) := by
  intro μ f
  have hU := isDPrimeSequence_archimedeanDSeq
  have hK := isCompact_closure_archimedeanDSeq_zero
  have hf_meas : Measurable f :=
    measurable_const.indicator
      (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image continuous_id).isClosed.measurableSet)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    exact hU.toIsBorelDSequence.measure_lt_dSeqMaximal_le hK f
      (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top
  · exact hU.toIsBorelDSequence.lintegral_rpow_dSeqMaximal_le hK
      hf_meas.eNorm.aemeasurable (by norm_num : (1 : ℝ) < 2)
  · have hsing : Measure.dirac (1 : Multiplicative ℝ) ⟂ₘ μ := by
      refine ⟨{1}ᶜ, (measurableSet_singleton (1 : Multiplicative ℝ)).compl, ?_, ?_⟩
      · simp
      · rw [compl_compl]
        have hsing_img : ({(1 : Multiplicative ℝ)} : Set (Multiplicative ℝ)) =
            Multiplicative.ofAdd '' ({(0 : ℝ)} : Set ℝ) := by
          ext x
          simp
        rw [hsing_img]
        exact (archimedeanHaar_image_ofAdd {(0 : ℝ)}).trans Real.volume_singleton
    exact hU.ae_dSeqMaximalMeasure_eq_zero_of_mutuallySingular hK hsing
  · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ
    have _ : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
    exact isDPrimeSequence_unitFiltrationDSeq (TauCeti.localMulHaar ℚ_[2])

end ProductAndWitnesses

end MeasureTheory
