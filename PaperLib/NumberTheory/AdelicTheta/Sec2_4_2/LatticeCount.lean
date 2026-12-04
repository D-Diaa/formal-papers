/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.NumberTheory.NumberField.SUnits.Lattice

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic

/-!
# S-unit lattice-point counting and dyadic Schwartz-tail summation

This module develops the lattice-point counting estimates for the group of `S`-units of a number
field `K` and the resulting dyadic shell summation bounds for rapidly decaying archimedean
weights over `S`-units.

## Main definitions and results

* `NumberField.AdelicTheta.sUnitRank_eq`: the rank identity
  `NumberField.Units.rank K + #S = Fintype.card (InfinitePlace K) + #S - 1`.
* `NumberField.AdelicTheta.instFiniteTorsionSUnit`: the torsion subgroup of the `S`-units of `K`
  is finite.
* `NumberField.AdelicTheta.finite_preimage_logEmbedding_singleton` and
  `NumberField.AdelicTheta.ncard_preimage_logEmbedding_le`: fibers of the `S`-logarithmic
  embedding are finite with cardinality bounded by the order of the torsion subgroup.
* `NumberField.AdelicTheta.ncard_int_box_le`: box-counting bound for `ℤ^ι`.
* `NumberField.AdelicTheta.exists_ncard_unitLattice_ball_le`: ball-counting bound for
  `TauCeti.NumberField.SUnit.unitLattice S` uniform in the center and radius.
* `NumberField.AdelicTheta.sUnitBox`, `NumberField.AdelicTheta.sUnitBox_eq_empty_of_prod_lt_one`,
  `NumberField.AdelicTheta.finite_sUnitBox`, `NumberField.AdelicTheta.exists_ncard_sUnitBox_le`,
  and `NumberField.AdelicTheta.exists_ncard_sUnitBox_le_of_one_le`: box counting for `S`-units
  with uniform polynomial-in-logarithm bounds.
* `NumberField.AdelicTheta.exists_summable_and_tsum_sUnit_decay_le` and
  `NumberField.AdelicTheta.exists_summable_and_tsum_sUnit_decay_scaled_le`: dyadic shell
  summation bounds for rapidly decaying archimedean weights over `S`-units.
* `NumberField.AdelicTheta.ncard_sUnitBox_rat_empty`: concrete verification on `K = ℚ`, `S = ∅`.
-/

public section

open scoped Finset BigOperators

open Finset Height IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.Units.dirichletUnitTheorem TauCeti.NumberField.SUnit

-- Infinite places carry no computable equality decidability; matching Mathlib's
-- `dirichletUnitTheorem` and `TauCeti.NumberField.SUnit.Lattice` supplies `Fintype` and
-- `PseudoMetricSpace` on `logSpace S`.
attribute [local instance 10] Classical.propDecidable

namespace NumberField.AdelicTheta

noncomputable section

/-! ### Elementary algebraic inequalities -/

/-- For `a, b ≥ 0` and `d : ℕ`, `(a + b) ^ d ≤ 2 ^ d * (a ^ d + b ^ d)`. -/
private theorem add_pow_le_two_pow_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    (a + b) ^ d ≤ 2 ^ d * (a ^ d + b ^ d) := by
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b
    have := le_max_right a b
    linarith
  have h2 : (a + b) ^ d ≤ (2 * max a b) ^ d := pow_le_pow_left₀ (by linarith) h1 d
  have h3 : (max a b) ^ d ≤ a ^ d + b ^ d := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      linarith [pow_nonneg ha d]
    · rw [max_eq_left hba]
      linarith [pow_nonneg hb d]
  calc (a + b) ^ d ≤ (2 * max a b) ^ d := h2
    _ = 2 ^ d * (max a b) ^ d := mul_pow 2 (max a b) d
    _ ≤ 2 ^ d * (a ^ d + b ^ d) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- For a finite nonempty family of nonnegative reals `x : ι → ℝ` and `d : ℕ`,
`(∑ i, x i) ^ d ≤ (Fintype.card ι : ℝ) ^ d * ∑ i, (x i) ^ d`. -/
private theorem sum_pow_le_card_pow_mul_sum_pow {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (d : ℕ) :
    (∑ i, x i) ^ d ≤ (Fintype.card ι : ℝ) ^ d * ∑ i, (x i) ^ d := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hsum : ∑ i, x i ≤ (Fintype.card ι : ℝ) * x i₀ := by
    calc ∑ i, x i ≤ ∑ _i : ι, x i₀ := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
      _ = (Fintype.card ι : ℝ) * x i₀ := by simp
  have hpow : (∑ i, x i) ^ d ≤ ((Fintype.card ι : ℝ) * x i₀) ^ d :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hx i) hsum d
  have hsingle : (x i₀) ^ d ≤ ∑ i, (x i) ^ d :=
    Finset.single_le_sum (f := fun i ↦ (x i) ^ d)
      (fun i _ ↦ pow_nonneg (hx i) d) (Finset.mem_univ i₀)
  calc (∑ i, x i) ^ d ≤ ((Fintype.card ι : ℝ) * x i₀) ^ d := hpow
    _ = (Fintype.card ι : ℝ) ^ d * (x i₀) ^ d := mul_pow _ _ _
    _ ≤ (Fintype.card ι : ℝ) ^ d * ∑ i, (x i) ^ d :=
      mul_le_mul_of_nonneg_left hsingle (by positivity)

/-! ### Section 1: Torsion finiteness and S-unit rank identity -/

/-- The `S`-unit rank identity: `NumberField.Units.rank K + #S` equals
`Fintype.card (InfinitePlace K) + #S - 1`. -/
theorem sUnitRank_eq (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    NumberField.Units.rank K + #S = Fintype.card (InfinitePlace K) + #S - 1 := by
  have hpos : 1 ≤ Fintype.card (InfinitePlace K) := Fintype.card_pos
  rw [NumberField.Units.rank]
  omega

/-- The torsion subgroup of the `S`-units of a number field `K` is finite. -/
instance instFiniteTorsionSUnit (K : Type*) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : Finite (CommGroup.torsion (S.unit K)) := by
  have hfin : {x : S.unit K | logHeight₁ ((x : Kˣ) : K) ≤ 0}.Finite :=
    (NumberField.finite_setOfPred_logHeight₁_le (K := K) 0).preimage
      ((Units.val_injective.comp Subtype.val_injective).injOn)
  have hsub : (CommGroup.torsion (S.unit K) : Set (S.unit K)) ⊆
      {x : S.unit K | logHeight₁ ((x : Kˣ) : K) ≤ 0} := by
    intro x hx
    change logHeight₁ ((x : Kˣ) : K) ≤ 0
    rw [(TauCeti.NumberField.SUnit.logHeight₁_eq_zero_iff x).mpr hx]
  exact (hfin.subset hsub).to_subtype

/-- Each fiber of the `S`-logarithmic embedding `logEmbedding S` is finite. -/
theorem finite_preimage_logEmbedding_singleton (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (y : logSpace S) :
    {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
      logEmbedding S (Additive.ofMul ξ) = y}.Finite := by
  by_cases hne :
      ({ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
        logEmbedding S (Additive.ofMul ξ) = y}).Nonempty
  · obtain ⟨ξ₀, hξ₀⟩ := hne
    have hsub :
        {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
          logEmbedding S (Additive.ofMul ξ) = y} ⊆
        (fun ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) ↦
          ξ₀ * (ζ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)) '' Set.univ := by
      intro ξ hξ
      have hker : logEmbedding S (Additive.ofMul (ξ₀⁻¹ * ξ)) = 0 := by
        rw [ofMul_mul, map_add, ofMul_inv, map_neg, hξ, hξ₀, neg_add_cancel]
      have htor : ξ₀⁻¹ * ξ ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
        (TauCeti.NumberField.SUnit.logEmbedding_eq_zero_iff S).mp hker
      exact ⟨⟨ξ₀⁻¹ * ξ, htor⟩, Set.mem_univ _, by simp⟩
    exact (Set.finite_univ.image _).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- The cardinality of any fiber of `logEmbedding S` is at most the cardinality of the torsion
subgroup of the `S`-units. -/
theorem ncard_preimage_logEmbedding_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (y : logSpace S) :
    {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
      logEmbedding S (Additive.ofMul ξ) = y}.ncard ≤
      Nat.card (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) := by
  by_cases hne :
      ({ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
        logEmbedding S (Additive.ofMul ξ) = y}).Nonempty
  · obtain ⟨ξ₀, hξ₀⟩ := hne
    let f : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
        (S : Set (HeightOneSpectrum (𝓞 K))).unit K :=
      fun ζ ↦ ξ₀ * (ζ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    have hsub :
        {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
          logEmbedding S (Additive.ofMul ξ) = y} ⊆ f '' Set.univ := by
      intro ξ hξ
      have hker : logEmbedding S (Additive.ofMul (ξ₀⁻¹ * ξ)) = 0 := by
        rw [ofMul_mul, map_add, ofMul_inv, map_neg, hξ, hξ₀, neg_add_cancel]
      have htor : ξ₀⁻¹ * ξ ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
        (TauCeti.NumberField.SUnit.logEmbedding_eq_zero_iff S).mp hker
      exact ⟨⟨ξ₀⁻¹ * ξ, htor⟩, Set.mem_univ _, by simp [f]⟩
    calc {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
            logEmbedding S (Additive.ofMul ξ) = y}.ncard
        ≤ (f '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.finite_univ.image f)
      _ ≤ (Set.univ : Set (CommGroup.torsion
            ((S : Set (HeightOneSpectrum (𝓞 K))).unit K))).ncard :=
          Set.ncard_image_le Set.finite_univ
      _ = Nat.card (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :=
          Set.ncard_univ _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.ncard_empty]
    exact Nat.zero_le _

/-! ### Section 2: Box-counting for `ℤ^ι` and ball-counting for `unitLattice S` -/

/-- Box-counting bound for the integer lattice `ℤ^ι`: the set of lattice points within `ℓ^∞`
distance `R ≥ 0` of any center `a : ι → ℝ` is finite and has cardinality at most
`(2 * R + 1) ^ Fintype.card ι`. -/
theorem ncard_int_box_le {ι : Type*} [Fintype ι] (a : ι → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ({z : ι → ℤ | ∀ i, |(z i : ℝ) - a i| ≤ R}).Finite ∧
      (({z : ι → ℤ | ∀ i, |(z i : ℝ) - a i| ≤ R}).ncard : ℝ) ≤
        (2 * R + 1) ^ Fintype.card ι := by
  let box : ι → Finset ℤ := fun i ↦ Finset.Icc ⌈a i - R⌉ ⌊a i + R⌋
  let P : Finset (ι → ℤ) := Fintype.piFinset box
  have hsub : {z : ι → ℤ | ∀ i, |(z i : ℝ) - a i| ≤ R} ⊆ (P : Set (ι → ℤ)) := by
    intro z hz
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have hi := abs_le.mp (hz i)
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hfin : ({z : ι → ℤ | ∀ i, |(z i : ℝ) - a i| ≤ R}).Finite :=
    P.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have hcard_le : ({z : ι → ℤ | ∀ i, |(z i : ℝ) - a i| ≤ R}).ncard ≤ P.card := by
    rw [← Set.ncard_coe_finset P]
    exact Set.ncard_le_ncard hsub P.finite_toSet
  have hbox_card (i : ι) : ((box i).card : ℝ) ≤ 2 * R + 1 := by
    rw [Int.card_Icc]
    have hceil : a i - R ≤ (⌈a i - R⌉ : ℝ) := Int.le_ceil (a i - R)
    have hfloor : (⌊a i + R⌋ : ℝ) ≤ a i + R := Int.floor_le (a i + R)
    have hdiff : ((⌊a i + R⌋ + 1 - ⌈a i - R⌉ : ℤ) : ℝ) ≤ 2 * R + 1 := by
      push_cast
      linarith
    by_cases hneg : 0 ≤ ⌊a i + R⌋ + 1 - ⌈a i - R⌉
    · have hcast : (((⌊a i + R⌋ + 1 - ⌈a i - R⌉).toNat : ℕ) : ℝ) =
          ((⌊a i + R⌋ + 1 - ⌈a i - R⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hneg
      rw [hcast]
      exact hdiff
    · have hzero : (⌊a i + R⌋ + 1 - ⌈a i - R⌉).toNat = 0 :=
        Int.toNat_of_nonpos (le_of_not_ge hneg)
      rw [hzero]
      simp
      linarith
  calc (({z : ι → ℤ | ∀ i, |(z i : ℝ) - a i| ≤ R}).ncard : ℝ)
      ≤ (P.card : ℝ) := Nat.cast_le.mpr hcard_le
    _ = ∏ i : ι, ((box i).card : ℝ) := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ _i : ι, (2 * R + 1) :=
        Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hbox_card i)
    _ = (2 * R + 1) ^ Fintype.card ι := by simp

/-- Ball-counting bound for the `S`-unit lattice `unitLattice S`: there exists `C_L ≥ 0`
(depending only on `K` and `S`) such that for every center `y₀ : logSpace S` and radius `R ≥ 0`,
`unitLattice S ∩ closedBall y₀ R` is finite of cardinality at most
`(2 * C_L * R + 1) ^ (NumberField.Units.rank K + #S)`. -/
theorem exists_ncard_unitLattice_ball_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ (y₀ : logSpace S) {R : ℝ}, 0 ≤ R →
      ((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall y₀ R).Finite ∧
        ((((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall y₀ R).ncard : ℝ) ≤
          (2 * C_L * R + 1) ^ (NumberField.Units.rank K + #S)) := by
  let d := NumberField.Units.rank K + Nat.card (S : Set (HeightOneSpectrum (𝓞 K)))
  let bZ : Module.Basis (Fin d) ℤ (unitLattice S) := basisUnitLattice S
  let bR : Module.Basis (Fin d) ℝ (logSpace S) := bZ.ofZLatticeBasis ℝ (unitLattice S)
  let L : logSpace S →L[ℝ] (Fin d → ℝ) := bR.equivFun.toLinearMap.toContinuousLinearMap
  have hd : d = NumberField.Units.rank K + #S := by
    simp [d]
  refine ⟨‖L‖, norm_nonneg L, fun y₀ R hR ↦ ?_⟩
  let a : Fin d → ℝ := L y₀
  let B : Set (Fin d → ℤ) := {z : Fin d → ℤ | ∀ i, |(z i : ℝ) - a i| ≤ ‖L‖ * R}
  have hbox := ncard_int_box_le a (mul_nonneg (norm_nonneg L) hR)
  let g : (Fin d → ℤ) → logSpace S := fun z ↦ ∑ i, (z i : ℝ) • bR i
  have hsub : ((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall y₀ R) ⊆ g '' B := by
    rintro y ⟨hyL, hyB⟩
    let z : Fin d → ℤ := bZ.repr ⟨y, hyL⟩
    have hz_eq : ∀ i : Fin d, (z i : ℝ) = L y i := by
      intro i
      change ((bZ.repr ⟨y, hyL⟩ i : ℤ) : ℝ) = bR.repr y i
      exact (bZ.ofZLatticeBasis_repr_apply ℝ (unitLattice S) ⟨y, hyL⟩ i).symm
    have hzB : z ∈ B := by
      intro i
      rw [hz_eq i, ← Pi.sub_apply, ← map_sub]
      have hcoord : |L (y - y₀) i| ≤ ‖L (y - y₀)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (L (y - y₀)) i
      have hnorm : ‖y - y₀‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hyB
      exact hcoord.trans ((L.le_opNorm (y - y₀)).trans
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg L)))
    have hgz : g z = y := by
      simp [g, hz_eq, L, Module.Basis.equivFun_apply]
    exact ⟨z, hzB, hgz⟩
  have hfin : ((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall y₀ R).Finite :=
    (hbox.1.image g).subset hsub
  refine ⟨hfin, ?_⟩
  have hcard1 : ((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall y₀ R).ncard ≤ B.ncard :=
    (Set.ncard_le_ncard hsub (hbox.1.image g)).trans (Set.ncard_image_le hbox.1)
  have hcard2 : (B.ncard : ℝ) ≤ (2 * (‖L‖ * R) + 1) ^ Fintype.card (Fin d) := hbox.2
  calc (((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall y₀ R).ncard : ℝ)
      ≤ (B.ncard : ℝ) := Nat.cast_le.mpr hcard1
    _ ≤ (2 * (‖L‖ * R) + 1) ^ Fintype.card (Fin d) := hcard2
    _ = (2 * ‖L‖ * R + 1) ^ (NumberField.Units.rank K + #S) := by
        rw [Fintype.card_fin, ← mul_assoc]
        exact congrArg ((2 * ‖L‖ * R + 1) ^ ·) hd

/-! ### Section 3: S-unit box counting -/

/-- The `S`-unit box determined by upper bounds `B_inf` at the infinite places (for `w(ξ)^{m_w}`)
and `B_fin` at the finite places `v ∈ S` (for `|ξ|_v`). -/
def sUnitBox (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (B_inf : InfinitePlace K → ℝ) (B_fin : S → ℝ) :
    Set ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
  {ξ | (∀ w : InfinitePlace K, w ((ξ : Kˣ) : K) ^ w.mult ≤ B_inf w) ∧
    (∀ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K) ≤ B_fin v)}

/-- Membership characterization for `sUnitBox`. -/
@[simp]
theorem mem_sUnitBox_iff {K : Type*} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    {B_inf : InfinitePlace K → ℝ} {B_fin : S → ℝ}
    {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K} :
    ξ ∈ sUnitBox K S B_inf B_fin ↔
      (∀ w : InfinitePlace K, w ((ξ : Kˣ) : K) ^ w.mult ≤ B_inf w) ∧
        (∀ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K) ≤ B_fin v) :=
  Iff.rfl

/-- Product formula for `S`-units in multiplicative form. -/
private theorem prod_infinite_mul_prod_finite_eq_one
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    (∏ w : InfinitePlace K, w ((ξ : Kˣ) : K) ^ w.mult) *
      (∏ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K)) = 1 := by
  have hx : ((ξ : Kˣ) : K) ≠ 0 := (ξ : Kˣ).ne_zero
  have hpos_inf : ∀ w : InfinitePlace K, 0 < w ((ξ : Kˣ) : K) :=
    fun w ↦ InfinitePlace.pos_iff.mpr hx
  have hpos_fin : ∀ v : S, 0 < FinitePlace.mk v.1 ((ξ : Kˣ) : K) :=
    fun v ↦ FinitePlace.pos_iff.mpr hx
  have hprod_pos :
      0 < (∏ w : InfinitePlace K, w ((ξ : Kˣ) : K) ^ w.mult) *
        (∏ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K)) :=
    mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (hpos_inf w) _)
      (Finset.prod_pos fun v _ ↦ hpos_fin v)
  have hlog :
      Real.log ((∏ w : InfinitePlace K, w ((ξ : Kˣ) : K) ^ w.mult) *
        (∏ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K))) = 0 := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (pow_pos (hpos_inf w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hpos_fin v).ne'),
      Real.log_prod (fun w _ ↦ (pow_pos (hpos_inf w) _).ne'),
      Real.log_prod (fun v _ ↦ (hpos_fin v).ne')]
    simp_rw [Real.log_pow]
    exact sum_mult_mul_log_add_sum_log_finitePlace S ξ
  exact Real.eq_one_of_pos_of_log_eq_zero hprod_pos hlog

/-- If the product of all box bounds is strictly less than `1`, then `sUnitBox` is empty. -/
theorem sUnitBox_eq_empty_of_prod_lt_one (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {B_inf : InfinitePlace K → ℝ} {B_fin : S → ℝ}
    (hB_inf : ∀ w, 0 ≤ B_inf w)
    (hprod : (∏ w : InfinitePlace K, B_inf w) * (∏ v : S, B_fin v) < 1) :
    sUnitBox K S B_inf B_fin = ∅ := by
  ext ξ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hξ
  have hle_inf : ∏ w : InfinitePlace K, w ((ξ : Kˣ) : K) ^ w.mult ≤
      ∏ w : InfinitePlace K, B_inf w :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _) (fun w _ ↦ hξ.1 w)
  have hle_fin : ∏ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K) ≤ ∏ v : S, B_fin v :=
    Finset.prod_le_prod₀ (fun v _ ↦ (FinitePlace.mk v.1).1.nonneg _) (fun v _ ↦ hξ.2 v)
  have h1 : (1 : ℝ) ≤ (∏ w : InfinitePlace K, B_inf w) * (∏ v : S, B_fin v) := by
    rw [← prod_infinite_mul_prod_finite_eq_one S ξ]
    exact mul_le_mul hle_inf hle_fin
      (Finset.prod_nonneg fun v _ ↦ (FinitePlace.mk v.1).1.nonneg _)
      (Finset.prod_nonneg fun w _ ↦ hB_inf w)
  linarith

/-- Helper: every element of `sUnitBox` maps under `logEmbedding S` into an explicit closed ball
of radius `Real.log P / 2`. -/
private theorem logEmbedding_mem_closedBall_of_mem_sUnitBox
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {B_inf : InfinitePlace K → ℝ} {B_fin : S → ℝ}
    (hB_inf : ∀ w, 0 < B_inf w) (hB_fin : ∀ v, 0 < B_fin v)
    {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hξ : ξ ∈ sUnitBox K S B_inf B_fin) :
    let P := (∏ w : InfinitePlace K, B_inf w) * (∏ v : S, B_fin v)
    let y₀ : logSpace S :=
      Sum.elim (fun w ↦ Real.log (B_inf w.1) - Real.log P / 2)
        (fun v ↦ Real.log (B_fin v) - Real.log P / 2)
    logEmbedding S (Additive.ofMul ξ) ∈ Metric.closedBall y₀ (Real.log P / 2) := by
  intro P y₀
  have hlogP : Real.log P = (∑ w : InfinitePlace K, Real.log (B_inf w)) +
      ∑ v : S, Real.log (B_fin v) := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (hB_inf w).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hB_fin v).ne'),
      Real.log_prod (fun w _ ↦ (hB_inf w).ne'),
      Real.log_prod (fun v _ ↦ (hB_fin v).ne')]
  have hx : ((ξ : Kˣ) : K) ≠ 0 := (ξ : Kˣ).ne_zero
  have hu_le : ∀ w : InfinitePlace K,
      w.mult * Real.log (w ((ξ : Kˣ) : K)) ≤ Real.log (B_inf w) := by
    intro w
    have hpos : 0 < w ((ξ : Kˣ) : K) ^ w.mult := pow_pos (InfinitePlace.pos_iff.mpr hx) _
    rw [← Real.log_pow]
    exact Real.log_le_log hpos (hξ.1 w)
  have hv_le : ∀ v : S, Real.log (FinitePlace.mk v.1 ((ξ : Kˣ) : K)) ≤ Real.log (B_fin v) := by
    intro v
    exact Real.log_le_log (FinitePlace.pos_iff.mpr hx) (hξ.2 v)
  have hsum0 : (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((ξ : Kˣ) : K))) +
      ∑ v : S, Real.log (FinitePlace.mk v.1 ((ξ : Kˣ) : K)) = 0 :=
    sum_mult_mul_log_add_sum_log_finitePlace S ξ
  have hP_ge_one : 1 ≤ P := by
    by_contra hlt
    have hempty :=
      sUnitBox_eq_empty_of_prod_lt_one K S (fun w ↦ (hB_inf w).le) (not_le.mp hlt)
    rw [hempty] at hξ
    exact hξ
  have hlogP_nonneg : 0 ≤ Real.log P := Real.log_nonneg hP_ge_one
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  cases i with
  | inl w =>
    simp only [y₀, logEmbedding_apply_inl, Sum.elim_inl]
    have hupper := hu_le w.1
    have hrem : ∑ w' ∈ Finset.univ.erase w.1, (w'.mult : ℝ) * Real.log (w' ((ξ : Kˣ) : K)) ≤
        ∑ w' ∈ Finset.univ.erase w.1, Real.log (B_inf w') :=
      Finset.sum_le_sum fun w' _ ↦ hu_le w'
    have hrem_v : ∑ v : S, Real.log (FinitePlace.mk v.1 ((ξ : Kˣ) : K)) ≤
        ∑ v : S, Real.log (B_fin v) :=
      Finset.sum_le_sum fun v _ ↦ hv_le v
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun w' : InfinitePlace K ↦ (w'.mult : ℝ) * Real.log (w' ((ξ : Kˣ) : K)))
      (Finset.mem_univ w.1)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun w' : InfinitePlace K ↦ Real.log (B_inf w'))
      (Finset.mem_univ w.1)
    constructor <;> linarith
  | inr v =>
    simp only [y₀, logEmbedding_apply_inr, Sum.elim_inr]
    have hupper := hv_le v
    have hrem_w : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((ξ : Kˣ) : K)) ≤
        ∑ w : InfinitePlace K, Real.log (B_inf w) :=
      Finset.sum_le_sum fun w _ ↦ hu_le w
    have hrem_v : ∑ v' ∈ Finset.univ.erase v, Real.log (FinitePlace.mk v'.1 ((ξ : Kˣ) : K)) ≤
        ∑ v' ∈ Finset.univ.erase v, Real.log (B_fin v') :=
      Finset.sum_le_sum fun v' _ ↦ hv_le v'
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun v' : S ↦ Real.log (FinitePlace.mk v'.1 ((ξ : Kˣ) : K)))
      (Finset.mem_univ v)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun v' : S ↦ Real.log (B_fin v'))
      (Finset.mem_univ v)
    constructor <;> linarith

/-- Every `S`-unit box with positive bounds is finite. -/
theorem finite_sUnitBox (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {B_inf : InfinitePlace K → ℝ} {B_fin : S → ℝ}
    (hB_inf : ∀ w, 0 < B_inf w) (hB_fin : ∀ v, 0 < B_fin v) :
    (sUnitBox K S B_inf B_fin).Finite := by
  let P := (∏ w : InfinitePlace K, B_inf w) * (∏ v : S, B_fin v)
  by_cases hP : P < 1
  · rw [sUnitBox_eq_empty_of_prod_lt_one K S (fun w ↦ (hB_inf w).le) hP]
    exact Set.finite_empty
  · have hlogP_nonneg : 0 ≤ Real.log P := Real.log_nonneg (not_lt.mp hP)
    obtain ⟨C_L, _, hball⟩ := exists_ncard_unitLattice_ball_le K S
    let y₀ : logSpace S :=
      Sum.elim (fun w ↦ Real.log (B_inf w.1) - Real.log P / 2)
        (fun v ↦ Real.log (B_fin v) - Real.log P / 2)
    let T : Set (logSpace S) :=
      (unitLattice S : Set (logSpace S)) ∩ Metric.closedBall y₀ (Real.log P / 2)
    have hT_fin : T.Finite := (hball y₀ (by linarith)).1
    have hsub : sUnitBox K S B_inf B_fin ⊆
        ⋃ y ∈ T, {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
          logEmbedding S (Additive.ofMul ξ) = y} := by
      intro ξ hξ
      refine Set.mem_biUnion ?_ rfl
      exact ⟨logEmbedding_mem_unitLattice S _,
        logEmbedding_mem_closedBall_of_mem_sUnitBox S hB_inf hB_fin hξ⟩
    exact (hT_fin.biUnion fun y _ ↦ finite_preimage_logEmbedding_singleton K S y).subset hsub

/-- Uniform `S`-unit box-counting theorem: there exist constants `C₁, C₂ > 0`, depending only on
`K` and `S`, such that for all positive bounds `B_inf` and `B_fin` with total product `P`,
`sUnitBox K S B_inf B_fin` is finite and has cardinality at most
`C₁ * (max 0 (Real.log P)) ^ (NumberField.Units.rank K + #S) + C₂`. -/
theorem exists_ncard_sUnitBox_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (B_inf : InfinitePlace K → ℝ) (B_fin : S → ℝ),
        (∀ w, 0 < B_inf w) → (∀ v, 0 < B_fin v) →
        (sUnitBox K S B_inf B_fin).Finite ∧
          ((sUnitBox K S B_inf B_fin).ncard : ℝ) ≤
            C₁ * (max 0 (Real.log ((∏ w : InfinitePlace K, B_inf w) *
              (∏ v : S, B_fin v)))) ^ (NumberField.Units.rank K + #S) + C₂ := by
  obtain ⟨C_L, hC_L, hball⟩ := exists_ncard_unitLattice_ball_le K S
  let d := NumberField.Units.rank K + #S
  let tor : ℕ := Nat.card (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K))
  have htor_pos : 0 < (tor : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let C₁ : ℝ := (tor : ℝ) * 2 ^ d * (C_L + 1) ^ d
  let C₂ : ℝ := (tor : ℝ) * 2 ^ d
  refine ⟨C₁, C₂, by positivity, by positivity, fun B_inf B_fin hB_inf hB_fin ↦ ?_⟩
  refine ⟨finite_sUnitBox K S hB_inf hB_fin, ?_⟩
  let P := (∏ w : InfinitePlace K, B_inf w) * (∏ v : S, B_fin v)
  by_cases hP : P < 1
  · rw [sUnitBox_eq_empty_of_prod_lt_one K S (fun w ↦ (hB_inf w).le) hP, Set.ncard_empty]
    simp only [Nat.cast_zero]
    have hnonneg : 0 ≤ C₁ * (max 0 (Real.log P)) ^ d := by positivity
    linarith [show 0 < C₂ by positivity]
  · have hlogP_nonneg : 0 ≤ Real.log P := Real.log_nonneg (not_lt.mp hP)
    let y₀ : logSpace S :=
      Sum.elim (fun w ↦ Real.log (B_inf w.1) - Real.log P / 2)
        (fun v ↦ Real.log (B_fin v) - Real.log P / 2)
    let T : Set (logSpace S) :=
      (unitLattice S : Set (logSpace S)) ∩ Metric.closedBall y₀ (Real.log P / 2)
    have hT := hball y₀ (R := Real.log P / 2) (by linarith)
    have hT_fin : T.Finite := hT.1
    have hT_card : (T.ncard : ℝ) ≤ (2 * C_L * (Real.log P / 2) + 1) ^ d := hT.2
    have hsub : sUnitBox K S B_inf B_fin ⊆
        ⋃ y ∈ T, {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
          logEmbedding S (Additive.ofMul ξ) = y} := by
      intro ξ hξ
      refine Set.mem_biUnion ?_ rfl
      exact ⟨logEmbedding_mem_unitLattice S _,
        logEmbedding_mem_closedBall_of_mem_sUnitBox S hB_inf hB_fin hξ⟩
    let Tfin : Finset (logSpace S) := hT_fin.toFinset
    have hsub_fin : sUnitBox K S B_inf B_fin ⊆
        ⋃ y ∈ Tfin, {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
          logEmbedding S (Additive.ofMul ξ) = y} := by
      intro ξ hξ
      obtain ⟨y, hyT, hyξ⟩ := Set.mem_iUnion₂.mp (hsub hξ)
      exact Set.mem_biUnion (hT_fin.mem_toFinset.mpr hyT) hyξ
    have hncard_union :
        (sUnitBox K S B_inf B_fin).ncard ≤ T.ncard * tor := by
      have h1 : (sUnitBox K S B_inf B_fin).ncard ≤
          (⋃ y ∈ Tfin, {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
            logEmbedding S (Additive.ofMul ξ) = y}).ncard :=
        Set.ncard_le_ncard hsub_fin
          (Tfin.finite_toSet.biUnion fun y _ ↦ finite_preimage_logEmbedding_singleton K S y)
      have h2 :
          (⋃ y ∈ Tfin, {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
            logEmbedding S (Additive.ofMul ξ) = y}).ncard ≤
          ∑ y ∈ Tfin, ({ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
            logEmbedding S (Additive.ofMul ξ) = y}).ncard :=
        Finset.set_ncard_biUnion_le Tfin _
      have h3 : ∑ y ∈ Tfin, ({ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
            logEmbedding S (Additive.ofMul ξ) = y}).ncard ≤ ∑ _y ∈ Tfin, tor :=
        Finset.sum_le_sum fun y _ ↦ ncard_preimage_logEmbedding_le K S y
      have h4 : ∑ _y ∈ Tfin, tor = T.ncard * tor := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hT_fin]
      exact h1.trans (h2.trans (h3.trans_eq h4))
    have hstep1 : ((sUnitBox K S B_inf B_fin).ncard : ℝ) ≤
        (tor : ℝ) * (C_L * Real.log P + 1) ^ d := by
      have hcast : ((sUnitBox K S B_inf B_fin).ncard : ℝ) ≤ (T.ncard : ℝ) * (tor : ℝ) := by
        exact_mod_cast hncard_union
      have hsimp : 2 * C_L * (Real.log P / 2) + 1 = C_L * Real.log P + 1 := by ring
      rw [hsimp] at hT_card
      calc ((sUnitBox K S B_inf B_fin).ncard : ℝ)
          ≤ (T.ncard : ℝ) * (tor : ℝ) := hcast
        _ ≤ (C_L * Real.log P + 1) ^ d * (tor : ℝ) :=
            mul_le_mul_of_nonneg_right hT_card htor_pos.le
        _ = (tor : ℝ) * (C_L * Real.log P + 1) ^ d := mul_comm _ _
    have hpow : (C_L * Real.log P + 1) ^ d ≤
        2 ^ d * ((C_L * Real.log P) ^ d + 1 ^ d) :=
      add_pow_le_two_pow_mul_add (mul_nonneg hC_L hlogP_nonneg) zero_le_one d
    have hCL_le : (C_L * Real.log P) ^ d ≤ (C_L + 1) ^ d * (Real.log P) ^ d := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hC_L (by linarith) d) (pow_nonneg hlogP_nonneg d)
    have hmax : max 0 (Real.log P) = Real.log P := max_eq_right hlogP_nonneg
    rw [hmax]
    calc ((sUnitBox K S B_inf B_fin).ncard : ℝ)
        ≤ (tor : ℝ) * (C_L * Real.log P + 1) ^ d := hstep1
      _ ≤ (tor : ℝ) * (2 ^ d * ((C_L * Real.log P) ^ d + 1)) := by
          simpa using mul_le_mul_of_nonneg_left hpow htor_pos.le
      _ ≤ (tor : ℝ) * (2 ^ d * ((C_L + 1) ^ d * (Real.log P) ^ d + 1)) := by
          gcongr
      _ = C₁ * (Real.log P) ^ d + C₂ := by
          simp only [C₁, C₂]
          ring

/-- Corollary of `exists_ncard_sUnitBox_le` stated with the exponent
`Fintype.card (InfinitePlace K) + #S - 1` when the box volume product satisfies `1 ≤ P`. -/
theorem exists_ncard_sUnitBox_le_of_one_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (B_inf : InfinitePlace K → ℝ) (B_fin : S → ℝ),
        (∀ w, 0 < B_inf w) → (∀ v, 0 < B_fin v) →
        1 ≤ (∏ w : InfinitePlace K, B_inf w) * (∏ v : S, B_fin v) →
        (sUnitBox K S B_inf B_fin).Finite ∧
          ((sUnitBox K S B_inf B_fin).ncard : ℝ) ≤
            C₁ * (Real.log ((∏ w : InfinitePlace K, B_inf w) *
              (∏ v : S, B_fin v))) ^ (Fintype.card (InfinitePlace K) + #S - 1) + C₂ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := exists_ncard_sUnitBox_le K S
  refine ⟨C₁, C₂, hC₁, hC₂, fun B_inf B_fin hB_inf hB_fin hP ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := h B_inf B_fin hB_inf hB_fin
  rw [sUnitRank_eq, max_eq_right (Real.log_nonneg hP)] at hcard
  exact ⟨hfin, hcard⟩

/-! ### Section 4: Dyadic shell summation over S-units -/

/-- Product of summable nonnegative functions over `ℕ` indexed by a `Fin n` is summable over
`Fin n → ℕ` with `tsum` equal to the product of the individual `tsum`s. -/
private theorem summable_and_tsum_prod_fin :
    ∀ (n : ℕ) {f : Fin n → ℕ → ℝ}, (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
      Summable (fun k : Fin n → ℕ ↦ ∏ i, f i (k i)) ∧
        ∑' k : Fin n → ℕ, ∏ i, f i (k i) = ∏ i, ∑' m, f i m
  | 0, f, _, _ => by
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      simp
  | n + 1, f, hf0, hfs => by
      have ih := summable_and_tsum_prod_fin n
        (f := fun i : Fin n ↦ f i.succ)
        (fun i k ↦ hf0 i.succ k)
        (fun i ↦ hfs i.succ)
      let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
      have he_eq : ∀ p : ℕ × (Fin n → ℕ),
          (∏ i : Fin (n + 1), f i (e p i)) =
            f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
        intro p
        rw [Fin.prod_univ_succ]
        simp [e, Fin.consEquiv]
      have hprod_sum :
          Summable (fun p : ℕ × (Fin n → ℕ) ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) := by
        rw [summable_prod_of_nonneg]
        · refine ⟨fun x ↦ ih.1.mul_left (f 0 x), ?_⟩
          simp_rw [tsum_mul_left]
          exact (hfs 0).mul_right _
        · intro p
          exact mul_nonneg (hf0 0 p.1) (Finset.prod_nonneg fun i _ ↦ hf0 i.succ (p.2 i))
      have hsum : Summable (fun k : Fin (n + 1) → ℕ ↦ ∏ i, f i (k i)) := by
        rw [← e.summable_iff]
        simpa only [Function.comp_def, he_eq] using hprod_sum
      refine ⟨hsum, ?_⟩
      rw [← e.tsum_eq]
      simp_rw [he_eq]
      rw [hprod_sum.tsum_prod]
      simp_rw [tsum_mul_left]
      rw [tsum_mul_right, ih.2, Fin.prod_univ_succ]

/-- Product of summable nonnegative functions over `ℕ` indexed by any finite type `ι` is summable
over `ι → ℕ` with `tsum` equal to the product of the individual `tsum`s. -/
private theorem summable_and_tsum_prod_pi {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ}
    (hf0 : ∀ i k, 0 ≤ f i k) (hfs : ∀ i, Summable (f i)) :
    Summable (fun k : ι → ℕ ↦ ∏ i, f i (k i)) ∧
      ∑' k : ι → ℕ, ∏ i, f i (k i) = ∏ i, ∑' m, f i m := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin := summable_and_tsum_prod_fin (Fintype.card ι)
    (f := fun i ↦ f (σ i)) (fun i k ↦ hf0 (σ i) k) (fun i ↦ hfs (σ i))
  let e : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) σ
  have he_eq : ∀ k : Fin (Fintype.card ι) → ℕ,
      (∏ i : ι, f i (e k i)) = ∏ j : Fin (Fintype.card ι), f (σ j) (k j) := by
    intro k
    refine Fintype.prod_equiv σ.symm _ _ (fun i ↦ ?_)
    have h1 : e k i = k (σ.symm i) := by
      simp [e, Equiv.piCongrLeft']
    rw [h1, σ.apply_symm_apply]
  have hsum : Summable (fun k : ι → ℕ ↦ ∏ i, f i (k i)) := by
    rw [← e.summable_iff]
    simpa only [Function.comp_def, he_eq] using hfin.1
  refine ⟨hsum, ?_⟩
  rw [← e.tsum_eq]
  simp_rw [he_eq]
  rw [hfin.2]
  exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)

/-- For `0 ≤ r < 1` and `d : ℕ`, the weighted series `k ↦ (∑ i, (k i : ℝ)) ^ d * ∏ i, r ^ (k i)`
is summable over `ι → ℕ` for any nonempty finite type `ι`. -/
private theorem summable_sum_pow_mul_prod_geom {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable (fun k : ι → ℕ ↦ (∑ i, (k i : ℝ)) ^ d * ∏ i, r ^ (k i)) := by
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hpow_geom : Summable (fun n : ℕ ↦ (n : ℝ) ^ d * r ^ n) := by
    have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    exact summable_pow_mul_geometric_of_norm_lt_one d hnorm
  have hterm : ∀ i₀ : ι,
      Summable (fun k : ι → ℕ ↦ ((k i₀ : ℝ) ^ d) * ∏ i, r ^ (k i)) := by
    intro i₀
    let f : ι → ℕ → ℝ := fun i n ↦ if i = i₀ then (n : ℝ) ^ d * r ^ n else r ^ n
    have hf0 : ∀ i n, 0 ≤ f i n := by
      intro i n
      dsimp [f]
      split_ifs <;> positivity
    have hfs : ∀ i, Summable (f i) := by
      intro i
      dsimp [f]
      split_ifs
      · exact hpow_geom
      · exact hgeom
    have hprod := (summable_and_tsum_prod_pi hf0 hfs).1
    refine hprod.congr fun k ↦ ?_
    have hsplit : ∏ i : ι, f i (k i) =
        f i₀ (k i₀) * ∏ i ∈ Finset.univ.erase i₀, f i (k i) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ f i (k i)) (Finset.mem_univ i₀)).symm
    have hsplit2 : ∏ i : ι, r ^ (k i) =
        r ^ (k i₀) * ∏ i ∈ Finset.univ.erase i₀, r ^ (k i) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ r ^ (k i)) (Finset.mem_univ i₀)).symm
    have herase : ∏ i ∈ Finset.univ.erase i₀, f i (k i) =
        ∏ i ∈ Finset.univ.erase i₀, r ^ (k i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [f, Finset.ne_of_mem_erase hi]
    rw [hsplit, herase, hsplit2]
    simp [f, mul_assoc]
  have hdom : Summable (fun k : ι → ℕ ↦
      (Fintype.card ι : ℝ) ^ d * ∑ i₀ : ι, ((k i₀ : ℝ) ^ d * ∏ i, r ^ (k i))) :=
    (summable_sum fun i₀ _ ↦ hterm i₀).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hdom
  rw [← Finset.sum_mul]
  calc (∑ i, (k i : ℝ)) ^ d * ∏ i, r ^ (k i)
      ≤ ((Fintype.card ι : ℝ) ^ d * ∑ i₀ : ι, (k i₀ : ℝ) ^ d) * ∏ i, r ^ (k i) :=
        mul_le_mul_of_nonneg_right
          (sum_pow_le_card_pow_mul_sum_pow (fun i ↦ Nat.cast_nonneg (k i)) d)
          (Finset.prod_nonneg fun i _ ↦ pow_nonneg hr0 _)
    _ = (Fintype.card ι : ℝ) ^ d * ((∑ i₀ : ι, (k i₀ : ℝ) ^ d) * ∏ i, r ^ (k i)) :=
        mul_assoc _ _ _

/-- Every real number is bounded above by `2 ^ k` for some `k : ℕ`. -/
private theorem exists_le_two_pow (x : ℝ) : ∃ k : ℕ, x ≤ (2 : ℝ) ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ⟨n, hn.le.trans ?_⟩
  have hnat : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
  exact_mod_cast hnat

/-- The dyadic shell index of a real number `x`: the least `k : ℕ` with `x ≤ 2 ^ k`. -/
private def dyadicShell (x : ℝ) : ℕ :=
  Nat.find (exists_le_two_pow x)

private theorem le_two_pow_dyadicShell (x : ℝ) : x ≤ (2 : ℝ) ^ dyadicShell x :=
  Nat.find_spec (exists_le_two_pow x)

private theorem inv_one_add_pow_le_dyadic (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (1 + x) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ (-(m : ℤ))) ^ dyadicShell x := by
  set k := dyadicShell x with hk_def
  cases hk : k with
  | zero =>
    have h1 : (1 : ℝ) ≤ 1 + x := by linarith
    have hle : (1 + x) ^ (-(m : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    simpa [pow_zero, mul_one] using hle.trans h2
  | succ n =>
    have hlt : (2 : ℝ) ^ n < x := by
      have hn_lt : n < Nat.find (exists_le_two_pow x) := by
        rw [← dyadicShell, ← hk_def, hk]
        exact Nat.lt_succ_self n
      exact not_le.mp (Nat.find_min (exists_le_two_pow x) hn_lt)
    have h1 : (2 : ℝ) ^ n ≤ 1 + x := by linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle : (1 + x) ^ (-(m : ℤ)) ≤ ((2 : ℝ) ^ n) ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hpow_pos m) (pow_le_pow_left₀ hpow_pos.le h1 m)
    have hrhs : ((2 : ℝ) ^ n) ^ (-(m : ℤ)) =
        (2 : ℝ) ^ m * ((2 : ℝ) ^ (-(m : ℤ))) ^ (n + 1) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, ← pow_mul, ← pow_mul]
      have hne : (2 : ℝ) ^ (m * (n + 1)) ≠ 0 := by positivity
      field_simp [hne]
      rw [← pow_add]
      congr 1
      ring
    rwa [hrhs] at hle

/-- Dyadic shell summation theorem for rapidly decaying archimedean weights over `S`-units:
for every `m ≥ 1`, there exist constants `C₁, C₂ > 0`, depending only on `K`, `S`, and `m`, such
that for all positive archimedean weights `a : InfinitePlace K → ℝ` and positive finite bounds
`B_fin : S → ℝ`, the weighted sum over `S`-units with `|ξ|_v ≤ B_fin v` for all `v ∈ S` is
summable and bounded by
`C₁ * (max 0 (Real.log P₀)) ^ (Fintype.card (InfinitePlace K) + #S - 1) + C₂`,
where `P₀ = (∏ w, (a w) ^ (-(w.mult : ℤ))) * (∏ v : S, B_fin v)`. -/
theorem exists_summable_and_tsum_sUnit_decay_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (a : InfinitePlace K → ℝ) (B_fin : S → ℝ),
        (∀ w, 0 < a w) → (∀ v, 0 < B_fin v) →
        let P₀ := (∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) * (∏ v : S, B_fin v)
        let F : (S : Set (HeightOneSpectrum (𝓞 K))).unit K → ℝ :=
          fun ξ ↦ if (∀ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K) ≤ B_fin v) then
            ∏ w : InfinitePlace K, (1 + a w * w ((ξ : Kˣ) : K)) ^ (-(m : ℤ)) else 0
        Summable F ∧
          ∑' ξ, F ξ ≤
            C₁ * (max 0 (Real.log P₀)) ^ (Fintype.card (InfinitePlace K) + #S - 1) + C₂ := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hbox⟩ := exists_ncard_sUnitBox_le K S
  let d : ℕ := NumberField.Units.rank K + #S
  have hd : d = Fintype.card (InfinitePlace K) + #S - 1 := sUnitRank_eq K S
  let r : ℝ := (2 : ℝ) ^ (-(m : ℤ))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [zpow_neg, zpow_natCast]
    have h2m : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ one_lt_two (by omega)
    exact inv_lt_one_of_one_lt₀ h2m
  let M_inf : ℝ := (2 : ℝ) ^ (m * Fintype.card (InfinitePlace K))
  have hM_inf_pos : 0 < M_inf := by positivity
  let S₀ : ℝ := ∑' k : InfinitePlace K → ℕ, ∏ w : InfinitePlace K, r ^ (k w)
  let S_d : ℝ := ∑' k : InfinitePlace K → ℕ,
    (∑ w : InfinitePlace K, (k w : ℝ)) ^ d * ∏ w : InfinitePlace K, r ^ (k w)
  have hsum_geom : Summable (fun k : InfinitePlace K → ℕ ↦ ∏ w : InfinitePlace K, r ^ (k w)) :=
    (summable_and_tsum_prod_pi (fun _ _ ↦ pow_nonneg hr0 _)
      (fun _ ↦ summable_geometric_of_lt_one hr0 hr1)).1
  have hsum_pow : Summable (fun k : InfinitePlace K → ℕ ↦
      (∑ w : InfinitePlace K, (k w : ℝ)) ^ d * ∏ w : InfinitePlace K, r ^ (k w)) :=
    summable_sum_pow_mul_prod_geom hr0 hr1 d
  have hS₀_pos : 0 < S₀ := by
    have h0 : (0 : ℝ) < ∏ w : InfinitePlace K, r ^ ((0 : InfinitePlace K → ℕ) w) := by simp
    exact h0.trans_le (hsum_geom.le_tsum (0 : InfinitePlace K → ℕ) fun k _ ↦ by positivity)
  have hS_d_nonneg : 0 ≤ S_d :=
    tsum_nonneg fun k ↦ by positivity
  let L₀ : ℝ := 2 * Real.log 2
  have hL₀_nonneg : 0 ≤ L₀ := by positivity
  let C₁ : ℝ := M_inf * A₁ * 2 ^ d * S₀
  let C₂ : ℝ := M_inf * (A₁ * 2 ^ d * L₀ ^ d * S_d + A₂ * S₀)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by
    have h1 : 0 ≤ A₁ * 2 ^ d * L₀ ^ d * S_d := by positivity
    have h2 : 0 < A₂ * S₀ := mul_pos hA₂ hS₀_pos
    exact mul_pos hM_inf_pos (by linarith)
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun a B_fin ha hB_fin ↦ ?_⟩
  intro P₀ F
  have hF_nonneg : ∀ ξ, 0 ≤ F ξ := by
    intro ξ
    dsimp only [F]
    split_ifs
    · refine Finset.prod_nonneg fun w _ ↦ ?_
      have hbase : 0 ≤ 1 + a w * w ((ξ : Kˣ) : K) :=
        add_nonneg zero_le_one (mul_nonneg (ha w).le (w.1.nonneg _))
      exact zpow_nonneg hbase _
    · exact le_rfl
  let shellOf : (S : Set (HeightOneSpectrum (𝓞 K))).unit K → InfinitePlace K → ℕ :=
    fun ξ w ↦ dyadicShell (a w * w ((ξ : Kˣ) : K))
  let B_inf_k : (InfinitePlace K → ℕ) → InfinitePlace K → ℝ :=
    fun k w ↦ ((2 : ℝ) ^ (k w) / a w) ^ w.mult
  have hB_inf_k_pos : ∀ k w, 0 < B_inf_k k w := fun k w ↦ pow_pos (div_pos (by positivity) (ha w)) _
  let shellTerm : (InfinitePlace K → ℕ) → ℝ := fun k ↦
    M_inf * (A₁ * 2 ^ d * (max 0 (Real.log P₀)) ^ d * (∏ w, r ^ (k w)) +
      A₁ * 2 ^ d * L₀ ^ d * ((∑ w : InfinitePlace K, (k w : ℝ)) ^ d * ∏ w, r ^ (k w)) +
      A₂ * (∏ w, r ^ (k w)))
  have h1_sum : Summable (fun k : InfinitePlace K → ℕ ↦
      A₁ * 2 ^ d * (max 0 (Real.log P₀)) ^ d * ∏ w, r ^ (k w)) :=
    hsum_geom.mul_left _
  have h2_sum : Summable (fun k : InfinitePlace K → ℕ ↦
      A₁ * 2 ^ d * L₀ ^ d *
        ((∑ w : InfinitePlace K, (k w : ℝ)) ^ d * ∏ w, r ^ (k w))) :=
    hsum_pow.mul_left _
  have h3_sum : Summable (fun k : InfinitePlace K → ℕ ↦ A₂ * ∏ w, r ^ (k w)) :=
    hsum_geom.mul_left _
  have hshell_summable : Summable shellTerm :=
    ((h1_sum.add h2_sum).add h3_sum).mul_left M_inf
  have hshell_tsum : ∑' k, shellTerm k =
      C₁ * (max 0 (Real.log P₀)) ^ d + C₂ := by
    dsimp only [shellTerm]
    rw [tsum_mul_left, (h1_sum.add h2_sum).tsum_add h3_sum, h1_sum.tsum_add h2_sum,
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    simp only [S₀, S_d, C₁, C₂]
    ring
  have hshell_nonneg : ∀ k, 0 ≤ shellTerm k := by
    intro k
    dsimp only [shellTerm]
    have h1 : 0 ≤ A₁ * 2 ^ d * (max 0 (Real.log P₀)) ^ d * ∏ w, r ^ (k w) := by positivity
    have h2 : 0 ≤ A₁ * 2 ^ d * L₀ ^ d *
        ((∑ w : InfinitePlace K, (k w : ℝ)) ^ d * ∏ w, r ^ (k w)) := by positivity
    have h3 : 0 ≤ A₂ * ∏ w, r ^ (k w) := by positivity
    exact mul_nonneg hM_inf_pos.le (by linarith)
  have hfin_bound : ∀ u : Finset ((S : Set (HeightOneSpectrum (𝓞 K))).unit K),
      ∑ ξ ∈ u, F ξ ≤ C₁ * (max 0 (Real.log P₀)) ^ d + C₂ := by
    intro u
    rw [← hshell_tsum]
    have hdecomp :
        ∑ ξ ∈ u, F ξ = ∑ k ∈ u.image shellOf, ∑ ξ ∈ u with shellOf ξ = k, F ξ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := shellOf)
        (fun ξ hξ ↦ Finset.mem_image_of_mem shellOf hξ)]
    rw [hdecomp]
    have hfiber_le : ∀ k : InfinitePlace K → ℕ,
        ∑ ξ ∈ u with shellOf ξ = k, F ξ ≤ shellTerm k := by
      intro k
      let U_k : Finset ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
        (u.filter fun ξ ↦ shellOf ξ = k).filter
          (fun ξ ↦ ∀ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K) ≤ B_fin v)
      have hsum_eq : ∑ ξ ∈ u with shellOf ξ = k, F ξ =
          ∑ ξ ∈ U_k, ∏ w : InfinitePlace K, (1 + a w * w ((ξ : Kˣ) : K)) ^ (-(m : ℤ)) := by
        dsimp only [U_k, F]
        exact (Finset.sum_filter _ _).symm
      rw [hsum_eq]
      have hterm_le : ∀ ξ ∈ U_k,
          ∏ w : InfinitePlace K, (1 + a w * w ((ξ : Kˣ) : K)) ^ (-(m : ℤ)) ≤
            M_inf * ∏ w : InfinitePlace K, r ^ (k w) := by
        intro ξ hξ
        have hk_eq : shellOf ξ = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hξ).1).2
        calc ∏ w : InfinitePlace K, (1 + a w * w ((ξ : Kˣ) : K)) ^ (-(m : ℤ))
            ≤ ∏ w : InfinitePlace K, ((2 : ℝ) ^ m * r ^ (k w)) := by
              refine Finset.prod_le_prod₀ (fun w _ ↦ ?_) fun w _ ↦ ?_
              · exact zpow_nonneg
                  (add_nonneg zero_le_one (mul_nonneg (ha w).le (w.1.nonneg _))) _
              · have hkw : dyadicShell (a w * w ((ξ : Kˣ) : K)) = k w := congrFun hk_eq w
                rw [← hkw]
                exact inv_one_add_pow_le_dyadic _
                  (mul_nonneg (ha w).le (w.1.nonneg _)) m
          _ = (∏ _w : InfinitePlace K, (2 : ℝ) ^ m) * ∏ w : InfinitePlace K, r ^ (k w) :=
              Finset.prod_mul_distrib
          _ = M_inf * ∏ w : InfinitePlace K, r ^ (k w) := by
              simp [M_inf, ← pow_mul]
      have hUk_sub : (U_k : Set ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) ⊆
          sUnitBox K S (B_inf_k k) B_fin := by
        intro ξ hξ
        have hξ' := Finset.mem_filter.mp hξ
        have hk_eq : shellOf ξ = k := (Finset.mem_filter.mp hξ'.1).2
        refine ⟨fun w ↦ ?_, hξ'.2⟩
        have hle : a w * w ((ξ : Kˣ) : K) ≤ (2 : ℝ) ^ (k w) := by
          have hkw : dyadicShell (a w * w ((ξ : Kˣ) : K)) = k w := congrFun hk_eq w
          rw [← hkw]
          exact le_two_pow_dyadicShell _
        have hdiv : w ((ξ : Kˣ) : K) ≤ (2 : ℝ) ^ (k w) / a w := by
          rw [le_div_iff₀ (ha w), mul_comm]
          exact hle
        exact pow_le_pow_left₀ (w.1.nonneg _) hdiv w.mult
      have hbox_k := hbox (B_inf_k k) B_fin (hB_inf_k_pos k) hB_fin
      have hcard_Uk : (U_k.card : ℝ) ≤ ((sUnitBox K S (B_inf_k k) B_fin).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset U_k]
        exact Nat.cast_le.mpr (Set.ncard_le_ncard hUk_sub hbox_k.1)
      have hPk_eq :
          (∏ w : InfinitePlace K, B_inf_k k w) * (∏ v : S, B_fin v) =
            P₀ * ∏ w : InfinitePlace K, ((2 : ℝ) ^ (k w)) ^ w.mult := by
        have hprod_split : ∏ w : InfinitePlace K, B_inf_k k w =
            (∏ w : InfinitePlace K, ((2 : ℝ) ^ (k w)) ^ w.mult) *
              (∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          dsimp [B_inf_k]
          rw [div_eq_mul_inv, mul_pow, inv_pow, zpow_neg, zpow_natCast]
        rw [hprod_split]
        dsimp only [P₀]
        ring
      have hlog_Pk :
          Real.log ((∏ w : InfinitePlace K, B_inf_k k w) * (∏ v : S, B_fin v)) =
            Real.log P₀ + (∑ w : InfinitePlace K, (w.mult : ℝ) * (k w : ℝ)) * Real.log 2 := by
        have hP₀_pos : 0 < P₀ :=
          mul_pos (Finset.prod_pos fun w _ ↦ zpow_pos (ha w) _)
            (Finset.prod_pos fun v _ ↦ hB_fin v)
        have h2_pos : 0 < ∏ w : InfinitePlace K, ((2 : ℝ) ^ (k w)) ^ w.mult :=
          Finset.prod_pos fun w _ ↦ by positivity
        rw [hPk_eq, Real.log_mul hP₀_pos.ne' h2_pos.ne',
          Real.log_prod (fun w _ ↦ by positivity)]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Real.log_pow, Real.log_pow]
        ring
      have hmult_le : ∀ w : InfinitePlace K, (w.mult : ℝ) ≤ 2 := by
        intro w
        dsimp [InfinitePlace.mult]
        split_ifs <;> norm_num
      have hsum_mult_le :
          (∑ w : InfinitePlace K, (w.mult : ℝ) * (k w : ℝ)) * Real.log 2 ≤
            L₀ * ∑ w : InfinitePlace K, (k w : ℝ) := by
        have hsum_le : ∑ w : InfinitePlace K, (w.mult : ℝ) * (k w : ℝ) ≤
            ∑ w : InfinitePlace K, (2 : ℝ) * (k w : ℝ) :=
          Finset.sum_le_sum fun w _ ↦
            mul_le_mul_of_nonneg_right (hmult_le w) (Nat.cast_nonneg _)
        rw [← Finset.mul_sum] at hsum_le
        dsimp only [L₀]
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      have hmax_le :
          max 0 (Real.log ((∏ w : InfinitePlace K, B_inf_k k w) * (∏ v : S, B_fin v))) ≤
            max 0 (Real.log P₀) + L₀ * ∑ w : InfinitePlace K, (k w : ℝ) := by
        rw [hlog_Pk]
        have h1 : 0 ≤ max 0 (Real.log P₀) := le_max_left _ _
        have h2 : Real.log P₀ ≤ max 0 (Real.log P₀) := le_max_right _ _
        have h3 : 0 ≤ L₀ * ∑ w : InfinitePlace K, (k w : ℝ) := by positivity
        exact max_le (by linarith) (by linarith)
      have hpow_le :
          (max 0 (Real.log ((∏ w : InfinitePlace K, B_inf_k k w) * (∏ v : S, B_fin v)))) ^ d ≤
            2 ^ d * ((max 0 (Real.log P₀)) ^ d +
              L₀ ^ d * (∑ w : InfinitePlace K, (k w : ℝ)) ^ d) := by
        calc (max 0 (Real.log ((∏ w : InfinitePlace K, B_inf_k k w) *
                (∏ v : S, B_fin v)))) ^ d
            ≤ (max 0 (Real.log P₀) + L₀ * ∑ w : InfinitePlace K, (k w : ℝ)) ^ d :=
              pow_le_pow_left₀ (le_max_left _ _) hmax_le d
          _ ≤ 2 ^ d * ((max 0 (Real.log P₀)) ^ d +
                (L₀ * ∑ w : InfinitePlace K, (k w : ℝ)) ^ d) :=
              add_pow_le_two_pow_mul_add (le_max_left _ _) (by positivity) d
          _ = 2 ^ d * ((max 0 (Real.log P₀)) ^ d +
                L₀ ^ d * (∑ w : InfinitePlace K, (k w : ℝ)) ^ d) := by
              rw [mul_pow]
      have hcard_bound :
          (U_k.card : ℝ) ≤
            A₁ * 2 ^ d * (max 0 (Real.log P₀)) ^ d +
              A₁ * 2 ^ d * L₀ ^ d * (∑ w : InfinitePlace K, (k w : ℝ)) ^ d + A₂ := by
        have h1 : (U_k.card : ℝ) ≤
            A₁ * (max 0 (Real.log ((∏ w : InfinitePlace K, B_inf_k k w) *
              (∏ v : S, B_fin v)))) ^ d + A₂ :=
          hcard_Uk.trans hbox_k.2
        have h2 : A₁ * (max 0 (Real.log ((∏ w : InfinitePlace K, B_inf_k k w) *
              (∏ v : S, B_fin v)))) ^ d ≤
            A₁ * (2 ^ d * ((max 0 (Real.log P₀)) ^ d +
              L₀ ^ d * (∑ w : InfinitePlace K, (k w : ℝ)) ^ d)) :=
          mul_le_mul_of_nonneg_left hpow_le hA₁.le
        linarith
      calc ∑ ξ ∈ U_k, ∏ w : InfinitePlace K, (1 + a w * w ((ξ : Kˣ) : K)) ^ (-(m : ℤ))
          ≤ ∑ _ξ ∈ U_k, (M_inf * ∏ w : InfinitePlace K, r ^ (k w)) :=
            Finset.sum_le_sum hterm_le
        _ = (U_k.card : ℝ) * (M_inf * ∏ w : InfinitePlace K, r ^ (k w)) := by simp
        _ ≤ (A₁ * 2 ^ d * (max 0 (Real.log P₀)) ^ d +
              A₁ * 2 ^ d * L₀ ^ d * (∑ w : InfinitePlace K, (k w : ℝ)) ^ d + A₂) *
            (M_inf * ∏ w : InfinitePlace K, r ^ (k w)) :=
            mul_le_mul_of_nonneg_right hcard_bound (by positivity)
        _ = shellTerm k := by
            dsimp only [shellTerm]
            ring
    calc ∑ k ∈ u.image shellOf, ∑ ξ ∈ u with shellOf ξ = k, F ξ
        ≤ ∑ k ∈ u.image shellOf, shellTerm k := Finset.sum_le_sum fun k _ ↦ hfiber_le k
      _ ≤ ∑' k, shellTerm k := hshell_summable.sum_le_tsum _ fun k _ ↦ hshell_nonneg k
  rw [← hd]
  exact ⟨summable_of_sum_le hF_nonneg hfin_bound,
    Real.tsum_le_of_sum_le hF_nonneg hfin_bound⟩

/-- Scaled specialization of `exists_summable_and_tsum_sUnit_decay_le` for archimedean weights
`a w = t ^ (1 / [K : ℚ]) * c w` with `0 < t < 1`, `c w ≥ c₀ > 0`, and `B_fin v ≤ M₀`. -/
theorem exists_summable_and_tsum_sUnit_decay_scaled_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {m : ℕ} (hm : 1 ≤ m)
    {c₀ M₀ : ℝ} (hc₀ : 0 < c₀) (hM₀ : 0 < M₀) :
    ∃ C₁' C₂' : ℝ, 0 < C₁' ∧ 0 < C₂' ∧
      ∀ (t : ℝ) (c : InfinitePlace K → ℝ) (B_fin : S → ℝ),
        0 < t → t < 1 → (∀ w, c₀ ≤ c w) → (∀ v, 0 < B_fin v ∧ B_fin v ≤ M₀) →
        let a : InfinitePlace K → ℝ := fun w ↦ t ^ ((1 : ℝ) / Module.finrank ℚ K) * c w
        let F : (S : Set (HeightOneSpectrum (𝓞 K))).unit K → ℝ :=
          fun ξ ↦ if (∀ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K) ≤ B_fin v) then
            ∏ w : InfinitePlace K, (1 + a w * w ((ξ : Kˣ) : K)) ^ (-(m : ℤ)) else 0
        Summable F ∧
          ∑' ξ, F ξ ≤
            C₁' * |Real.log t| ^ (Fintype.card (InfinitePlace K) + #S - 1) + C₂' := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hmain⟩ := exists_summable_and_tsum_sUnit_decay_le K S hm
  let d : ℕ := Fintype.card (InfinitePlace K) + #S - 1
  let A : ℝ := c₀ ^ (-(Module.finrank ℚ K : ℤ)) * M₀ ^ #S
  have hA_pos : 0 < A := by positivity
  let L_A : ℝ := max 0 (Real.log A)
  have hLA_nonneg : 0 ≤ L_A := le_max_left _ _
  let C₁' : ℝ := C₁ * 2 ^ d
  let C₂' : ℝ := C₁ * 2 ^ d * L_A ^ d + C₂
  refine ⟨C₁', C₂', by positivity, by positivity,
    fun t c B_fin ht0 ht1 hc hB_fin ↦ ?_⟩
  intro a F
  have hdeg_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have ha_pos : ∀ w, 0 < a w := fun w ↦
    mul_pos (Real.rpow_pos_of_pos ht0 _) (hc₀.trans_le (hc w))
  obtain ⟨hsum, htsum⟩ := hmain a B_fin ha_pos (fun v ↦ (hB_fin v).1)
  refine ⟨hsum, htsum.trans ?_⟩
  have hprod_t :
      ∏ w : InfinitePlace K, (t ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ (-(w.mult : ℤ)) = t⁻¹ := by
    have h1 : ∀ w : InfinitePlace K,
        (t ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ (-(w.mult : ℤ)) =
          t ^ (-(w.mult : ℝ) / Module.finrank ℚ K) := by
      intro w
      rw [← Real.rpow_intCast, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
    simp_rw [h1]
    rw [← Real.rpow_sum_of_pos ht0]
    have hsum_exp : ∑ w : InfinitePlace K, -(w.mult : ℝ) / Module.finrank ℚ K = -1 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Nat.cast_sum, sum_mult_eq]
      exact neg_div_self hdeg_pos.ne'
    rw [hsum_exp, Real.rpow_neg_one]
  have hprod_c :
      ∏ w : InfinitePlace K, (c w) ^ (-(w.mult : ℤ)) ≤ c₀ ^ (-(Module.finrank ℚ K : ℤ)) := by
    have hle : ∏ w : InfinitePlace K, (c w) ^ (-(w.mult : ℤ)) ≤
        ∏ w : InfinitePlace K, c₀ ^ (-(w.mult : ℤ)) := by
      refine Finset.prod_le_prod₀ (fun w _ ↦ zpow_nonneg (hc₀.trans_le (hc w)).le _) fun w _ ↦ ?_
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hc₀ _) (pow_le_pow_left₀ hc₀.le (hc w) _)
    refine hle.trans_eq ?_
    have h1 : ∀ w : InfinitePlace K, c₀ ^ (-(w.mult : ℤ)) = (c₀⁻¹) ^ w.mult := by
      intro w
      rw [zpow_neg, zpow_natCast, inv_pow]
    simp_rw [h1]
    rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hprod_fin : ∏ v : S, B_fin v ≤ M₀ ^ #S := by
    calc ∏ v : S, B_fin v ≤ ∏ _v : S, M₀ :=
          Finset.prod_le_prod₀ (fun v _ ↦ (hB_fin v).1.le) (fun v _ ↦ (hB_fin v).2)
      _ = M₀ ^ #S := by simp
  have hprod_fin_nonneg : 0 ≤ ∏ v : S, B_fin v :=
    Finset.prod_nonneg fun v _ ↦ (hB_fin v).1.le
  have hP₀_le :
      (∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) * (∏ v : S, B_fin v) ≤ A / t := by
    have hsplit : ∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ)) =
        t⁻¹ * ∏ w : InfinitePlace K, (c w) ^ (-(w.mult : ℤ)) := by
      have : ∀ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ)) =
          (t ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ (-(w.mult : ℤ)) *
            (c w) ^ (-(w.mult : ℤ)) := fun w ↦ mul_zpow _ _ _
      simp_rw [this]
      rw [Finset.prod_mul_distrib, hprod_t]
    rw [hsplit]
    have h1 : t⁻¹ * (∏ w : InfinitePlace K, (c w) ^ (-(w.mult : ℤ))) * (∏ v : S, B_fin v) ≤
        t⁻¹ * (c₀ ^ (-(Module.finrank ℚ K : ℤ))) * M₀ ^ #S := by
      gcongr
    have h2 : t⁻¹ * c₀ ^ (-(Module.finrank ℚ K : ℤ)) * M₀ ^ #S = A / t := by
      dsimp only [A]
      rw [div_eq_mul_inv]
      ring
    linarith
  have hP₀_pos :
      0 < (∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) * (∏ v : S, B_fin v) :=
    mul_pos (Finset.prod_pos fun w _ ↦ zpow_pos (ha_pos w) _)
      (Finset.prod_pos fun v _ ↦ (hB_fin v).1)
  have hlog_le :
      max 0 (Real.log ((∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) *
        (∏ v : S, B_fin v))) ≤ L_A + |Real.log t| := by
    have hlog_neg : Real.log t < 0 := Real.log_neg ht0 ht1
    have habs : |Real.log t| = -Real.log t := abs_of_neg hlog_neg
    have h1 : Real.log ((∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) *
        (∏ v : S, B_fin v)) ≤ Real.log (A / t) :=
      Real.log_le_log hP₀_pos hP₀_le
    rw [Real.log_div hA_pos.ne' ht0.ne'] at h1
    have h2 : Real.log A ≤ L_A := le_max_right _ _
    exact max_le (by linarith [abs_nonneg (Real.log t)]) (by linarith)
  have hpow :
      (max 0 (Real.log ((∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) *
        (∏ v : S, B_fin v)))) ^ d ≤
      2 ^ d * (L_A ^ d + |Real.log t| ^ d) :=
    (pow_le_pow_left₀ (le_max_left _ _) hlog_le d).trans
      (add_pow_le_two_pow_mul_add hLA_nonneg (abs_nonneg _) d)
  have hfinal :
      C₁ * (max 0 (Real.log ((∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) *
        (∏ v : S, B_fin v)))) ^ d + C₂ ≤
      C₁' * |Real.log t| ^ d + C₂' := by
    have h1 : C₁ * (max 0 (Real.log ((∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) *
        (∏ v : S, B_fin v)))) ^ d ≤
        C₁ * (2 ^ d * (L_A ^ d + |Real.log t| ^ d)) :=
      mul_le_mul_of_nonneg_left hpow hC₁.le
    dsimp only [C₁', C₂']
    linarith
  exact hfinal

/-! ### Section 5: Concrete non-vacuity check on `ℚ` with `S = ∅` -/

/-- For `K = ℚ` and `S = ∅` with archimedean bound `1`, the `S`-unit box consists precisely of
`{±1}` and therefore has cardinality `2`. -/
theorem ncard_sUnitBox_rat_empty :
    (sUnitBox ℚ ∅ (fun _ ↦ 1) (fun v ↦ (Finset.notMem_empty v.1 v.2).elim)).ncard = 2 := by
  let S₀ : Set (HeightOneSpectrum (𝓞 ℚ)) := (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
  let u₁ : S₀.unit ℚ := 1
  let u₂ : S₀.unit ℚ :=
    ⟨Units.mk0 (-1 : ℚ) (by norm_num), by
      intro v _
      rw [Units.val_mk0, Valuation.map_neg, map_one]⟩
  have hne : u₁ ≠ u₂ := by
    intro h
    have hv : ((u₁ : ℚˣ) : ℚ) = ((u₂ : ℚˣ) : ℚ) :=
      congrArg (fun x : S₀.unit ℚ ↦ ((x : ℚˣ) : ℚ)) h
    norm_num [u₁, u₂] at hv
  have heq : sUnitBox ℚ ∅ (fun _ ↦ 1) (fun v ↦ (Finset.notMem_empty v.1 v.2).elim) =
      {u₁, u₂} := by
    ext ξ
    simp only [mem_sUnitBox_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _⟩
      have hprod := prod_infinite_mul_prod_finite_eq_one (K := ℚ) ∅ ξ
      rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one] at hprod
      have hmult : Rat.infinitePlace.mult = 1 := by
        simp [InfinitePlace.mult, Rat.isReal_infinitePlace]
      rw [hmult, pow_one, Rat.infinitePlace_apply] at hprod
      have habs : |((ξ : ℚˣ) : ℚ)| = 1 := by
        exact_mod_cast hprod
      rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp habs with hpos | hneg
      · left
        exact Subtype.ext (Units.ext hpos)
      · right
        exact Subtype.ext (Units.ext hneg)
    · rintro (rfl | rfl)
      · refine ⟨fun w ↦ ?_, fun v ↦ (Finset.notMem_empty v.1 v.2).elim⟩
        rw [Subsingleton.elim w Rat.infinitePlace]
        simp [u₁]
      · refine ⟨fun w ↦ ?_, fun v ↦ (Finset.notMem_empty v.1 v.2).elim⟩
        rw [Subsingleton.elim w Rat.infinitePlace]
        simp [u₂, Rat.infinitePlace_apply]
  rw [heq, Set.ncard_pair hne]

end

end NumberField.AdelicTheta
