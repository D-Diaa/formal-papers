module

public import PaperLib.RingTheory.CyclicCohomology.HochschildHomology
public import Mathlib.Algebra.Exact
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Connes' Periodicity Operator and SBI Long Exact Sequence in Cyclic Homology

For an associative unital `R`-algebra `A` over a commutative `ℚ`-algebra `R`, this module builds
Connes' chain-level and homological periodicity operator `S_n : HC_{n+2}(A) →ₗ[R] HC_n(A)` and
proves exactness of Connes' SBI long exact sequence
`⋯ → HH_{n+2}(A) -I→ HC_{n+2}(A) -S→ HC_n(A) -B→ HH_{n+1}(A) -I→ HC_{n+1}(A) → ⋯`.

The chain-level periodicity operator `rawConnesChainPeriodicity` is `b'_n ∘ H̃_{n+1} ∘ b_{n+1}`,
where `H̃_m = ∑_{j=0}^m ∑_{k=0}^{j-1} t_m^k` is the denominator-free cyclic row homotopy from
`PaperLib.RingTheory.CyclicCohomology.HochschildHomology`. Rescaling by `((n + 1)(n + 2))⁻¹`
yields `scaledConnesChainPeriodicity`, which descends via `LinearMap.quotKerEquivOfSurjective` and
`cyclicHomology.desc` to `cyclicHomology.periodicity R A n : HC_{n+2}(A) →ₗ[R] HC_n(A)`.

A concrete witness on `ℚ` evaluates `S_0` on the fundamental cyclic `2`-cycle `[1 ⊗ 1 ⊗ 1]` and
shows `S_0 ≠ 0`.

## Main declarations

* `TauCeti.mem_cyclicRelSubmodule_iff_cyclicChainNorm_eq_zero`: over a `ℚ`-algebra,
  `im(1 - t_n) = ker(N_n)`.
* `TauCeti.cyclicHomology.exact_connesB_toCyclic`,
  `TauCeti.cyclicHomology.functionExact_connesB_toCyclic`: exactness `im(B_n) = ker(I_{n+1})`.
* `TauCeti.rawConnesChainPeriodicity`, `TauCeti.scaledConnesChainPeriodicity`,
  `TauCeti.scaledConnesChainPeriodicity_mem_cyclicCycles`: chain-level periodicity operators
  `C_{n+2}(A) →ₗ[R] C_n(A)` and cycle preservation.
* `TauCeti.cyclicHomology.periodicity`, `TauCeti.cyclicHomology.periodicity_mk`,
  `TauCeti.cyclicHomology.periodicity_mk_of_eq_one_sub`: Connes' homological periodicity operator
  `S_n : HC_{n+2}(A) →ₗ[R] HC_n(A)`, cycle evaluation, and zigzag characterization.
* `TauCeti.cyclicHomology.periodicity_comp_toCyclic`,
  `TauCeti.cyclicHomology.connesB_comp_periodicity`: complex compositions `S_n ∘ I_{n+2} = 0` and
  `B_n ∘ S_n = 0`.
* `TauCeti.cyclicHomology.exact_toCyclic_periodicity`,
  `TauCeti.cyclicHomology.functionExact_toCyclic_periodicity`: exactness `im(I_{n+2}) = ker(S_n)`.
* `TauCeti.cyclicHomology.exact_periodicity_connesB`,
  `TauCeti.cyclicHomology.functionExact_periodicity_connesB`: exactness `im(S_n) = ker(B_n)`.
* `TauCeti.cyclicHomology.periodicity_zero_rat_tprod_one`,
  `TauCeti.cyclicHomology.periodicity_zero_rat_tprod_one_ne_zero`,
  `TauCeti.cyclicHomology.periodicity_zero_rat_ne_zero`: explicit evaluation
  `S_0([1 ⊗ 1 ⊗ 1]) = (2⁻¹ : ℚ) • [1] ≠ 0` and nontriviality witness on `ℚ`.
-/

public section

noncomputable section

open PiTensorProduct

namespace TauCeti

section RawPeriodicity

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- Raw chain-level periodicity operator `S_n^{raw} = b'_n ∘ H̃_{n+1} ∘ b_{n+1}` on chains. -/
def rawConnesChainPeriodicity (n : ℕ) :
    hochschildChains R A (n + 2) →ₗ[R] hochschildChains R A n :=
  barBoundary R A n ∘ₗ unnormalizedCyclicChainRowHomotopy R A (n + 1) ∘ₗ
    hochschildBoundary R A (n + 1)

/-- Explicit formula for `TauCeti.rawConnesChainPeriodicity`. -/
theorem rawConnesChainPeriodicity_apply (n : ℕ) (z : hochschildChains R A (n + 2)) :
    rawConnesChainPeriodicity R A n z =
      barBoundary R A n
        (unnormalizedCyclicChainRowHomotopy R A (n + 1) (hochschildBoundary R A (n + 1) z)) :=
  (rfl)

private def cyclicCyclesPreimage (n : ℕ) : Submodule R (hochschildChains R A n) :=
  (cyclicCycles R A n).comap (cyclicRelSubmodule R A n).mkQ

private def cyclicCyclesPreimageProj (n : ℕ) :
    cyclicCyclesPreimage R A n →ₗ[R] cyclicCycles R A n :=
  ((cyclicRelSubmodule R A n).mkQ ∘ₗ (cyclicCyclesPreimage R A n).subtype).codRestrict
    (cyclicCycles R A n) fun z ↦ z.2

private theorem cyclicCyclesPreimageProj_surjective (n : ℕ) :
    Function.Surjective (cyclicCyclesPreimageProj R A n) := by
  intro ⟨q, hq⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A n) q
  exact ⟨⟨z, hq⟩, rfl⟩

end RawPeriodicity

section SBI

variable (R A : Type*) [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]

@[instance_reducible]
private def ratNatSuccInvertible (n : ℕ) : Invertible (n + 1 : R) where
  invOf := algebraMap ℚ R ((n + 1 : ℚ)⁻¹)
  invOf_mul_self := by
    have hne : (n + 1 : ℚ) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hcast : (n + 1 : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
    rw [hcast, ← map_mul, inv_mul_cancel₀ hne, map_one]
  mul_invOf_self := by
    have hne : (n + 1 : ℚ) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hcast : (n + 1 : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
    rw [hcast, ← map_mul, mul_inv_cancel₀ hne, map_one]

/-- Over a `ℚ`-algebra `R`, `im(1 - t_n) = ker(N_n)` in every degree `n`. -/
theorem mem_cyclicRelSubmodule_iff_cyclicChainNorm_eq_zero {n : ℕ}
    {x : hochschildChains R A n} :
    x ∈ cyclicRelSubmodule R A n ↔ cyclicChainNorm R A n x = 0 := by
  constructor
  · intro hx
    obtain ⟨u, rfl⟩ := (mem_cyclicRelSubmodule_iff R A).1 hx
    exact LinearMap.congr_fun (cyclicChainNorm_mul_one_sub_cyclicChainOperator R A n) u
  · intro hNx
    have hsplit := LinearMap.congr_fun
      (one_sub_cyclicChainOperator_mul_unnormalizedCyclicChainRowHomotopy R A n) x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      hNx, sub_zero] at hsplit
    let _ := ratNatSuccInvertible R n
    refine (mem_cyclicRelSubmodule_iff R A).2
      ⟨⅟(n + 1 : R) • unnormalizedCyclicChainRowHomotopy R A n x, ?_⟩
    rw [map_smul, LinearMap.sub_apply, one_apply_eq_self, hsplit, smul_smul, invOf_mul_self,
      one_smul]

/-- Exactness of Connes' SBI sequence at `HH_{n+1}(A)`: `im(B_n) = ker(I_{n+1})`. -/
theorem cyclicHomology.exact_connesB_toCyclic (n : ℕ) :
    LinearMap.range (cyclicHomology.connesB R A n) =
      LinearMap.ker (hochschildHomology.toCyclic R A (n + 1)) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact LinearMap.congr_fun (hochschildHomology.toCyclic_comp_connesB R A n) c
  · intro h hh
    obtain ⟨⟨z, hz⟩, rfl⟩ := hochschildHomology.mk_surjective (n + 1) h
    rw [LinearMap.mem_ker, hochschildHomology.toCyclic_mk, cyclicHomology.mk_eq_zero_iff] at hh
    obtain ⟨q, hq⟩ := hh
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A (n + 2)) q
    rw [cyclicBoundary_mk, Submodule.Quotient.eq] at hq
    obtain ⟨u, hu⟩ := (mem_cyclicRelSubmodule_iff R A).1 hq
    have hbz : hochschildBoundary R A n z = 0 := by
      rw [hochschildCycles_succ, LinearMap.mem_ker] at hz
      exact hz
    have hbu : hochschildBoundary R A n ((1 - cyclicChainOperator R A (n + 1)) u) = 0 := by
      rw [hu, map_sub]
      have hbb : hochschildBoundary R A n (hochschildBoundary R A (n + 1) y) = 0 :=
        LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary R A n) y
      rw [hbb, hbz, sub_self]
    let _ := ratNatSuccInvertible R n
    let x : hochschildChains R A n := ⅟(n + 1 : R) • barBoundary R A n u
    have ⟨hNx, hdiff⟩ := connesChainB_sub_eq_hochschildBoundary_of_apply_one_sub R A u hbu
    have hxcycle : (Submodule.Quotient.mk x : cyclicChains R A n) ∈ cyclicCycles R A n := by
      cases n with
      | zero => rw [cyclicCycles_zero]; trivial
      | succ m =>
        rw [cyclicCycles_succ, LinearMap.mem_ker, cyclicBoundary_mk,
          Submodule.Quotient.mk_eq_zero, mem_cyclicRelSubmodule_iff_cyclicChainNorm_eq_zero]
        have hcomm := LinearMap.congr_fun (cyclicChainNorm_comp_hochschildBoundary R A m) x
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hNx] at hcomm
        rw [hcomm]
        exact LinearMap.congr_fun (barBoundary_comp_barBoundary R A m) u
    refine ⟨cyclicHomology.mk ⟨Submodule.Quotient.mk (-x), (cyclicCycles R A n).neg_mem hxcycle⟩,
      ?_⟩
    rw [cyclicHomology.connesB_mk, ← sub_eq_zero, ← hochschildHomology.mk_sub,
      hochschildHomology.mk_eq_zero_iff]
    refine ⟨-(y - (1 - cyclicChainOperator R A (n + 2)) (barChainContraction R A (n + 1) u)), ?_⟩
    simp only [Submodule.coe_sub, cyclicChainConnesB_mk, map_neg, map_sub]
    rw [← hdiff, hu]
    abel

/-- `Function.Exact` form of exactness at `HH_{n+1}(A)` for Connes' SBI sequence. -/
theorem cyclicHomology.functionExact_connesB_toCyclic (n : ℕ) :
    Function.Exact (cyclicHomology.connesB R A n) (hochschildHomology.toCyclic R A (n + 1)) := by
  intro x
  rw [← LinearMap.mem_ker, ← cyclicHomology.exact_connesB_toCyclic R A n, LinearMap.mem_range]
  rfl

/-- Normalized chain-level periodicity operator `((n+1)(n+2))⁻¹ • (b'_n ∘ H̃_{n+1} ∘ b_{n+1})`. -/
def scaledConnesChainPeriodicity (n : ℕ) :
    hochschildChains R A (n + 2) →ₗ[R] hochschildChains R A n :=
  algebraMap ℚ R (((n + 1 : ℚ) * (n + 2 : ℚ))⁻¹) • rawConnesChainPeriodicity R A n

/-- Explicit formula for `TauCeti.scaledConnesChainPeriodicity`. -/
theorem scaledConnesChainPeriodicity_apply (n : ℕ) (z : hochschildChains R A (n + 2)) :
    scaledConnesChainPeriodicity R A n z =
      algebraMap ℚ R (((n + 1 : ℚ) * (n + 2 : ℚ))⁻¹) • rawConnesChainPeriodicity R A n z :=
  (rfl)

private theorem scaledConnesChainPeriodicity_cycle_and_diff {n : ℕ}
    {z : hochschildChains R A (n + 2)}
    (hz : (Submodule.Quotient.mk z : cyclicChains R A (n + 2)) ∈ cyclicCycles R A (n + 2)) :
    (Submodule.Quotient.mk (scaledConnesChainPeriodicity R A n z) : cyclicChains R A n) ∈
      cyclicCycles R A n ∧
      hochschildBoundary R A (n + 1) z - connesChainB R A n
          (scaledConnesChainPeriodicity R A n z) =
        hochschildBoundary R A (n + 1)
          ((1 - cyclicChainOperator R A (n + 2))
            (barChainContraction R A (n + 1)
              (algebraMap ℚ R ((n + 2 : ℚ)⁻¹) •
                unnormalizedCyclicChainRowHomotopy R A (n + 1)
                  (hochschildBoundary R A (n + 1) z)))) := by
  let _ := ratNatSuccInvertible R n
  have hbz : hochschildBoundary R A (n + 1) z ∈ cyclicRelSubmodule R A (n + 1) := by
    rw [cyclicCycles_succ, LinearMap.mem_ker, cyclicBoundary_mk, Submodule.Quotient.mk_eq_zero]
      at hz
    exact hz
  have hNbz : cyclicChainNorm R A (n + 1) (hochschildBoundary R A (n + 1) z) = 0 :=
    (mem_cyclicRelSubmodule_iff_cyclicChainNorm_eq_zero R A).1 hbz
  let u : hochschildChains R A (n + 1) :=
    algebraMap ℚ R ((n + 2 : ℚ)⁻¹) •
      unnormalizedCyclicChainRowHomotopy R A (n + 1) (hochschildBoundary R A (n + 1) z)
  have hu_eq : (1 - cyclicChainOperator R A (n + 1)) u = hochschildBoundary R A (n + 1) z := by
    have hsplit := LinearMap.congr_fun
      (one_sub_cyclicChainOperator_mul_unnormalizedCyclicChainRowHomotopy R A (n + 1))
      (hochschildBoundary R A (n + 1) z)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      hNbz, sub_zero] at hsplit
    have hne : (n + 2 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have hinv : algebraMap ℚ R ((n + 2 : ℚ)⁻¹) * (((n + 1 : ℕ) : R) + 1) = 1 := by
      have hcast : ((n + 1 : ℕ) : R) + 1 = algebraMap ℚ R (n + 2 : ℚ) := by
        rw [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_ofNat]
        ring
      rw [hcast, ← map_mul, inv_mul_cancel₀ hne, map_one]
    simp only [u, map_smul, LinearMap.sub_apply, one_apply_eq_self, hsplit, smul_smul, hinv,
      one_smul]
  have hbu : hochschildBoundary R A n ((1 - cyclicChainOperator R A (n + 1)) u) = 0 := by
    rw [hu_eq]
    exact LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary R A n) z
  have hx_eq : scaledConnesChainPeriodicity R A n z = ⅟(n + 1 : R) • barBoundary R A n u := by
    rw [scaledConnesChainPeriodicity_apply, rawConnesChainPeriodicity_apply]
    simp only [u, map_smul, smul_smul]
    congr 1
    change algebraMap ℚ R (((n + 1 : ℚ) * (n + 2 : ℚ))⁻¹) =
      algebraMap ℚ R ((n + 1 : ℚ)⁻¹) * algebraMap ℚ R ((n + 2 : ℚ)⁻¹)
    rw [← map_mul, mul_inv]
  have ⟨hNx, hdiff⟩ := connesChainB_sub_eq_hochschildBoundary_of_apply_one_sub R A u hbu
  rw [← hx_eq] at hNx hdiff
  rw [hu_eq] at hdiff
  refine ⟨?_, hdiff⟩
  cases n with
  | zero => rw [cyclicCycles_zero]; trivial
  | succ m =>
    rw [cyclicCycles_succ, LinearMap.mem_ker, cyclicBoundary_mk, Submodule.Quotient.mk_eq_zero,
      mem_cyclicRelSubmodule_iff_cyclicChainNorm_eq_zero]
    have hcomm := LinearMap.congr_fun (cyclicChainNorm_comp_hochschildBoundary R A m)
      (scaledConnesChainPeriodicity R A (m + 1) z)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hNx] at hcomm
    rw [hcomm]
    exact LinearMap.congr_fun (barBoundary_comp_barBoundary R A m) u

/-- `scaledConnesChainPeriodicity` maps cyclic `(n + 2)`-cycle representatives to cyclic
`n`-cycles. -/
theorem scaledConnesChainPeriodicity_mem_cyclicCycles {n : ℕ}
    {z : hochschildChains R A (n + 2)}
    (hz : (Submodule.Quotient.mk z : cyclicChains R A (n + 2)) ∈ cyclicCycles R A (n + 2)) :
    (Submodule.Quotient.mk (scaledConnesChainPeriodicity R A n z) : cyclicChains R A n) ∈
      cyclicCycles R A n :=
  (scaledConnesChainPeriodicity_cycle_and_diff R A hz).1

private theorem scaledConnesChainPeriodicity_one_sub_mem_boundaries (n : ℕ)
    (y : hochschildChains R A (n + 2)) :
    ∃ (p : hochschildChains R A (n + 1)) (q : hochschildChains R A n),
      scaledConnesChainPeriodicity R A n ((1 - cyclicChainOperator R A (n + 2)) y) =
        hochschildBoundary R A n p + (1 - cyclicChainOperator R A n) q := by
  have h1 : hochschildBoundary R A (n + 1) ((1 - cyclicChainOperator R A (n + 2)) y) =
      (1 - cyclicChainOperator R A (n + 1)) (barBoundary R A (n + 1) y) :=
    LinearMap.congr_fun (hochschildBoundary_comp_one_sub_cyclicChainOperator R A (n + 1)) y
  have h2 := LinearMap.congr_fun
    (unnormalizedCyclicChainRowHomotopy_mul_one_sub_cyclicChainOperator R A (n + 1))
    (barBoundary R A (n + 1) y)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at h2
  have hraw : rawConnesChainPeriodicity R A n ((1 - cyclicChainOperator R A (n + 2)) y) =
      -cyclicChainNorm R A n (hochschildBoundary R A n (barBoundary R A (n + 1) y)) := by
    rw [rawConnesChainPeriodicity_apply, h1]
    simp only [LinearMap.sub_apply, one_apply_eq_self] at h2 ⊢
    rw [h2, map_sub, map_smul]
    have hbb : barBoundary R A n (barBoundary R A (n + 1) y) = 0 :=
      LinearMap.congr_fun (barBoundary_comp_barBoundary R A n) y
    have hcomm := LinearMap.congr_fun (cyclicChainNorm_comp_hochschildBoundary R A n)
      (barBoundary R A (n + 1) y)
    rw [hbb, smul_zero, zero_sub, ← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply]
  have hsplit := LinearMap.congr_fun
    (one_sub_cyclicChainOperator_mul_unnormalizedCyclicChainRowHomotopy R A n)
    (hochschildBoundary R A n (barBoundary R A (n + 1) y))
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    at hsplit
  let c : R := algebraMap ℚ R (((n + 1 : ℚ) * (n + 2 : ℚ))⁻¹)
  refine ⟨-(c * (n + 1 : R)) • barBoundary R A (n + 1) y,
    c • unnormalizedCyclicChainRowHomotopy R A n
      (hochschildBoundary R A n (barBoundary R A (n + 1) y)), ?_⟩
  rw [scaledConnesChainPeriodicity_apply, hraw, map_smul, map_smul, LinearMap.sub_apply,
    one_apply_eq_self, hsplit]
  have hN : -cyclicChainNorm R A n (hochschildBoundary R A n (barBoundary R A (n + 1) y)) =
      -(n + 1 : R) • hochschildBoundary R A n (barBoundary R A (n + 1) y) +
        ((n + 1 : R) • hochschildBoundary R A n (barBoundary R A (n + 1) y) -
          cyclicChainNorm R A n (hochschildBoundary R A n (barBoundary R A (n + 1) y))) := by
    rw [neg_smul]
    abel
  rw [hN, smul_add, neg_smul, neg_smul, smul_neg, smul_smul]

private def cyclicPeriodicityPreMap (n : ℕ) :
    cyclicCyclesPreimage R A (n + 2) →ₗ[R] cyclicHomology R A n :=
  cyclicHomology.mkLinearMap R A n ∘ₗ
    (((cyclicRelSubmodule R A n).mkQ ∘ₗ scaledConnesChainPeriodicity R A n ∘ₗ
        (cyclicCyclesPreimage R A (n + 2)).subtype).codRestrict
      (cyclicCycles R A n) fun z ↦ scaledConnesChainPeriodicity_mem_cyclicCycles R A z.2)

private def cyclicPeriodicityOnCycles (n : ℕ) :
    cyclicCycles R A (n + 2) →ₗ[R] cyclicHomology R A n :=
  ((LinearMap.ker (cyclicCyclesPreimageProj R A (n + 2))).liftQ
    (cyclicPeriodicityPreMap R A n) fun z hz ↦ by
      rw [LinearMap.mem_ker] at hz ⊢
      have hq0 : (Submodule.Quotient.mk z.1 : cyclicChains R A (n + 2)) = 0 :=
        congrArg Subtype.val hz
      rw [Submodule.Quotient.mk_eq_zero] at hq0
      obtain ⟨y, hy⟩ := (mem_cyclicRelSubmodule_iff R A).1 hq0
      obtain ⟨p, q, hpq⟩ := scaledConnesChainPeriodicity_one_sub_mem_boundaries R A n y
      rw [cyclicPeriodicityPreMap, LinearMap.comp_apply, cyclicHomology.mkLinearMap_apply,
        cyclicHomology.mk_eq_zero_iff]
      refine ⟨Submodule.Quotient.mk p, ?_⟩
      change cyclicBoundary R A n (Submodule.Quotient.mk p) =
        Submodule.Quotient.mk (scaledConnesChainPeriodicity R A n z.1)
      rw [cyclicBoundary_mk, ← hy, hpq, Submodule.Quotient.mk_add]
      have hqzero : (Submodule.Quotient.mk ((1 - cyclicChainOperator R A n) q) :
          cyclicChains R A n) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ((mem_cyclicRelSubmodule_iff R A).2 ⟨q, rfl⟩)
      rw [hqzero, add_zero]) ∘ₗ
    ((cyclicCyclesPreimageProj R A (n + 2)).quotKerEquivOfSurjective
      (cyclicCyclesPreimageProj_surjective R A (n + 2))).symm.toLinearMap

private theorem cyclicPeriodicityOnCycles_mk {n : ℕ} (z : hochschildChains R A (n + 2))
    (hz : (Submodule.Quotient.mk z : cyclicChains R A (n + 2)) ∈ cyclicCycles R A (n + 2)) :
    cyclicPeriodicityOnCycles R A n ⟨Submodule.Quotient.mk z, hz⟩ =
      cyclicHomology.mk
        ⟨Submodule.Quotient.mk (scaledConnesChainPeriodicity R A n z),
          scaledConnesChainPeriodicity_mem_cyclicCycles R A hz⟩ := by
  have hsymm :
      ((cyclicCyclesPreimageProj R A (n + 2)).quotKerEquivOfSurjective
          (cyclicCyclesPreimageProj_surjective R A (n + 2))).symm
        ⟨Submodule.Quotient.mk z, hz⟩ =
      (LinearMap.ker (cyclicCyclesPreimageProj R A (n + 2))).mkQ
        (⟨z, hz⟩ : cyclicCyclesPreimage R A (n + 2)) := by
    rw [LinearEquiv.symm_apply_eq, Submodule.mkQ_apply]
    exact (LinearMap.quotKerEquivOfSurjective_apply_mk
      (cyclicCyclesPreimageProj R A (n + 2))
      (cyclicCyclesPreimageProj_surjective R A (n + 2))
      (⟨z, hz⟩ : cyclicCyclesPreimage R A (n + 2))).symm
  rw [cyclicPeriodicityOnCycles, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
    Submodule.mkQ_apply, Submodule.liftQ_apply, cyclicPeriodicityPreMap, LinearMap.comp_apply,
    cyclicHomology.mkLinearMap_apply]
  rfl

/-- Connes' periodicity operator `S_n : HC_{n+2}(A) → HC_n(A)` over any `ℚ`-algebra `R`. -/
def cyclicHomology.periodicity (n : ℕ) :
    cyclicHomology R A (n + 2) →ₗ[R] cyclicHomology R A n :=
  cyclicHomology.desc (cyclicPeriodicityOnCycles R A n) fun y ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A (n + 3)) y
    have hbw : (Submodule.Quotient.mk (hochschildBoundary R A (n + 2) w) :
        cyclicChains R A (n + 2)) ∈ cyclicCycles R A (n + 2) := by
      rw [← cyclicBoundary_mk]
      exact cyclicBoundary_mem_cyclicCycles R A (n + 2) (Submodule.Quotient.mk w)
    have hcyc : (⟨cyclicBoundary R A (n + 2) (Submodule.Quotient.mk w),
        cyclicBoundary_mem_cyclicCycles R A (n + 2) (Submodule.Quotient.mk w)⟩ :
        cyclicCycles R A (n + 2)) = ⟨Submodule.Quotient.mk (hochschildBoundary R A (n + 2) w),
          hbw⟩ := Subtype.ext (cyclicBoundary_mk R A (n + 2) w)
    rw [hcyc, cyclicPeriodicityOnCycles_mk, cyclicHomology.mk_eq_zero_iff]
    have hbb := LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary R A (n + 1)) w
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
    refine ⟨0, ?_⟩
    dsimp only
    rw [map_zero, scaledConnesChainPeriodicity_apply, rawConnesChainPeriodicity_apply, hbb,
      map_zero, map_zero, smul_zero, Submodule.Quotient.mk_zero]

/-- Explicit evaluation of `cyclicHomology.periodicity` on a represented cycle. -/
theorem cyclicHomology.periodicity_mk {n : ℕ} (z : hochschildChains R A (n + 2))
    (hz : (Submodule.Quotient.mk z : cyclicChains R A (n + 2)) ∈ cyclicCycles R A (n + 2)) :
    cyclicHomology.periodicity R A n (cyclicHomology.mk ⟨Submodule.Quotient.mk z, hz⟩) =
      cyclicHomology.mk
        ⟨Submodule.Quotient.mk (scaledConnesChainPeriodicity R A n z),
          scaledConnesChainPeriodicity_mem_cyclicCycles R A hz⟩ := by
  rw [cyclicHomology.periodicity, cyclicHomology.desc_mk]
  exact cyclicPeriodicityOnCycles_mk R A z hz

/-- Whenever `b_{n+1}(z) = (1 - t_{n+1})(u)`, the rescaled bar boundary `(n + 1)⁻¹ • b'_n(u)`
represents a cyclic `n`-cycle. -/
theorem mk_barBoundary_mem_cyclicCycles_of_eq_one_sub {n : ℕ}
    (z : hochschildChains R A (n + 2)) (u : hochschildChains R A (n + 1))
    (hzu : hochschildBoundary R A (n + 1) z = (1 - cyclicChainOperator R A (n + 1)) u) :
    (Submodule.Quotient.mk (algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • barBoundary R A n u) :
      cyclicChains R A n) ∈ cyclicCycles R A n := by
  cases n with
  | zero =>
    rw [cyclicCycles_zero]
    exact Submodule.mem_top
  | succ m =>
    rw [cyclicCycles_succ, LinearMap.mem_ker, cyclicBoundary_mk, Submodule.Quotient.mk_eq_zero,
      mem_cyclicRelSubmodule_iff_cyclicChainNorm_eq_zero, map_smul, map_smul]
    suffices h0 : cyclicChainNorm R A m (hochschildBoundary R A m (barBoundary R A (m + 1) u)) = 0
        by rw [h0, smul_zero]
    have hcomm := LinearMap.congr_fun (cyclicChainNorm_comp_hochschildBoundary R A m)
      (barBoundary R A (m + 1) u)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
    rw [hcomm]
    have h1t : (1 - cyclicChainOperator R A (m + 1)) (barBoundary R A (m + 1) u) = 0 := by
      have hbc := LinearMap.congr_fun
        (hochschildBoundary_comp_one_sub_cyclicChainOperator R A (m + 1)) u
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hbc
      rw [← hbc, ← hzu]
      exact LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary R A (m + 1)) z
    have hsplit := LinearMap.congr_fun
      (unnormalizedCyclicChainRowHomotopy_mul_one_sub_cyclicChainOperator R A (m + 1))
      (barBoundary R A (m + 1) u)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
      at hsplit
    have h1t' : barBoundary R A (m + 1) u -
        cyclicChainOperator R A (m + 1) (barBoundary R A (m + 1) u) = 0 := by
      simpa only [LinearMap.sub_apply, one_apply_eq_self] using h1t
    rw [h1t', map_zero] at hsplit
    have hN : cyclicChainNorm R A (m + 1) (barBoundary R A (m + 1) u) =
        ((m + 1 : ℕ) + 1 : R) • barBoundary R A (m + 1) u := by
      have := sub_eq_zero.mp hsplit.symm
      exact this.symm
    rw [hN, map_smul]
    have hbb := LinearMap.congr_fun (barBoundary_comp_barBoundary R A m) u
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
    rw [hbb, smul_zero]

/-- Zigzag characterization of Connes' periodicity operator: whenever
`b_{n+1}(z) = (1 - t_{n+1})(u)`, `S_n([z̄])` is represented by `(n + 1)⁻¹ • b'_n(u)`. -/
theorem cyclicHomology.periodicity_mk_of_eq_one_sub {n : ℕ}
    (z : hochschildChains R A (n + 2)) (u : hochschildChains R A (n + 1))
    (hz : (Submodule.Quotient.mk z : cyclicChains R A (n + 2)) ∈ cyclicCycles R A (n + 2))
    (hzu : hochschildBoundary R A (n + 1) z = (1 - cyclicChainOperator R A (n + 1)) u) :
    cyclicHomology.periodicity R A n (cyclicHomology.mk ⟨Submodule.Quotient.mk z, hz⟩) =
      cyclicHomology.mk
        ⟨Submodule.Quotient.mk (algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • barBoundary R A n u),
          mk_barBoundary_mem_cyclicCycles_of_eq_one_sub R A z u hzu⟩ := by
  rw [cyclicHomology.periodicity_mk, ← sub_eq_zero, ← cyclicHomology.mk_sub,
    cyclicHomology.mk_eq_zero_iff]
  have hsplit1 := LinearMap.congr_fun
    (unnormalizedCyclicChainRowHomotopy_mul_one_sub_cyclicChainOperator R A (n + 1)) u
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    at hsplit1
  have hraw : rawConnesChainPeriodicity R A n z =
      ((n + 1 : R) + 1) • barBoundary R A n u -
        cyclicChainNorm R A n (hochschildBoundary R A n u) := by
    rw [rawConnesChainPeriodicity_apply, hzu, LinearMap.sub_apply, one_apply_eq_self, hsplit1,
      map_sub, map_smul]
    have hcomm := LinearMap.congr_fun (cyclicChainNorm_comp_hochschildBoundary R A n) u
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
    rw [hcomm, Nat.cast_add, Nat.cast_one]
  have hsplitB := LinearMap.congr_fun
    (one_sub_cyclicChainOperator_mul_unnormalizedCyclicChainRowHomotopy R A n)
    (hochschildBoundary R A n u)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    at hsplitB
  let c : R := algebraMap ℚ R (((n + 1 : ℚ) * (n + 2 : ℚ))⁻¹)
  have hcoeff1 : c * ((n + 1 : R) + 1) = algebraMap ℚ R ((n + 1 : ℚ)⁻¹) := by
    have hne2 : (n + 2 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have h2 : (n + 1 : R) + 1 = algebraMap ℚ R (n + 2 : ℚ) := by
      rw [map_add, map_natCast, map_ofNat]; ring
    dsimp only [c]
    rw [h2, ← map_mul]
    congr 1
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hne2, mul_one]
  refine ⟨Submodule.Quotient.mk (-(c * (n + 1 : R)) • u), ?_⟩
  rw [cyclicBoundary_mk]
  change Submodule.Quotient.mk (hochschildBoundary R A n (-(c * (n + 1 : R)) • u)) =
    Submodule.Quotient.mk (scaledConnesChainPeriodicity R A n z) -
      Submodule.Quotient.mk (algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • barBoundary R A n u)
  rw [scaledConnesChainPeriodicity_apply, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  refine (mem_cyclicRelSubmodule_iff R A).2
    ⟨(-c) • unnormalizedCyclicChainRowHomotopy R A n (hochschildBoundary R A n u), ?_⟩
  rw [map_smul, LinearMap.sub_apply, one_apply_eq_self, hsplitB, hraw, map_smul]
  have hterm : algebraMap ℚ R (((n + 1 : ℚ) * (n + 2 : ℚ))⁻¹) •
      (((n + 1 : R) + 1) • barBoundary R A n u -
        cyclicChainNorm R A n (hochschildBoundary R A n u)) =
      algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • barBoundary R A n u -
        c • cyclicChainNorm R A n (hochschildBoundary R A n u) := by
    change c • _ = _
    rw [smul_sub, smul_smul, hcoeff1]
  rw [hterm]
  simp only [smul_sub, neg_smul, mul_smul]
  abel

/-- Exactness composition `S_n ∘ I_{n+2} = 0`. -/
@[simp]
theorem cyclicHomology.periodicity_comp_toCyclic (n : ℕ) :
    cyclicHomology.periodicity R A n ∘ₗ hochschildHomology.toCyclic R A (n + 2) = 0 := by
  apply LinearMap.ext
  intro h
  obtain ⟨⟨z, hz⟩, rfl⟩ := hochschildHomology.mk_surjective (n + 2) h
  rw [LinearMap.comp_apply, hochschildHomology.toCyclic_mk, cyclicHomology.periodicity_mk,
    LinearMap.zero_apply, cyclicHomology.mk_eq_zero_iff]
  have hbz : hochschildBoundary R A (n + 1) z = 0 := by
    rw [hochschildCycles_succ, LinearMap.mem_ker] at hz
    exact hz
  refine ⟨0, ?_⟩
  dsimp only
  rw [map_zero, scaledConnesChainPeriodicity_apply, rawConnesChainPeriodicity_apply, hbz, map_zero,
    map_zero, smul_zero, Submodule.Quotient.mk_zero]

/-- Exactness composition `B_n ∘ S_n = 0`. -/
@[simp]
theorem cyclicHomology.connesB_comp_periodicity (n : ℕ) :
    cyclicHomology.connesB R A n ∘ₗ cyclicHomology.periodicity R A n = 0 := by
  apply LinearMap.ext
  intro c
  obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicHomology.mk_surjective (n + 2) c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A (n + 2)) q
  rw [LinearMap.comp_apply, cyclicHomology.periodicity_mk, cyclicHomology.connesB_mk,
    LinearMap.zero_apply, hochschildHomology.mk_eq_zero_iff]
  have hdiff := (scaledConnesChainPeriodicity_cycle_and_diff R A hq).2
  refine ⟨z - (1 - cyclicChainOperator R A (n + 2))
    (barChainContraction R A (n + 1)
      (algebraMap ℚ R ((n + 2 : ℚ)⁻¹) •
        unnormalizedCyclicChainRowHomotopy R A (n + 1) (hochschildBoundary R A (n + 1) z))), ?_⟩
  dsimp only
  rw [map_sub, ← hdiff, cyclicChainConnesB_mk]
  abel

/-- Exactness of Connes' SBI sequence at `HC_{n+2}(A)`: `im(I_{n+2}) = ker(S_n)`. -/
theorem cyclicHomology.exact_toCyclic_periodicity (n : ℕ) :
    LinearMap.range (hochschildHomology.toCyclic R A (n + 2)) =
      LinearMap.ker (cyclicHomology.periodicity R A n) := by
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    exact LinearMap.congr_fun (cyclicHomology.periodicity_comp_toCyclic R A n) h
  · intro c hc
    obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicHomology.mk_surjective (n + 2) c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A (n + 2)) q
    rw [LinearMap.mem_ker, cyclicHomology.periodicity_mk, cyclicHomology.mk_eq_zero_iff] at hc
    obtain ⟨p', hp'⟩ := hc
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A (n + 1)) p'
    dsimp only at hp'
    rw [cyclicBoundary_mk, Submodule.Quotient.eq] at hp'
    obtain ⟨v, hv⟩ := (mem_cyclicRelSubmodule_iff R A).1 hp'
    have hBx : connesChainB R A n (scaledConnesChainPeriodicity R A n z) =
        -hochschildBoundary R A (n + 1) (connesChainB R A (n + 1) p) := by
      have hx : scaledConnesChainPeriodicity R A n z =
          hochschildBoundary R A n p - (1 - cyclicChainOperator R A n) v := by
        rw [hv]; abel
      rw [hx, map_sub]
      have hv0 : connesChainB R A n ((1 - cyclicChainOperator R A n) v) = 0 :=
        LinearMap.congr_fun (connesChainB_comp_one_sub_cyclicChainOperator R A n) v
      have hanti := LinearMap.congr_fun (connesChainB_comp_hochschildBoundary_add R A n) p
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
      rw [hv0, sub_zero]
      exact eq_neg_of_add_eq_zero_left hanti
    have hdiff := (scaledConnesChainPeriodicity_cycle_and_diff R A hq).2
    let u : hochschildChains R A (n + 1) :=
      algebraMap ℚ R ((n + 2 : ℚ)⁻¹) •
        unnormalizedCyclicChainRowHomotopy R A (n + 1) (hochschildBoundary R A (n + 1) z)
    let z' : hochschildChains R A (n + 2) :=
      z + connesChainB R A (n + 1) p -
        (1 - cyclicChainOperator R A (n + 2)) (barChainContraction R A (n + 1) u)
    have hz' : z' ∈ hochschildCycles R A (n + 2) := by
      rw [hochschildCycles_succ, LinearMap.mem_ker]
      simp only [z', map_sub, map_add]
      have hdiff' : hochschildBoundary R A (n + 1) z -
          connesChainB R A n (scaledConnesChainPeriodicity R A n z) =
          hochschildBoundary R A (n + 1)
            ((1 - cyclicChainOperator R A (n + 2)) (barChainContraction R A (n + 1) u)) := hdiff
      rw [← hdiff', hBx]
      abel
    refine ⟨hochschildHomology.mk ⟨z', hz'⟩, ?_⟩
    rw [hochschildHomology.toCyclic_mk]
    apply congrArg cyclicHomology.mk
    apply Subtype.ext
    change (Submodule.Quotient.mk z' : cyclicChains R A (n + 2)) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    have hsub : z' - z = (1 - cyclicChainOperator R A (n + 2))
        (barChainContraction R A (n + 1) (cyclicChainNorm R A (n + 1) p) -
          barChainContraction R A (n + 1) u) := by
      simp only [z', connesChainB_def, LinearMap.comp_apply, map_sub]
      abel
    exact (mem_cyclicRelSubmodule_iff R A).2 ⟨_, hsub.symm⟩

/-- `Function.Exact` form of exactness at `HC_{n+2}(A)` for Connes' SBI sequence. -/
theorem cyclicHomology.functionExact_toCyclic_periodicity (n : ℕ) :
    Function.Exact (hochschildHomology.toCyclic R A (n + 2))
      (cyclicHomology.periodicity R A n) := by
  intro x
  rw [← LinearMap.mem_ker, ← cyclicHomology.exact_toCyclic_periodicity R A n,
    LinearMap.mem_range]
  rfl

/-- Exactness of Connes' SBI sequence at `HC_n(A)`: `im(S_n) = ker(B_n)`. -/
theorem cyclicHomology.exact_periodicity_connesB (n : ℕ) :
    LinearMap.range (cyclicHomology.periodicity R A n) =
      LinearMap.ker (cyclicHomology.connesB R A n) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact LinearMap.congr_fun (cyclicHomology.connesB_comp_periodicity R A n) c
  · intro c hc
    obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicHomology.mk_surjective n c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A n) q
    rw [LinearMap.mem_ker, cyclicHomology.connesB_mk, hochschildHomology.mk_eq_zero_iff] at hc
    obtain ⟨z, hz⟩ := hc
    dsimp only at hz
    rw [cyclicChainConnesB_mk] at hz
    have hz_cycle : (Submodule.Quotient.mk z : cyclicChains R A (n + 2)) ∈
        cyclicCycles R A (n + 2) := by
      rw [cyclicCycles_succ, LinearMap.mem_ker, cyclicBoundary_mk, Submodule.Quotient.mk_eq_zero,
        hz, connesChainB_def]
      exact (mem_cyclicRelSubmodule_iff R A).2 ⟨_, rfl⟩
    refine ⟨cyclicHomology.mk ⟨Submodule.Quotient.mk z, hz_cycle⟩, ?_⟩
    let v : hochschildChains R A (n + 1) := barChainContraction R A n (cyclicChainNorm R A n x)
    have hbz : hochschildBoundary R A (n + 1) z = (1 - cyclicChainOperator R A (n + 1)) v := by
      rw [connesChainB_def] at hz
      exact hz
    have hbv : barBoundary R A n v = cyclicChainNorm R A n x := by
      cases n with
      | zero =>
        exact LinearMap.congr_fun (barBoundary_comp_barChainContraction_zero R A)
          (cyclicChainNorm R A 0 x)
      | succ m =>
        have hbar := LinearMap.congr_fun (barChainContraction_comp_barBoundary_add R A m)
          (cyclicChainNorm R A (m + 1) x)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, one_apply_eq_self] at hbar
        have hcomm := LinearMap.congr_fun (cyclicChainNorm_comp_hochschildBoundary R A m) x
        have hbx : hochschildBoundary R A m x ∈ cyclicRelSubmodule R A m := by
          rw [cyclicCycles_succ, LinearMap.mem_ker, cyclicBoundary_mk,
            Submodule.Quotient.mk_eq_zero] at hq
          exact hq
        have hNbx : cyclicChainNorm R A m (hochschildBoundary R A m x) = 0 :=
          (mem_cyclicRelSubmodule_iff_cyclicChainNorm_eq_zero R A).1 hbx
        rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
        have hkill : barBoundary R A m (cyclicChainNorm R A (m + 1) x) = 0 := by
          rw [← hcomm, hNbx]
        rw [hkill, map_zero, zero_add] at hbar
        exact hbar
    rw [cyclicHomology.periodicity_mk_of_eq_one_sub R A z v hz_cycle hbz]
    apply congrArg cyclicHomology.mk
    apply Subtype.ext
    change (Submodule.Quotient.mk (algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • barBoundary R A n v) :
        cyclicChains R A n) = Submodule.Quotient.mk x
    rw [hbv, Submodule.Quotient.eq]
    have hsplitN := LinearMap.congr_fun
      (one_sub_cyclicChainOperator_mul_unnormalizedCyclicChainRowHomotopy R A n) x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
      at hsplitN
    let a : R := algebraMap ℚ R ((n + 1 : ℚ)⁻¹)
    have ha : a * (n + 1 : R) = 1 := by
      have h1 : (n + 1 : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
      dsimp only [a]
      rw [h1, ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
    refine (mem_cyclicRelSubmodule_iff R A).2
      ⟨(-a) • unnormalizedCyclicChainRowHomotopy R A n x, ?_⟩
    rw [map_smul, LinearMap.sub_apply, one_apply_eq_self, hsplitN, smul_sub, neg_smul,
      smul_smul, ha, one_smul, neg_smul]
    dsimp only [a]
    abel

/-- `Function.Exact` form of exactness at `HC_n(A)` for Connes' SBI sequence. -/
theorem cyclicHomology.functionExact_periodicity_connesB (n : ℕ) :
    Function.Exact (cyclicHomology.periodicity R A n) (cyclicHomology.connesB R A n) := by
  intro x
  rw [← LinearMap.mem_ker, ← cyclicHomology.exact_periodicity_connesB R A n,
    LinearMap.mem_range]
  rfl

end SBI

section Witness

private theorem hochschildBoundary_one_tprod_one_rat :
    hochschildBoundary ℚ ℚ 1 (tprod ℚ (fun _ : Fin 3 ↦ (1 : ℚ))) =
      tprod ℚ (fun _ : Fin 2 ↦ (1 : ℚ)) := by
  rw [hochschildBoundary_tprod, Fin.sum_univ_three]
  have hface : ∀ i : Fin 3, hochschildFace i (fun _ : Fin 3 ↦ (1 : ℚ)) =
      fun _ : Fin 2 ↦ (1 : ℚ) := by
    intro i
    ext j
    fin_cases i
    · change hochschildFace (0 : Fin 2).castSucc (fun _ : Fin 3 ↦ (1 : ℚ)) j = 1
      rw [hochschildFace_castSucc]
      fin_cases j <;> simp [Fin.contractNth]
    · change hochschildFace (1 : Fin 2).castSucc (fun _ : Fin 3 ↦ (1 : ℚ)) j = 1
      rw [hochschildFace_castSucc]
      fin_cases j <;> simp [Fin.contractNth]
    · change hochschildFace (Fin.last 2) (fun _ : Fin 3 ↦ (1 : ℚ)) j = 1
      rw [hochschildFace_last]
      fin_cases j <;> simp
  simp only [hface, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, add_neg_cancel, zero_add]

private theorem hochschildBoundary_one_tprod_one_rat_eq_one_sub :
    hochschildBoundary ℚ ℚ 1 (tprod ℚ (fun _ : Fin 3 ↦ (1 : ℚ))) =
      (1 - cyclicChainOperator ℚ ℚ 1) ((2⁻¹ : ℚ) • tprod ℚ (fun _ : Fin 2 ↦ (1 : ℚ))) := by
  rw [hochschildBoundary_one_tprod_one_rat, map_smul, LinearMap.sub_apply, one_apply_eq_self,
    cyclicChainOperator_tprod]
  have hrot : ((fun _ : Fin 2 ↦ (1 : ℚ)) ∘ (finRotate 2).symm) = fun _ ↦ (1 : ℚ) := rfl
  rw [hrot, pow_one, neg_smul, one_smul, sub_neg_eq_add, smul_add, ← add_smul]
  norm_num

/-- On `ℚ`, the pure `2`-chain `1 ⊗ 1 ⊗ 1` represents a cyclic `2`-cycle. -/
theorem tprod_one_mem_cyclicCycles_two :
    (Submodule.Quotient.mk (tprod ℚ (fun _ : Fin 3 ↦ (1 : ℚ))) :
      cyclicChains ℚ ℚ 2) ∈ cyclicCycles ℚ ℚ 2 := by
  rw [cyclicCycles_succ, LinearMap.mem_ker, cyclicBoundary_mk, Submodule.Quotient.mk_eq_zero,
    hochschildBoundary_one_tprod_one_rat_eq_one_sub]
  exact (mem_cyclicRelSubmodule_iff ℚ ℚ).2 ⟨_, rfl⟩

/-- Explicit evaluation of Connes' periodicity map on the fundamental cyclic `2`-cycle of `ℚ`:
`S_0([1 ⊗ 1 ⊗ 1]) = (2⁻¹ : ℚ) • [1]` in `HC_0(ℚ)`. -/
theorem cyclicHomology.periodicity_zero_rat_tprod_one :
    cyclicHomology.periodicity ℚ ℚ 0
        (cyclicHomology.mk
          ⟨Submodule.Quotient.mk (tprod ℚ (fun _ : Fin 3 ↦ (1 : ℚ))),
            tprod_one_mem_cyclicCycles_two⟩) =
      (2⁻¹ : ℚ) • cyclicHomology.mk
        ⟨Submodule.Quotient.mk (tprod ℚ (fun _ : Fin 1 ↦ (1 : ℚ))),
          by rw [cyclicCycles_zero]; exact Submodule.mem_top⟩ := by
  rw [cyclicHomology.periodicity_mk_of_eq_one_sub ℚ ℚ _ _
    tprod_one_mem_cyclicCycles_two hochschildBoundary_one_tprod_one_rat_eq_one_sub,
    ← cyclicHomology.mk_smul]
  apply congrArg cyclicHomology.mk
  apply Subtype.ext
  have hb0 : barBoundary ℚ ℚ 0 (tprod ℚ (fun _ : Fin 2 ↦ (1 : ℚ))) =
      tprod ℚ (fun _ : Fin 1 ↦ (1 : ℚ)) := by
    rw [barBoundary_tprod, Fin.sum_univ_one]
    have hf0 : hochschildFace (0 : Fin 1).castSucc (fun _ : Fin 2 ↦ (1 : ℚ)) =
        fun _ : Fin 1 ↦ (1 : ℚ) := by
      ext i
      fin_cases i
      rw [hochschildFace_castSucc]
      simp [Fin.contractNth]
    rw [hf0]
    simp only [Fin.val_zero, pow_zero, one_smul]
  change (Submodule.Quotient.mk
      (algebraMap ℚ ℚ ((0 + 1 : ℚ)⁻¹) •
        barBoundary ℚ ℚ 0 ((2⁻¹ : ℚ) • tprod ℚ (fun _ : Fin 2 ↦ (1 : ℚ)))) :
      cyclicChains ℚ ℚ 0) =
    (2⁻¹ : ℚ) • Submodule.Quotient.mk (tprod ℚ (fun _ : Fin 1 ↦ (1 : ℚ)))
  rw [map_smul, hb0, ← Submodule.Quotient.mk_smul]
  congr 1
  simp only [Algebra.algebraMap_self, RingHom.id_apply, zero_add, inv_one, one_smul]

/-- The image `S_0([1 ⊗ 1 ⊗ 1]) = (2⁻¹ : ℚ) • [1]` is nonzero in `HC_0(ℚ)`. -/
theorem cyclicHomology.periodicity_zero_rat_tprod_one_ne_zero :
    cyclicHomology.periodicity ℚ ℚ 0
        (cyclicHomology.mk
          ⟨Submodule.Quotient.mk (tprod ℚ (fun _ : Fin 3 ↦ (1 : ℚ))),
            tprod_one_mem_cyclicCycles_two⟩) ≠ 0 := by
  rw [cyclicHomology.periodicity_zero_rat_tprod_one, ← cyclicHomology.mk_smul, ne_eq,
    cyclicHomology.mk_eq_zero_iff]
  rintro ⟨q, hq⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule ℚ ℚ 1) q
  have hq' : hochschildBoundary ℚ ℚ 0 y = (2⁻¹ : ℚ) • tprod ℚ (fun _ : Fin 1 ↦ (1 : ℚ)) := by
    change cyclicBoundary ℚ ℚ 0 (Submodule.Quotient.mk y) =
      (2⁻¹ : ℚ) • Submodule.Quotient.mk (tprod ℚ (fun _ : Fin 1 ↦ (1 : ℚ))) at hq
    rw [cyclicBoundary_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      cyclicRelSubmodule_zero, Submodule.mem_bot, sub_eq_zero] at hq
    exact hq
  have hb0_zero : hochschildBoundary ℚ ℚ 0 y = 0 := by
    refine PiTensorProduct.induction_on y ?_ (fun x₁ x₂ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    intro r a
    rw [map_smul, hochschildBoundary_tprod, Fin.sum_univ_two]
    have hf : hochschildFace (0 : Fin 2) a = hochschildFace (1 : Fin 2) a := by
      ext i
      fin_cases i
      have h0 : hochschildFace (0 : Fin 2) a 0 = a 0 * a 1 := by
        rw [← Fin.castSucc_zero, hochschildFace_castSucc]
        simp [Fin.contractNth]
      have h1 : hochschildFace (1 : Fin 2) a 0 = a 1 * a 0 := by
        change hochschildFace (Fin.last 1) a 0 = _
        rw [hochschildFace_last]
        simp
      change hochschildFace (0 : Fin 2) a 0 = hochschildFace (1 : Fin 2) a 0
      rw [h0, h1, mul_comm]
    simp only [hf, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      add_neg_cancel, smul_zero]
  rw [hb0_zero] at hq'
  have heval := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) hq'
  simp only [map_zero, map_smul, PiTensorProduct.subsingletonEquiv_apply_tprod, smul_eq_mul,
    mul_one] at heval
  norm_num at heval

/-- Concrete nontriviality witness: on `ℚ`, Connes' periodicity map `S_0 : HC_2(ℚ) → HC_0(ℚ)` is
nonzero. -/
theorem cyclicHomology.periodicity_zero_rat_ne_zero :
    cyclicHomology.periodicity ℚ ℚ 0 ≠ 0 := by
  intro hzero
  exact cyclicHomology.periodicity_zero_rat_tprod_one_ne_zero (by rw [hzero, LinearMap.zero_apply])

end Witness

end TauCeti
