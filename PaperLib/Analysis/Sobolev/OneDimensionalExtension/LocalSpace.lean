/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.OneDimensionalExtension.Gluing

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local Whole-Line Sobolev Spaces in One Dimension

This module formalizes local whole-line Sobolev spaces `W^{k,p}_loc(ℝ)` over `TauCeti.Wkp`,
canonical global `C^{k-1}` representatives on `ℝ`, piecewise `C^k` membership criteria, and
explicit positive and negative witnesses.

## Main declarations

* **Local whole-line spaces & weak derivatives:** `OneDimensionalSobolev.MemWkpLoc`
  (`memWkpLoc_def`, `memWkpLoc_iff`, `memWkpLoc_congr_ae`, `memWkpLoc_of_wkp_top`,
  `memWkpLoc_mono`, `MemWkpLoc.mono_order`, `MemWkpLoc.mono_exponent`, `MemWkpLoc.zero`,
  `MemWkpLoc.add`, `MemWkpLoc.neg`, `MemWkpLoc.sub`, `MemWkpLoc.smul`, `MemWkpLoc.const`,
  `memWkpLoc_of_contDiff`), and `OneDimensionalSobolev.weakDerivLoc` (`weakDerivLoc_of_not_mem`,
  `weakDerivLoc_of_gt`, `weakDerivLoc_ae_eq_partialIter`, `weakDerivLoc_zero_ae`,
  `measurable_weakDerivLoc`, `memLp_weakDerivLoc_Ioo`, `hasWeakLineDerivOn_weakDerivLoc`,
  `memWkpLoc_iff_exists_hasWeakLineDerivOn`, `weakDerivLoc_add_ae`, `weakDerivLoc_smul_ae`,
  `weakDerivLoc_of_contDiff`, `exists_contDiff_representative_of_memWkpLoc`,
  `memWkpLoc_of_piecewise_contDiff`).
* **Active witnesses:** `OneDimensionalSobolev.exists_wkp_quadSpline_Ioo`,
  `OneDimensionalSobolev.memWkpLoc_quadSpline`, `OneDimensionalSobolev.exists_wkp_one_ramp_Ioo`,
  `OneDimensionalSobolev.not_exists_wkp_ramp_Ioo`, `OneDimensionalSobolev.not_memWkpLoc_ramp`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace OneDimensionalSobolev

/-! ### Section 3: Local whole-line Sobolev spaces `W^{k,p}_loc(ℝ)` -/

section MemWkpLoc

/-- **Local whole-line Sobolev space `W^{k,p}_loc(ℝ)`.** A function `u : ℝ → ℝ` belongs to
`MemWkpLoc k p u` if on every bounded open interval `(a, b)` with `a < b`, `u` agrees almost
everywhere with the value component of an element of `W^{k,p}(a, b)`. -/
def MemWkpLoc (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b →
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k,
      (Wkp.value k w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u

/-- Definitional formula for `OneDimensionalSobolev.MemWkpLoc`. -/
theorem memWkpLoc_def (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : ℝ → ℝ) :
    MemWkpLoc k p u ↔
      ∀ a b : ℝ, a < b →
        ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k,
          (Wkp.value k w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u :=
  Iff.rfl

/-- `MemWkpLoc k p u` is equivalent to `W^{k,p}(-R, R)` representability on all symmetric
intervals `(-R, R)` (`0 < R`). -/
theorem memWkpLoc_iff {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ} :
    MemWkpLoc k p u ↔
      ∀ R : ℝ, 0 < R →
        ∃ w : Wkp volume ⟨Ioo (-R) R, isOpen_Ioo⟩ p k,
          (Wkp.value k w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-R) R)] u := by
  constructor
  · intro hu R hR; exact hu (-R) R (by linarith)
  · intro hu a b _
    set R := max |a| |b| + 1
    obtain ⟨w, hw⟩ := hu R (by positivity)
    have hsub : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo (-R) R, isOpen_Ioo⟩ :=
      Ioo_subset_Ioo (by linarith [neg_abs_le a, le_max_left |a| |b|])
        (by linarith [le_abs_self b, le_max_right |a| |b|])
    exact ⟨Wkp.restrictL hsub k w,
      (Wkp.value_restrictL_ae hsub k w).trans (ae_restrict_of_ae_restrict_of_subset hsub hw)⟩

/-- Almost-everywhere equal functions on `ℝ` have the same `MemWkpLoc` membership. -/
theorem memWkpLoc_congr_ae {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ℝ → ℝ}
    (huv : u =ᵐ[volume] v) : MemWkpLoc k p u ↔ MemWkpLoc k p v := by
  constructor
  · intro hu a b hab; obtain ⟨w, hw⟩ := hu a b hab; exact ⟨w, hw.trans (ae_restrict_of_ae huv)⟩
  · intro hv a b hab; obtain ⟨w, hw⟩ := hv a b hab; exact ⟨w, hw.trans (ae_restrict_of_ae huv.symm)⟩

/-- If `u` belongs to `MemWkpLoc k p` and `u =ᵐ[volume] v`, then `v` belongs to `MemWkpLoc k p`. -/
theorem MemWkpLoc.congr_ae {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ℝ → ℝ}
    (hu : MemWkpLoc k p u) (huv : u =ᵐ[volume] v) : MemWkpLoc k p v :=
  (memWkpLoc_congr_ae huv).1 hu

/-- Every global Sobolev function `u ∈ W^{k,p}(ℝ)` lies in `W^{k,p}_loc(ℝ)`. -/
theorem memWkpLoc_of_wkp_top {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp volume ⊤ p k) :
    MemWkpLoc k p (Wkp.value k u) := fun a b _ ↦
  ⟨Wkp.restrictL (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) k u,
    Wkp.value_restrictL_ae le_top k u⟩

/-- A function agreeing almost everywhere with `value k u` for `u ∈ W^{k,p}(ℝ)` lies in
`W^{k,p}_loc(ℝ)`. -/
theorem memWkpLoc_of_value_ae_eq_wkp_top {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume ⊤ p k) {f : ℝ → ℝ} (hf : (Wkp.value k u : ℝ → ℝ) =ᵐ[volume] f) :
    MemWkpLoc k p f :=
  (memWkpLoc_of_wkp_top u).congr_ae hf

/-- Decreasing the Sobolev order preserves `MemWkpLoc`. -/
theorem MemWkpLoc.mono_order {m k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hmk : m ≤ k)
    {u : ℝ → ℝ} (hu : MemWkpLoc k p u) : MemWkpLoc m p u := fun a b hab ↦ by
  obtain ⟨w, hw⟩ := hu a b hab
  obtain ⟨v, hv⟩ := exists_lowerOrder_of_le hmk w
  have hv0 := hv 0 (Nat.zero_le m)
  rw [partialIter_zero, partialIter_zero] at hv0
  exact ⟨v, hv0 ▸ hw⟩

/-- Decreasing the integrability exponent (`1 ≤ q ≤ p`) preserves `MemWkpLoc`. -/
theorem MemWkpLoc.mono_exponent {k : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) {u : ℝ → ℝ} (hu : MemWkpLoc k p u) : MemWkpLoc k q u := fun a b hab ↦ by
  obtain ⟨w, hw⟩ := hu a b hab
  obtain ⟨v, hv⟩ := exists_ofExponentLE_interval hqp k w
  have hv0 := hv 0 (Nat.zero_le k)
  rw [partialIter_zero, partialIter_zero] at hv0
  exact ⟨v, hv0.trans hw⟩

/-- Decreasing both the Sobolev order and the integrability exponent preserves `MemWkpLoc`. -/
theorem memWkpLoc_mono {m k : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hmk : m ≤ k) (hqp : q ≤ p) {u : ℝ → ℝ} (hu : MemWkpLoc k p u) : MemWkpLoc m q u :=
  (hu.mono_order hmk).mono_exponent hqp

/-- The zero function belongs to `MemWkpLoc k p`. -/
@[simp]
theorem MemWkpLoc.zero (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : MemWkpLoc k p (0 : ℝ → ℝ) :=
  fun _ _ _ ↦ ⟨0, by rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ p _⟩

/-- Addition preserves `MemWkpLoc`. -/
theorem MemWkpLoc.add {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ℝ → ℝ}
    (hu : MemWkpLoc k p u) (hv : MemWkpLoc k p v) : MemWkpLoc k p (u + v) := fun a b hab ↦ by
  obtain ⟨wu, hwu⟩ := hu a b hab; obtain ⟨wv, hwv⟩ := hv a b hab
  refine ⟨wu + wv, ?_⟩; rw [Wkp.value_add]
  filter_upwards [Lp.coeFn_add (Wkp.value k wu) (Wkp.value k wv), hwu, hwv] with x hx h1 h2
  rw [hx, Pi.add_apply, Pi.add_apply, h1, h2]

/-- Negation preserves `MemWkpLoc`. -/
theorem MemWkpLoc.neg {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) : MemWkpLoc k p (-u) := fun a b hab ↦ by
  obtain ⟨wu, hwu⟩ := hu a b hab
  refine ⟨-wu, ?_⟩; rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
  filter_upwards [Lp.coeFn_neg (Wkp.value k wu), hwu] with x hx h1
  rw [hx, Pi.neg_apply, Pi.neg_apply, h1]

/-- Subtraction preserves `MemWkpLoc`. -/
theorem MemWkpLoc.sub {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ℝ → ℝ}
    (hu : MemWkpLoc k p u) (hv : MemWkpLoc k p v) : MemWkpLoc k p (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Real scalar multiplication preserves `MemWkpLoc`. -/
theorem MemWkpLoc.smul {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ) {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) : MemWkpLoc k p (c • u) := fun a b hab ↦ by
  obtain ⟨wu, hwu⟩ := hu a b hab
  refine ⟨c • wu, ?_⟩
  rw [Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul c (Wkp.value k wu), hwu] with x hx h1
  rw [hx, Pi.smul_apply, Pi.smul_apply, h1]

private abbrev symmIoo (n : ℕ) : Set ℝ := Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)

private theorem symmIoo_lt (n : ℕ) : -((n : ℝ) + 1) < (n : ℝ) + 1 := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

private theorem mem_symmIoo_floor_abs (x : ℝ) : x ∈ symmIoo (Nat.floor |x|) :=
  ⟨by linarith [neg_abs_le x, Nat.lt_floor_add_one |x|],
   by linarith [le_abs_self x, Nat.lt_floor_add_one |x|]⟩

private theorem floor_abs_le_of_mem_symmIoo {x : ℝ} {m : ℕ} (hx : x ∈ symmIoo m) :
    Nat.floor |x| ≤ m := by
  have habs : |x| < (m : ℝ) + 1 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt (abs_nonneg x)).2 (by exact_mod_cast habs))

private theorem ae_eq_of_forall_symmIoo {f g : ℝ → ℝ}
    (h : ∀ n : ℕ, f =ᵐ[volume.restrict (symmIoo n)] g) : f =ᵐ[volume] g := by
  have hU : (⋃ n, symmIoo n) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨Nat.floor |x|, mem_symmIoo_floor_abs x⟩
  have hae := (ae_restrict_iUnion_iff symmIoo (fun x ↦ f x = g x)).2 h
  rwa [hU, Measure.restrict_univ] at hae

private noncomputable def symmIntervalWkp {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) (n : ℕ) : Wkp volume ⟨symmIoo n, isOpen_Ioo⟩ p k :=
  (hu (-((n : ℝ) + 1)) ((n : ℝ) + 1) (symmIoo_lt n)).choose

private theorem value_symmIntervalWkp_ae {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) (n : ℕ) :
    (Wkp.value k (symmIntervalWkp hu n) : ℝ → ℝ) =ᵐ[volume.restrict (symmIoo n)] u :=
  (hu (-((n : ℝ) + 1)) ((n : ℝ) + 1) (symmIoo_lt n)).choose_spec

/-- Global `j`-th weak derivative `u^(j) : ℝ → ℝ` of a function `u ∈ W^{k,p}_loc(ℝ)` for `j ≤ k`,
constructed by patching the unique local Sobolev representatives on `(- (n + 1), n + 1)`. Outside
`MemWkpLoc k p u` or for `k < j`, it takes the default value `0`. -/
def weakDerivLoc (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) (u : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact fun x ↦ if h : MemWkpLoc k p u ∧ j ≤ k then
    (partialIter k j h.2 (symmIntervalWkp h.1 (Nat.floor |x|)) : ℝ → ℝ) x
  else 0

/-- Outside `MemWkpLoc k p u`, `weakDerivLoc k p j u` takes the default value `0`. -/
theorem weakDerivLoc_of_not_mem (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) {u : ℝ → ℝ}
    (hu : ¬ MemWkpLoc k p u) : weakDerivLoc k p j u = 0 := by
  ext x; dsimp only [weakDerivLoc]; exact dite_eq_right fun h ↦ absurd h.1 hu

/-- For derivative orders `k < j`, `weakDerivLoc k p j u` takes the default value `0`. -/
theorem weakDerivLoc_of_gt (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {j : ℕ} (hj : k < j)
    (u : ℝ → ℝ) : weakDerivLoc k p j u = 0 := by
  ext x; dsimp only [weakDerivLoc]; exact dite_eq_right fun h ↦ absurd h.2 hj.not_ge

private theorem weakDerivLoc_ae_eq_symmInterval {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℝ → ℝ} (hu : MemWkpLoc k p u) {j : ℕ} (hj : j ≤ k) (m : ℕ) :
    weakDerivLoc k p j u =ᵐ[volume.restrict (symmIoo m)]
      partialIter k j hj (symmIntervalWkp hu m) := by
  let Im : Opens ℝ := ⟨symmIoo m, isOpen_Ioo⟩
  have hagree : ∀ n ≤ m, ∀ᵐ x ∂volume.restrict (Im : Set ℝ), x ∈ symmIoo n →
      (partialIter k j hj (symmIntervalWkp hu n) : ℝ → ℝ) x =
        (partialIter k j hj (symmIntervalWkp hu m) : ℝ → ℝ) x := fun n hnm ↦ by
    let In : Opens ℝ := ⟨symmIoo n, isOpen_Ioo⟩
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hsub : In ≤ Im := Ioo_subset_Ioo (by linarith) (by linarith)
    have hres : Wkp.restrictL hsub k (symmIntervalWkp hu m) = symmIntervalWkp hu n :=
      Wkp.restrictL_eq_of_value_ae_eq hsub k (Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset hsub (value_symmIntervalWkp_ae hu m))
        (value_symmIntervalWkp_ae hu n).symm)
    have hpi : (partialIter k j hj (symmIntervalWkp hu n) : ℝ → ℝ) =ᵐ[volume.restrict In]
        partialIter k j hj (symmIntervalWkp hu m) := by
      rw [← hres]; exact partialIter_restrictL_ae hsub k j hj (symmIntervalWkp hu m)
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hpi)]
      with x hx hxIn using hx hxIn
  have hall := (Filter.eventually_all_finset (Finset.range (m + 1))).2 fun n hn ↦
    hagree n (Finset.mem_range_succ_iff.mp hn)
  filter_upwards [hall, ae_restrict_mem measurableSet_Ioo] with x hx hxIm
  have hval : weakDerivLoc k p j u x =
      (partialIter k j hj (symmIntervalWkp hu (Nat.floor |x|)) : ℝ → ℝ) x := by
    dsimp only [weakDerivLoc]; exact dite_eq_left ⟨hu, hj⟩
  rw [hval]
  exact hx (Nat.floor |x|) (Finset.mem_range_succ_iff.mpr (floor_abs_le_of_mem_symmIoo hxIm))
    (mem_symmIoo_floor_abs x)

/-- On every bounded open interval `(a, b)`, `weakDerivLoc k p j u` agrees almost everywhere with
`partialIter k j hj w` for any local representative `w ∈ W^{k,p}(a, b)` of `u`. -/
theorem weakDerivLoc_ae_eq_partialIter {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) {j : ℕ} (hj : j ≤ k) {a b : ℝ} (_hab : a < b)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k)
    (hw : (Wkp.value k w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u) :
    weakDerivLoc k p j u =ᵐ[volume.restrict (Ioo a b)] partialIter k j hj w := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max |a| |b|)
  let Im : Opens ℝ := ⟨symmIoo m, isOpen_Ioo⟩; let Iab : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hsub : Iab ≤ Im := Ioo_subset_Ioo (by linarith [neg_abs_le a, le_max_left |a| |b|])
    (by linarith [le_abs_self b, le_max_right |a| |b|])
  have hres : Wkp.restrictL hsub k (symmIntervalWkp hu m) = w :=
    Wkp.restrictL_eq_of_value_ae_eq hsub k (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hsub (value_symmIntervalWkp_ae hu m)) hw.symm)
  have h2 : (partialIter k j hj (symmIntervalWkp hu m) : ℝ → ℝ) =ᵐ[volume.restrict Iab]
      partialIter k j hj w := by
    rw [← hres]; exact (partialIter_restrictL_ae hsub k j hj (symmIntervalWkp hu m)).symm
  exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub
    (weakDerivLoc_ae_eq_symmInterval hu hj m)) h2

/-- The order-`0` local weak derivative `weakDerivLoc k p 0 u` agrees almost everywhere on `ℝ`
with `u`. -/
theorem weakDerivLoc_zero_ae {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) : weakDerivLoc k p 0 u =ᵐ[volume] u :=
  ae_eq_of_forall_symmIoo fun n ↦
    (weakDerivLoc_ae_eq_symmInterval hu (Nat.zero_le k) n).trans <| by
      rw [partialIter_zero]; exact value_symmIntervalWkp_ae hu n

/-- Every `weakDerivLoc k p j u` is Borel measurable on `ℝ`. -/
theorem measurable_weakDerivLoc (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) (u : ℝ → ℝ) :
    Measurable (weakDerivLoc k p j u) := by
  by_cases h : MemWkpLoc k p u ∧ j ≤ k
  · have hfn : weakDerivLoc k p j u =
        fun x ↦ (partialIter k j h.2 (symmIntervalWkp h.1 (Nat.floor |x|)) : ℝ → ℝ) x := by
      ext x; dsimp only [weakDerivLoc]; exact dite_eq_left h
    rw [hfn]; intro s hs
    have hpre : (fun x : ℝ ↦ (partialIter k j h.2 (symmIntervalWkp h.1 (Nat.floor |x|)) :
        ℝ → ℝ) x) ⁻¹' s = ⋃ n : ℕ, (abs ⁻¹' Ici (n : ℝ) ∩ abs ⁻¹' Iio ((n : ℝ) + 1) ∩
          (partialIter k j h.2 (symmIntervalWkp h.1 n) : ℝ → ℝ) ⁻¹' s) := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_Ici, mem_Iio]; constructor
      · exact fun hx ↦
          ⟨Nat.floor |x|, ⟨⟨Nat.floor_le (abs_nonneg x), Nat.lt_floor_add_one |x|⟩, hx⟩⟩
      · rintro ⟨n, ⟨⟨hle, hlt⟩, hx⟩⟩
        rwa [show Nat.floor |x| = n from (Nat.floor_eq_iff (abs_nonneg x)).2 ⟨hle, hlt⟩]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦ ((continuous_abs.measurable measurableSet_Ici).inter
      (continuous_abs.measurable measurableSet_Iio)).inter ((Lp.stronglyMeasurable _).measurable hs)
  · have hfn : weakDerivLoc k p j u = 0 := by
      ext x; dsimp only [weakDerivLoc]; exact dite_eq_right h
    rw [hfn]; exact measurable_zero

/-- For `u ∈ W^{k,p}_loc(ℝ)` and `j ≤ k`, `weakDerivLoc k p j u` belongs to `L^p(a, b)` on every
bounded interval `(a, b)`. -/
theorem memLp_weakDerivLoc_Ioo {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) {j : ℕ} (hj : j ≤ k) {a b : ℝ} (hab : a < b) :
    MemLp (weakDerivLoc k p j u) p (volume.restrict (Ioo a b)) := by
  obtain ⟨w, hw⟩ := hu a b hab
  exact (Lp.memLp (partialIter k j hj w)).ae_eq (weakDerivLoc_ae_eq_partialIter hu hj hab w hw).symm

/-- On every bounded open interval `(a, b)`, `weakDerivLoc k p (j + 1) u` is the weak derivative of
`weakDerivLoc k p j u` along `1` for `j < k`. -/
theorem hasWeakLineDerivOn_weakDerivLoc_Ioo {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) {j : ℕ} (hj : j < k) (a b : ℝ) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (weakDerivLoc k p j u) (weakDerivLoc k p (j + 1) u) 1 := by
  rcases le_or_gt b a with hba | hab
  · have h0 : volume.restrict (Ioo a b) = 0 := by simp [Ioo_eq_empty_of_le hba]
    exact (hasWeakLineDerivOn_zero.congr_ae (by simp [h0, EventuallyEq])).congr_ae_deriv
      (by simp [h0, EventuallyEq])
  · obtain ⟨w, hw⟩ := hu a b hab
    exact ((hasWeakLineDerivOn_partialIter k j hj w).congr_ae
      (weakDerivLoc_ae_eq_partialIter hu hj.le hab w hw).symm).congr_ae_deriv
      (weakDerivLoc_ae_eq_partialIter hu hj hab w hw).symm

/-- Globally on `ℝ`, `weakDerivLoc k p (j + 1) u` is the weak derivative of
`weakDerivLoc k p j u` along `1` for every `j < k`. -/
theorem hasWeakLineDerivOn_weakDerivLoc {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) {j : ℕ} (hj : j < k) :
    HasWeakLineDerivOn volume ⊤ (weakDerivLoc k p j u) (weakDerivLoc k p (j + 1) u) 1 := by
  let V : ℕ → Opens ℝ := fun n ↦ ⟨symmIoo n, isOpen_Ioo⟩
  have hcov : (⨆ n, V n) = ⊤ := by
    apply SetLike.coe_injective; ext x
    simp only [Opens.coe_iSup, Opens.coe_top, mem_iUnion, mem_univ, iff_true]
    exact ⟨Nat.floor |x|, mem_symmIoo_floor_abs x⟩
  rw [← hcov]
  exact (hasWeakLineDerivOn_iSup_iff V).2 fun n ↦
    hasWeakLineDerivOn_weakDerivLoc_Ioo hu hj (-((n : ℝ) + 1)) ((n : ℝ) + 1)

/-- Characterization of `MemWkpLoc k p u` by existence of a global chain of functions locally in
`L^p` with successive global weak derivatives on `ℝ`. -/
theorem memWkpLoc_iff_exists_hasWeakLineDerivOn {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ} :
    MemWkpLoc k p u ↔ ∃ g : Fin (k + 1) → ℝ → ℝ, g 0 =ᵐ[volume] u ∧
      (∀ j : Fin (k + 1), ∀ a b : ℝ, a < b → MemLp (g j) p (volume.restrict (Ioo a b))) ∧
      (∀ j : Fin k, HasWeakLineDerivOn volume ⊤ (g j.castSucc) (g j.succ) 1) := by
  constructor
  · exact fun hu ↦ ⟨fun j ↦ weakDerivLoc k p j.1 u, weakDerivLoc_zero_ae hu,
      fun j a b hab ↦ memLp_weakDerivLoc_Ioo hu (Nat.lt_succ_iff.mp j.2) hab,
      fun j ↦ hasWeakLineDerivOn_weakDerivLoc hu j.2⟩
  · rintro ⟨g, hg0, hglp, hgd⟩ a b hab
    obtain ⟨w, hw, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin (mu := volume)
      (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) k g (fun j ↦ hglp j a b hab)
      (fun j ↦ (hgd j).mono le_top)
    have hw0 : (partialIter k 0 (Nat.zero_le k) w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g 0 :=
      hw 0
    rw [partialIter_zero] at hw0; exact ⟨w, hw0.trans (ae_restrict_of_ae hg0)⟩

/-- If `u, v ∈ MemWkpLoc k p`, then `weakDerivLoc k p j (u + v) =ᵐ weakDerivLoc k p j u +
weakDerivLoc k p j v`. -/
theorem weakDerivLoc_add_ae {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ℝ → ℝ}
    (hu : MemWkpLoc k p u) (hv : MemWkpLoc k p v) {j : ℕ} (hj : j ≤ k) :
    weakDerivLoc k p j (u + v) =ᵐ[volume] weakDerivLoc k p j u + weakDerivLoc k p j v := by
  refine ae_eq_of_forall_symmIoo fun n ↦ ?_
  have hpos := symmIoo_lt n
  obtain ⟨wu, hwu⟩ := hu (-((n : ℝ) + 1)) ((n : ℝ) + 1) hpos
  obtain ⟨wv, hwv⟩ := hv (-((n : ℝ) + 1)) ((n : ℝ) + 1) hpos
  have hwsum : (Wkp.value k (wu + wv) : ℝ → ℝ) =ᵐ[volume.restrict (symmIoo n)] u + v := by
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add (Wkp.value k wu) (Wkp.value k wv), hwu, hwv] with x hx h1 h2
    rw [hx, Pi.add_apply, Pi.add_apply, h1, h2]
  filter_upwards [weakDerivLoc_ae_eq_partialIter (hu.add hv) hj hpos (wu + wv) hwsum,
    weakDerivLoc_ae_eq_partialIter hu hj hpos wu hwu,
    weakDerivLoc_ae_eq_partialIter hv hj hpos wv hwv,
    Lp.coeFn_add (partialIter k j hj wu) (partialIter k j hj wv)] with x h1 h2 h3 hadd
  rw [h1, partialIter_add, hadd, Pi.add_apply, Pi.add_apply, h2, h3]

/-- If `u ∈ MemWkpLoc k p` and `c : ℝ`, then `weakDerivLoc k p j (c • u) =ᵐ c •
weakDerivLoc k p j u`. -/
theorem weakDerivLoc_smul_ae {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ) {u : ℝ → ℝ}
    (hu : MemWkpLoc k p u) {j : ℕ} (hj : j ≤ k) :
    weakDerivLoc k p j (c • u) =ᵐ[volume] c • weakDerivLoc k p j u := by
  refine ae_eq_of_forall_symmIoo fun n ↦ ?_
  have hpos := symmIoo_lt n
  obtain ⟨wu, hwu⟩ := hu (-((n : ℝ) + 1)) ((n : ℝ) + 1) hpos
  have hwsmul : (Wkp.value k (c • wu) : ℝ → ℝ) =ᵐ[volume.restrict (symmIoo n)] c • u := by
    rw [Wkp.value_smul]; filter_upwards [Lp.coeFn_smul c (Wkp.value k wu), hwu] with x hx h1
    rw [hx, Pi.smul_apply, Pi.smul_apply, h1]
  filter_upwards [weakDerivLoc_ae_eq_partialIter (hu.smul c) hj hpos (c • wu) hwsmul,
    weakDerivLoc_ae_eq_partialIter hu hj hpos wu hwu,
    Lp.coeFn_smul c (partialIter k j hj wu)] with x h1 h2 hsm
  rw [h1, partialIter_smul, hsm, Pi.smul_apply, Pi.smul_apply, h2]

/-- **Global `C^{k-1}` representative of a function in `W^{k,p}_loc(ℝ)` (`k ≥ 1`).** Every
`u ∈ W^{k,p}_loc(ℝ)` agrees almost everywhere on `ℝ` with a function `g ∈ C^{k-1}(ℝ)` whose
classical derivatives `iteratedDeriv j g` (`0 ≤ j < k`) match `weakDerivLoc k p j u` almost
everywhere on `ℝ`, and whose top classical derivative `iteratedDeriv (k - 1) g` has global weak
derivative `weakDerivLoc k p k u`. -/
theorem exists_contDiff_representative_of_memWkpLoc {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : ℝ → ℝ} (hu : MemWkpLoc k p u) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (k - 1 : ℕ) g ∧ g =ᵐ[volume] u ∧
      (∀ j : ℕ, j < k → iteratedDeriv j g =ᵐ[volume] weakDerivLoc k p j u) ∧
      HasWeakLineDerivOn volume ⊤ (iteratedDeriv (k - 1) g) (weakDerivLoc k p k u) 1 := by
  let gLoc : ℕ → ℝ → ℝ := fun n ↦ contDiffRepresentative (symmIoo_lt n) hk (symmIntervalWkp hu n)
  have hgLoc_eq : ∀ {n m : ℕ}, n ≤ m → EqOn (gLoc n) (gLoc m) (symmIoo n) := fun {n m} hnm ↦ by
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hsub : symmIoo n ⊆ symmIoo m := Ioo_subset_Ioo (by linarith) (by linarith)
    have hae : ∀ l, gLoc l =ᵐ[volume.restrict (symmIoo l)] u := fun l ↦ by
      have h0 := iteratedDeriv_contDiffRepresentative_ae (symmIoo_lt l) hk
        (symmIntervalWkp hu l) 0 hk
      rw [iteratedDeriv_zero, partialIter_zero] at h0
      exact h0.trans (value_symmIntervalWkp_ae hu l)
    exact Measure.eqOn_open_of_ae_eq (Filter.EventuallyEq.trans (hae n)
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub (hae m)))) isOpen_Ioo
      (contDiff_contDiffRepresentative _ hk _).continuous.continuousOn
      (contDiff_contDiffRepresentative _ hk _).continuous.continuousOn
  let g : ℝ → ℝ := fun x ↦ gLoc (Nat.floor |x|) x
  have hg_ev : ∀ (m : ℕ) {x : ℝ}, x ∈ symmIoo m → g =ᶠ[𝓝 x] gLoc m := fun m x hx ↦
    eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      hgLoc_eq (floor_abs_le_of_mem_symmIoo hy) (mem_symmIoo_floor_abs y)
  have hgCD : ContDiff ℝ (k - 1 : ℕ) g := contDiff_iff_contDiffAt.2 fun x ↦
    (contDiff_contDiffRepresentative _ hk (symmIntervalWkp hu (Nat.floor |x|))).contDiffAt
      |>.congr_of_eventuallyEq (hg_ev (Nat.floor |x|) (mem_symmIoo_floor_abs x))
  have hgIter : ∀ (j : ℕ), j < k → iteratedDeriv j g =ᵐ[volume] weakDerivLoc k p j u := by
    intro j hj; refine ae_eq_of_forall_symmIoo fun m ↦ ?_
    have hae1 : iteratedDeriv j g =ᵐ[volume.restrict (symmIoo m)] iteratedDeriv j (gLoc m) :=
      (ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ Filter.EventuallyEq.iteratedDeriv_eq j (hg_ev m hx))
    exact hae1.trans ((iteratedDeriv_contDiffRepresentative_ae (symmIoo_lt m) hk
      (symmIntervalWkp hu m) j hj).trans (weakDerivLoc_ae_eq_symmInterval hu hj.le m).symm)
  have hgu : g =ᵐ[volume] u := by
    have h0 := hgIter 0 hk; rw [iteratedDeriv_zero] at h0; exact h0.trans (weakDerivLoc_zero_ae hu)
  have htop : HasWeakLineDerivOn volume ⊤ (iteratedDeriv (k - 1) g) (weakDerivLoc k p k u) 1 := by
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    have hweak := hasWeakLineDerivOn_weakDerivLoc hu (show k - 1 < k by omega)
    rw [hk1] at hweak; exact hweak.congr_ae (ae_restrict_of_ae (hgIter (k - 1) (by omega)).symm)
  exact ⟨g, hgCD, hgu, hgIter, htop⟩

private theorem continuous_iteratedDeriv_of_piecewise {k M : ℕ} (t : Fin M → ℝ) {u : ℝ → ℝ}
    (hcd : ContDiffOn ℝ k u (Set.range t)ᶜ)
    (hcont : ∀ (j : ℕ), j < k → ∀ i : Fin M, ContinuousAt (iteratedDeriv j u) (t i))
    {j : ℕ} (hj : j < k) : Continuous (iteratedDeriv j u) :=
  continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hx : x ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hx; exact hcont j hj i
    · have hopen : IsOpen (Set.range t)ᶜ := (Set.finite_range t).isClosed.isOpen_compl
      exact ((hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hj.le)
        hopen.uniqueDiffOn).congr fun y hy ↦ (iteratedDerivWithin_of_isOpen hopen hy).symm)
        |>.continuousAt (hopen.mem_nhds hx)

private theorem locallyIntegrableOn_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {Omega : Opens ℝ}
    {f : ℝ → ℝ} (hf : MemLp f p (volume.restrict Omega)) :
    LocallyIntegrableOn f Omega volume :=
  (MeasureTheory.Lp.locallyIntegrableOn (hf.toLp f) Fact.out).congr hf.coeFn_toLp

private theorem hasWeakLineDerivOn_iteratedDeriv_Ioo_of_piecewise {k M : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (t : Fin M → ℝ) {u : ℝ → ℝ}
    (hcd : ContDiffOn ℝ k u (Set.range t)ᶜ)
    (hcontAll : ∀ j < k, Continuous (iteratedDeriv j u))
    (hmem : ∀ a b : ℝ, a < b → MemLp (iteratedDeriv k u) p (volume.restrict (Ioo a b)))
    {j : ℕ} (hj : j < k) {a b : ℝ} (hab : a < b) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (iteratedDeriv j u) (iteratedDeriv (j + 1) u) 1 := by
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hopen : IsOpen (Set.range t)ᶜ := (Set.finite_range t).isClosed.isOpen_compl
  have hloc1 : LocallyIntegrableOn (iteratedDeriv j u) I volume :=
    (hcontAll j hj).continuousOn.locallyIntegrableOn isOpen_Ioo.measurableSet
  have hloc2 : LocallyIntegrableOn (iteratedDeriv (j + 1) u) I volume := by
    rcases lt_or_eq_of_le (Nat.add_one_le_iff.2 hj) with hjlt | hjeq
    · exact (hcontAll (j + 1) hjlt).continuousOn.locallyIntegrableOn isOpen_Ioo.measurableSet
    · rw [hjeq]; exact locallyIntegrableOn_of_memLp (hmem a b hab)
  have hdiffCompl : HasWeakLineDerivOn volume
      (I ⊓ ⟨((Finset.univ.image t : Finset ℝ) : Set ℝ)ᶜ,
        (Finset.univ.image t).finite_toSet.isClosed.isOpen_compl⟩)
      (iteratedDeriv j u) (iteratedDeriv (j + 1) u) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt (hloc1.mono_set inf_le_left)
      (hloc2.mono_set inf_le_left) fun x hx ↦ ?_
    have hxc : x ∈ (Set.range t)ᶜ := by simpa using hx.2
    have hdw := (hcd x hxc).differentiableWithinAt_iteratedDerivWithin (m := j)
      (by exact_mod_cast hj) (by rw [insert_eq_of_mem hxc]; exact hopen.uniqueDiffOn)
    have hdiff : DifferentiableAt ℝ (iteratedDeriv j u) x :=
      (hdw.congr_of_eventuallyEq (eventually_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds hxc))
        fun y hy ↦ (iteratedDerivWithin_of_isOpen hopen hy).symm)
        (iteratedDerivWithin_of_isOpen hopen hxc).symm).differentiableAt (hopen.mem_nhds hxc)
    have hderiv : deriv (iteratedDeriv j u) x = iteratedDeriv (j + 1) u x := by
      rw [iteratedDeriv_succ]
    rw [← hderiv]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  refine hasWeakLineDerivOn_of_compl_finset hloc1 hloc2 (Finset.univ.image t) hdiffCompl ?_
  intro c _ hcI
  refine ⟨min (c - a) (b - c), lt_min (sub_pos.2 hcI.1) (sub_pos.2 hcI.2),
    Ioo_subset_Ioo (by linarith [min_le_left (c - a) (b - c)])
      (by linarith [min_le_right (c - a) (b - c)]),
    iteratedDeriv j u, (hcontAll j hj).continuousAt, EventuallyEq.rfl⟩

/-- **Piecewise `C^k` functions with `C^{k-1}` gluing lie in `W^{k,p}_loc(ℝ)`.** If `1 ≤ k`,
`u : ℝ → ℝ` is `C^k` off `range t` (`t : Fin M → ℝ`), every derivative `iteratedDeriv j u`
(`0 ≤ j < k`) is continuous at every `t i`, and `iteratedDeriv k u` is locally `L^p` on every
bounded interval `(a, b)`, then `u ∈ W^{k,p}_loc(ℝ)` (and `weakDerivLoc k p j u =ᵐ iteratedDeriv j
u` for all `j ≤ k`). -/
theorem memWkpLoc_of_piecewise_contDiff {k M : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (t : Fin M → ℝ) {u : ℝ → ℝ}
    (hcd : ContDiffOn ℝ k u (Set.range t)ᶜ)
    (hcont : ∀ (j : ℕ), j < k → ∀ i : Fin M, ContinuousAt (iteratedDeriv j u) (t i))
    (hmem : ∀ a b : ℝ, a < b → MemLp (iteratedDeriv k u) p (volume.restrict (Ioo a b))) :
    MemWkpLoc k p u ∧ ∀ (j : ℕ), j ≤ k → weakDerivLoc k p j u =ᵐ[volume] iteratedDeriv j u := by
  have _ := hk
  have hcontAll : ∀ j < k, Continuous (iteratedDeriv j u) :=
    fun j hj ↦ continuous_iteratedDeriv_of_piecewise t hcd hcont hj
  have hMemLpAll : ∀ (j : Fin (k + 1)) (a b : ℝ), a < b →
      MemLp (iteratedDeriv j.1 u) p (volume.restrict (Ioo a b)) := fun j a b hab ↦ by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hjlt | hjeq
    · exact (hcontAll j.1 hjlt).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self p
    · rw [hjeq]; exact hmem a b hab
  have hm : MemWkpLoc k p u := fun a b hab ↦ by
    obtain ⟨w, hw, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin (mu := volume)
      (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) k (fun j ↦ iteratedDeriv j.1 u)
      (fun j ↦ hMemLpAll j a b hab)
      (fun j ↦ hasWeakLineDerivOn_iteratedDeriv_Ioo_of_piecewise t hcd hcontAll hmem j.2 hab)
    have hw0 : (partialIter k 0 (Nat.zero_le k) w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        iteratedDeriv 0 u := hw 0
    rw [partialIter_zero, iteratedDeriv_zero] at hw0; exact ⟨w, hw0⟩
  refine ⟨hm, fun j hj ↦ ae_eq_of_forall_symmIoo fun n ↦ ?_⟩
  have hpos := symmIoo_lt n
  obtain ⟨w, hw, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin (mu := volume)
    (Omega := ⟨symmIoo n, isOpen_Ioo⟩) (p := p) k (fun i ↦ iteratedDeriv i.1 u)
    (fun i ↦ hMemLpAll i (-((n : ℝ) + 1)) ((n : ℝ) + 1) hpos)
    (fun i ↦ hasWeakLineDerivOn_iteratedDeriv_Ioo_of_piecewise t hcd hcontAll hmem i.2 hpos)
  have hw0 : (partialIter k 0 (Nat.zero_le k) w : ℝ → ℝ) =ᵐ[volume.restrict (symmIoo n)]
      iteratedDeriv 0 u := hw 0
  rw [partialIter_zero, iteratedDeriv_zero] at hw0
  exact (weakDerivLoc_ae_eq_partialIter hm hj hpos w hw0).trans (hw ⟨j, Nat.lt_succ_of_le hj⟩)

private theorem memLp_contDiff_iteratedDeriv {k : ℕ} {p : ℝ≥0∞} {u : ℝ → ℝ}
    (hu : ContDiff ℝ k u) (a b : ℝ) :
    MemLp (iteratedDeriv k u) p (volume.restrict (Ioo a b)) :=
  (hu.continuous_iteratedDeriv k le_rfl).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p

/-- Every globally `C^k` function on `ℝ` belongs to `MemWkpLoc k p` for every `1 ≤ p ≤ ∞`. -/
theorem memWkpLoc_of_contDiff {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : ContDiff ℝ k u) : MemWkpLoc k p u := by
  cases k with
  | zero =>
      intro a b _; have hlp := by simpa only [iteratedDeriv_zero] using
        memLp_contDiff_iteratedDeriv (p := p) hu a b
      exact ⟨hlp.toLp u, by rw [Wkp.value_zero]; exact hlp.coeFn_toLp⟩
  | succ m =>
      exact (memWkpLoc_of_piecewise_contDiff (Nat.succ_pos m) Fin.elim0 hu.contDiffOn
        (fun _ _ i ↦ Fin.elim0 i) fun a b _ ↦ memLp_contDiff_iteratedDeriv hu a b).1

/-- Every constant function belongs to `MemWkpLoc k p` for every `k : ℕ` and `1 ≤ p ≤ ∞`. -/
@[simp]
theorem MemWkpLoc.const (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    MemWkpLoc k p (fun _ ↦ c) :=
  memWkpLoc_of_contDiff contDiff_const

/-- For a globally `C^k` function `u`, `weakDerivLoc k p j u` agrees almost everywhere with the
classical derivative `iteratedDeriv j u` for every `j ≤ k`. -/
theorem weakDerivLoc_of_contDiff {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : ContDiff ℝ k u) {j : ℕ} (hj : j ≤ k) :
    weakDerivLoc k p j u =ᵐ[volume] iteratedDeriv j u := by
  cases k with
  | zero =>
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      simpa only [iteratedDeriv_zero] using weakDerivLoc_zero_ae (memWkpLoc_of_contDiff hu)
  | succ m =>
      exact (memWkpLoc_of_piecewise_contDiff (Nat.succ_pos m) Fin.elim0 hu.contDiffOn
        (fun _ _ i ↦ Fin.elim0 i) fun a b _ ↦ memLp_contDiff_iteratedDeriv hu a b).2 j hj

end MemWkpLoc

/-! ### Section 4: Active positive and negative witnesses -/

section Witnesses

private theorem continuous_ite_zero {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    Continuous fun x : ℝ ↦ if x < 0 then 0 else g x := by
  refine continuous_if (fun x hx ↦ ?_) continuousOn_const hg.continuousOn
  have hx0 := frontier_lt_subset_eq continuous_id continuous_const hx
  simp only [mem_ofPred_eq, id_eq] at hx0; rw [hx0, hg0]

private theorem hasWeakLineDerivOn_sq_Ioo {a b : ℝ} :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) 1 := by
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((continuous_id.pow 2).continuousOn.locallyIntegrableOn measurableSet_Ioo)
    ((continuous_const.mul continuous_id).continuousOn.locallyIntegrableOn measurableSet_Ioo)
    fun x _ ↦ ?_
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x)
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)

private theorem hasWeakLineDerivOn_two_mul_Ioo {a b : ℝ} :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) 1 := by
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((continuous_const.mul continuous_id).continuousOn.locallyIntegrableOn measurableSet_Ioo)
    (continuousOn_const.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ ?_
  have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 x := by simpa using ((hasDerivAt_id x).const_mul 2)
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)

private theorem memLp_piecewise_continuous_Ioo {a b : ℝ} {p : ℝ≥0∞} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    MemLp (fun x : ℝ ↦ if x < 0 then f₁ x else f₂ x) p (volume.restrict (Ioo a b)) := by
  have hm₁ : MemLp f₁ p (volume.restrict (Ioo a b)) :=
    hf₁.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p
  have hm₂ : MemLp f₂ p (volume.restrict (Ioo a b)) :=
    hf₂.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ if x < 0 then f₁ x else f₂ x)
      (volume.restrict (Ioo a b)) :=
    (hf₁.measurable.ite (measurableSet_Iio (a := (0 : ℝ))) hf₂.measurable).aestronglyMeasurable
  refine (hm₁.norm.add hm₂.norm).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  split_ifs <;> simp only [Real.norm_eq_abs]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

private theorem opens_Ioo_neg1_1_inf_Iio_zero :
    (⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ ⊓ ⟨Iio (0 : ℝ), isOpen_Iio⟩ : Opens ℝ) =
      ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩ := by
  apply SetLike.coe_injective; ext x
  simp only [Opens.coe_inf, Opens.coe_mk, mem_inter_iff, mem_Ioo, mem_Iio]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans zero_lt_one⟩, h.2⟩⟩

private theorem opens_Ioo_neg1_1_inf_Ioi_zero :
    (⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ ⊓ ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ) =
      ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := by
  apply SetLike.coe_injective; ext x
  simp only [Opens.coe_inf, Opens.coe_mk, mem_inter_iff, mem_Ioo, mem_Ioi]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨neg_one_lt_zero.trans h.1, h.2⟩, h.1⟩⟩

/-- **Positive glued `W^{2,2}(-1, 1)` witness:** the `C¹` quadratic spline
`x ↦ if x < 0 then 0 else x ^ 2` belongs to `W^{2,2}(-1, 1)`, obtained via
`OneDimensionalSobolev.exists_wkp_of_piecewise_intervals_hasWeakLineDerivOn` at `t = ![0]`. -/
theorem exists_wkp_quadSpline_Ioo :
    ∃ u : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      u ≠ 0 ∧
      partialIter 2 0 (by omega) u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (fun x : ℝ ↦ if x < 0 then 0 else x ^ 2) ∧
      partialIter 2 1 (by omega) u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (fun x : ℝ ↦ if x < 0 then 0 else 2 * x) ∧
      partialIter 2 2 le_rfl u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (fun x : ℝ ↦ if x < 0 then 0 else 2) := by
  let f : Fin 3 → ℝ → ℝ :=
    ![fun x : ℝ ↦ if x < 0 then 0 else x ^ 2,
      fun x : ℝ ↦ if x < 0 then 0 else 2 * x,
      fun x : ℝ ↦ if x < 0 then 0 else 2]
  have hf : ∀ j : Fin 3, MemLp (f j) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := fun j ↦ by
    fin_cases j
    · exact memLp_piecewise_continuous_Ioo continuous_const (continuous_id.pow 2)
    · exact memLp_piecewise_continuous_Ioo continuous_const (continuous_const.mul continuous_id)
    · exact memLp_piecewise_continuous_Ioo continuous_const continuous_const
  let t : Fin 1 → ℝ := ![0]
  have ht : StrictMono t := fun i j hij ↦ by exfalso; omega
  have htΩ : ∀ i : Fin 1, t i ∈ (⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) := fun i ↦ by
    fin_cases i; norm_num [t]
  have hleft : ∀ j : Fin 2, HasWeakLineDerivOn volume
      (⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ ⊓ ⟨Iio (t 0), isOpen_Iio⟩) (f j.castSucc) (f j.succ) 1 := by
    intro j; rw [show t 0 = (0 : ℝ) from rfl, opens_Ioo_neg1_1_inf_Iio_zero]
    have h0 : HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩
        (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 1 := hasWeakLineDerivOn_zero
    fin_cases j <;> exact (h0.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun x hx ↦ by simp [f, hx.2]))).congr_ae_deriv
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ by simp [f, hx.2]))
  have hright : ∀ j : Fin 2, HasWeakLineDerivOn volume
      (⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ ⊓ ⟨Ioi (t (Fin.last 0)), isOpen_Ioi⟩)
      (f j.castSucc) (f j.succ) 1 := fun j ↦ by
    rw [show t (Fin.last 0) = (0 : ℝ) from rfl, opens_Ioo_neg1_1_inf_Ioi_zero]
    fin_cases j
    · exact (hasWeakLineDerivOn_sq_Ioo.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ by simp [f, hx.1.not_gt]))).congr_ae_deriv
        ((ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall fun x hx ↦ by simp [f, hx.1.not_gt]))
    · exact (hasWeakLineDerivOn_two_mul_Ioo.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ by simp [f, hx.1.not_gt]))).congr_ae_deriv
        ((ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall fun x hx ↦ by simp [f, hx.1.not_gt]))
  have hcont : ∀ (j : Fin 2) (i : Fin 1), ∃ δ > 0,
      Ioo (t i - δ) (t i + δ) ⊆ (⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) ∧ ∃ g : ℝ → ℝ,
        ContinuousAt g (t i) ∧ f j.castSucc =ᵐ[volume.restrict (Ioo (t i - δ) (t i + δ))] g := by
    intro j i; fin_cases i
    refine ⟨1, one_pos, fun x hx ↦ by simpa [t] using hx, f j.castSucc, ?_, EventuallyEq.rfl⟩
    fin_cases j
    · exact (continuous_ite_zero (continuous_id.pow 2) (by norm_num)).continuousAt
    · exact (continuous_ite_zero (continuous_const.mul continuous_id) (by norm_num)).continuousAt
  obtain ⟨u, hu, -⟩ := exists_wkp_of_piecewise_intervals_hasWeakLineDerivOn
    (Omega := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩) (p := 2) (by omega) ht htΩ f hf hleft
    (fun _ i ↦ Fin.elim0 i) hright hcont
  refine ⟨u, ?_, hu 0, hu 1, hu 2⟩
  intro hzero
  have h20 : partialIter 2 2 le_rfl u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (0 : ℝ → ℝ) := by
    rw [hzero, ← partialIterL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  have hsub := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)) ((hu 2).symm.trans h20)
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
    ae_restrict_neBot.2 ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).measure_ne_zero volume
      ⟨1 / 2, by norm_num, by norm_num⟩)
  obtain ⟨x, hx0, hxI⟩ := (hsub.and (ae_restrict_mem measurableSet_Ioo)).exists
  dsimp [f] at hx0; rw [ite_eq_right hxI.1.not_gt] at hx0; norm_num at hx0

/-- **Positive `MemWkpLoc` witness:** the `C¹` quadratic spline
`x ↦ if x < 0 then 0 else x ^ 2` belongs to `MemWkpLoc 2 2` via
`OneDimensionalSobolev.memWkpLoc_of_piecewise_contDiff`. -/
theorem memWkpLoc_quadSpline :
    MemWkpLoc 2 2 (fun x : ℝ ↦ if x < 0 then (0 : ℝ) else x ^ 2) := by
  let q : ℝ → ℝ := fun x ↦ if x < 0 then 0 else x ^ 2
  let t : Fin 1 → ℝ := ![0]
  have hcd : ContDiffOn ℝ 2 q (Set.range t)ᶜ := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ hx ⟨0, by simp [t, h]⟩
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have hev : q =ᶠ[𝓝 x] fun _ ↦ 0 :=
        eventually_of_mem (Iio_mem_nhds hlt) fun y (hy : y < 0) ↦ by simp [q, hy]
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : q =ᶠ[𝓝 x] fun y ↦ y ^ 2 :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun y (hy : 0 < y) ↦ by simp [q, hy.not_gt]
      exact ((contDiff_id.pow 2).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hderiv : deriv q = fun x : ℝ ↦ if x < 0 then 0 else 2 * x := by
    ext x; rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hev : q =ᶠ[𝓝 x] fun _ ↦ 0 :=
        eventually_of_mem (Iio_mem_nhds hlt) fun y (hy : y < 0) ↦ by simp [q, hy]
      rw [hev.deriv_eq, deriv_const, ite_eq_left hlt]
    · have hd0 : HasDerivAt q 0 0 := by
        rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]
        intro ε hε; refine eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun y hy ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy; rw [Real.dist_eq, sub_zero]
        rcases lt_or_ge y 0 with hy0 | hy0
        · simp [q, hy0, hε]
        · by_cases hye : y = 0
          · simp [q, hye, hε]
          · simp only [q, hy0.not_gt, ↓reduceIte, lt_self_iff_false, sub_zero, smul_eq_mul,
              mul_zero]
            rw [zero_pow two_ne_zero, sub_zero, abs_mul, abs_inv, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_abs, abs_abs, abs_pow, sq, ← mul_assoc,
              inv_mul_cancel₀ (abs_pos.2 hye).ne', one_mul]
            exact hy
      rw [hd0.deriv]; simp
    · have hev : q =ᶠ[𝓝 x] fun y ↦ y ^ 2 :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun y (hy : 0 < y) ↦ by simp [q, hy.not_gt]
      rw [hev.deriv_eq, ite_eq_right hgt.not_gt]; simp
  have hcont : ∀ (j : ℕ), j < 2 → ∀ i : Fin 1, ContinuousAt (iteratedDeriv j q) (t i) := by
    intro j hj i; fin_cases i
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · rw [iteratedDeriv_zero]
      exact (continuous_ite_zero (continuous_id.pow 2) (by norm_num)).continuousAt
    · rw [iteratedDeriv_one, hderiv]
      exact (continuous_ite_zero (continuous_const.mul continuous_id) (by norm_num)).continuousAt
  have hmem : ∀ a b : ℝ, a < b → MemLp (iteratedDeriv 2 q) 2 (volume.restrict (Ioo a b)) := by
    intro a b _
    have hae : iteratedDeriv 2 q =ᵐ[volume.restrict (Ioo a b)]
        fun x : ℝ ↦ if x < 0 then 0 else 2 := by
      filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (0 : ℝ))] with x hx
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hev : (fun y : ℝ ↦ if y < 0 then 0 else 2 * y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
          eventually_of_mem (Iio_mem_nhds hlt) fun y (hy : y < 0) ↦ by simp [hy]
        rw [hev.deriv_eq, deriv_const, ite_eq_left hlt]
      · have hev : (fun y : ℝ ↦ if y < 0 then 0 else 2 * y) =ᶠ[𝓝 x] fun y ↦ 2 * y :=
          eventually_of_mem (Ioi_mem_nhds hgt) fun y (hy : 0 < y) ↦ by simp [hy.not_gt]
        rw [hev.deriv_eq, ite_eq_right hgt.not_gt]; simp
    exact (memLp_piecewise_continuous_Ioo continuous_const continuous_const).ae_eq hae.symm
  exact (memWkpLoc_of_piecewise_contDiff (by norm_num) t hcd hcont hmem).1

/-- **Positive `W^{1,2}(-1, 1)` witness for the ramp:** `x ↦ max x 0` belongs to `W^{1,2}(-1, 1)`
because it is continuous at `0`, glued via `OneDimensionalSobolev.hasWeakLineDerivOn_split_at`. -/
theorem exists_wkp_one_ramp_Ioo :
    ∃ u : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 1,
      partialIter 1 0 (by omega) u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (fun x : ℝ ↦ max x 0) ∧
      partialIter 1 1 le_rfl u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (fun x : ℝ ↦ if x < 0 then 0 else 1) := by
  let r : ℝ → ℝ := fun x ↦ max x 0; let r' : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
  have hrCont : Continuous r := continuous_id.max continuous_const
  have hrLp : MemLp r 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := hrCont.continuousOn
    |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hr'Lp : MemLp r' 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_piecewise_continuous_Ioo continuous_const continuous_const
  have hneg : HasWeakLineDerivOn volume
      (⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ ⊓ ⟨Iio 0, isOpen_Iio⟩) r r' 1 := by
    rw [opens_Ioo_neg1_1_inf_Iio_zero]
    have h0 : HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩
        (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 1 := hasWeakLineDerivOn_zero
    refine (h0.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun x hx ↦ by simp [r, max_eq_right hx.2.le]))).congr_ae_deriv
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ by simp [r', hx.2]))
  have hpos : HasWeakLineDerivOn volume
      (⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ ⊓ ⟨Ioi 0, isOpen_Ioi⟩) r r' 1 := by
    rw [opens_Ioo_neg1_1_inf_Ioi_zero]
    have hid : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ id (fun _ ↦ 1) 1 :=
      hasWeakLineDerivOn_of_hasLineDerivAt
        (continuous_id.continuousOn.locallyIntegrableOn measurableSet_Ioo)
        (continuousOn_const.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
          simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
            (hasDerivAt_id x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    refine (hid.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun x hx ↦ by simp [r, max_eq_left hx.1.le]))).congr_ae_deriv
      ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ by simp [r', hx.1.not_gt]))
  have hweak : HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ r r' 1 :=
    hasWeakLineDerivOn_split_at (by norm_num) (locallyIntegrableOn_of_memLp hrLp)
      (locallyIntegrableOn_of_memLp hr'Lp) hneg hpos hrCont.continuousAt
  obtain ⟨u, hu, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin (Omega := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
    (p := 2) 1 ![r, r'] (fun j ↦ by fin_cases j <;> [exact hrLp; exact hr'Lp])
    (fun j ↦ by fin_cases j; exact hweak)
  exact ⟨u, hu 0, hu 1⟩

/-- **Negative `W^{2,2}(-1, 1)` witness:** the ramp `x ↦ max x 0` lies in `L²(-1, 1)` yet fails
to belong to `W^{2,2}(-1, 1)` because its derivative jumps from `0` to `1` at `0`. -/
theorem not_exists_wkp_ramp_Ioo :
    MemLp (fun x : ℝ ↦ max x 0) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) ∧
    ¬ ∃ u : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun x : ℝ ↦ max x 0 := by
  let r : ℝ → ℝ := fun x ↦ max x 0
  have hrCont : Continuous r := continuous_id.max continuous_const
  refine ⟨hrCont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨g, hgCD, hgIter, -, -⟩ := exists_contDiff_representative_of_wkp_interval
    (by norm_num : (-1 : ℝ) < 1) (by omega : 1 ≤ 2) u
  have hg0 := hgIter 0 (by omega); rw [iteratedDeriv_zero, partialIter_zero] at hg0
  have hEq : EqOn g r (Ioo (-1 : ℝ) 1) := Measure.eqOn_open_of_ae_eq (hg0.trans hu) isOpen_Ioo
    hgCD.continuous.continuousOn hrCont.continuousOn
  have hev : g =ᶠ[𝓝 (0 : ℝ)] r :=
    eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun x hx ↦ hEq hx
  have hd := ((hgCD.differentiable one_ne_zero 0).congr_of_eventuallyEq hev.symm).hasDerivAt
  have hL := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Iio (0 : ℝ)) ↦ (mem_Iio.1 hx).ne)
  have hR := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ (mem_Ioi.1 hx).ne')
  have hL0 : Tendsto (fun x : ℝ ↦ (x - 0)⁻¹ • (r x - r 0)) (𝓝[<] 0) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [(self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)] with x hx
      simp [r, max_eq_right (mem_Iio.1 hx).le]
  have hR1 : Tendsto (fun x : ℝ ↦ (x - 0)⁻¹ • (r x - r 0)) (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with x hx
      simp [r, max_eq_left (mem_Ioi.1 hx).le, inv_mul_cancel₀ (mem_Ioi.1 hx).ne']
  linarith [tendsto_nhds_unique hL hL0, tendsto_nhds_unique hR hR1]

/-- **Negative `MemWkpLoc` witness:** the ramp `x ↦ max x 0` does not belong to `MemWkpLoc 2 2`.
-/
theorem not_memWkpLoc_ramp : ¬ MemWkpLoc 2 2 (fun x : ℝ ↦ max x 0) := fun h ↦
  let ⟨u, hu⟩ := h (-1) 1 (by norm_num); not_exists_wkp_ramp_Ioo.2 ⟨u, hu⟩

end Witnesses
end OneDimensionalSobolev
end

