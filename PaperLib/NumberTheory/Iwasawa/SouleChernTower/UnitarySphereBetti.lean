/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FibrationSerrePage
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Grassmannian.StiefelFibration.Unitary

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Homotopy.SerreFibration.Exact

/-!
# Combinatorial Betti Bounds, Serre Betti Inequality, and `U(N)` / `SU(N)` Sphere Fibrations

Establishes the exact combinatorial Betti-number sequences for the Adams fiber and its universal
cover, the general field-coefficient Serre spectral sequence Betti upper bound, and the unitary
and special-unitary sphere fibrations:

1. **Combinatorial Betti Sequences**:
   * `pEven n`, `pEvenGe4 n`, `qOddStage N n`, `qOdd n`, `qOddGe3Stage N n`, `qOddGe3 n`.
   * `adamsFiberBetti n` and `adamsFiberCoverBetti n` with the exact recursion
     `adamsFiberBetti (n + 1) = adamsFiberBetti n + adamsFiberCoverBetti (n + 1)`.
2. **Serre Spectral Sequence Betti Upper Bound**
   (`finite_and_finrank_singularHomology_total_le_sum`):
   * For any Serre fibration `p : E ⟶ B` over a simply connected base `B` and any field `K`,
     `dim_K H_n(E; K) ≤ ∑_{a=0}^n dim_K H_a(B; K) · dim_K H_{n-a}(p⁻¹(b₀); K)`.
3. **Unitary and Special-Unitary Sphere Fibrations**:
   * `U(n) → U(1 + n) → S^{2n+1}` and `SU(n) → SU(1 + n) → S^{2n+1}` (`n ≥ 1`), giving
     `simplyConnectedSpace_specialUnitaryGroup`, `unitaryHomeomorphSpecialUnitaryProdCircle`,
     `dim_K H_k(U(N); K) ≤ qOddStage N k`, and `dim_K H_k(SU(N); K) ≤ qOddGe3Stage (N - 1) k`.

## References

* A. Borel, *Sur la cohomologie des espaces fibrés principaux et des espaces homogènes de groupes
  de Lie compacts*, Ann. of Math. (2) **57** (1953), 115–207.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. (2) **54**
  (1951), 425–505.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix MonoidalCategory Set Topology TauCeti
open TauCeti.finiteOrthonormalFrame
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
open scoped BigOperators Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti

/-! ### Section 1: Combinatorial Betti Sequences and Exact Recursion -/

section CombinatorialBetti

/-- Number of partitions of `n / 2` if `n` is even, and `0` if `n` is odd: the Betti number
`dim_K H_n(BU; K)` (`\label{def:sct-usb-betti}`). -/
@[expose] def pEven (n : ℕ) : ℕ :=
  if Even n then Fintype.card (Nat.Partition (n / 2)) else 0

/-- Partition count excluding part `1`: `dim_K H_n(BSU; K)`, satisfying
`pEven n = pEvenGe4 n + pEven (n - 2)` for `n ≥ 2` (`\label{def:sct-usb-betti}`). -/
@[expose] def pEvenGe4 (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 0 else pEven n - pEven (n - 2)

/-- Stage-`N` exterior-algebra rank count on odd generators of degrees `1, 3, …, 2N - 1`
(`\label{def:sct-usb-betti}`). -/
@[expose] def qOddStage : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | N + 1, n => qOddStage N n + if 2 * N + 1 ≤ n then qOddStage N (n - (2 * N + 1)) else 0

/-- Stable exterior-algebra rank count `dim_K H_n(Ω BU; K)` on odd generators `1, 3, 5, …`
(`\label{def:sct-usb-betti}`). -/
@[expose] def qOdd (n : ℕ) : ℕ := qOddStage n n

/-- Stage-`N` exterior-algebra rank count on odd generators of degrees `3, 5, …, 2N + 1`
(`\label{def:sct-usb-betti}`). -/
@[expose] def qOddGe3Stage : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | N + 1, n =>
      qOddGe3Stage N n + if 2 * (N + 1) + 1 ≤ n then qOddGe3Stage N (n - (2 * (N + 1) + 1)) else 0

/-- Stable exterior-algebra rank count `dim_K H_n(Ω BSU; K)` on odd generators `3, 5, 7, …`
(`\label{def:sct-usb-betti}`). -/
@[expose] def qOddGe3 (n : ℕ) : ℕ := qOddGe3Stage n n

/-- Combinatorial Betti count `P(n) = ∑_{a=0}^n pEven a * qOdd (n - a)` for the Adams fiber
`adamsFiber q hq` (`\label{def:sct-usb-betti}`). -/
@[expose] def adamsFiberBetti (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n + 1), pEven a * qOdd (n - a)

/-- Combinatorial Betti count `P_SL(n) = ∑_{a=0}^n pEvenGe4 a * qOddGe3 (n - a)` for the simply
connected Adams fiber cover `adamsFiberCover q hq` (`\label{def:sct-usb-betti}`). -/
@[expose] def adamsFiberCoverBetti (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n + 1), pEvenGe4 a * qOddGe3 (n - a)

@[simp] theorem pEven_zero : pEven 0 = 1 := by simp [pEven]

@[simp] theorem pEven_one : pEven 1 = 0 := by simp [pEven]

theorem pEven_of_even {n : ℕ} (hn : Even n) :
    pEven n = Fintype.card (Nat.Partition (n / 2)) := by
  simp [pEven, hn]

theorem pEven_two_mul (j : ℕ) : pEven (2 * j) = Fintype.card (Nat.Partition j) := by
  simp [pEven]

theorem pEven_of_odd {n : ℕ} (hn : Odd n) : pEven n = 0 := by
  simp [pEven, Nat.not_even_iff_odd.2 hn]

/-- Inserting a part `1` gives an injection `Nat.Partition j ↪ Nat.Partition (j + 1)`, so
`pEven n ≤ pEven (n + 2)` (`\label{lem:sct-usb-peven-mono}`). -/
theorem pEven_le_pEven_add_two (n : ℕ) : pEven n ≤ pEven (n + 2) := by
  by_cases hn : Even n
  · obtain ⟨j, rfl⟩ := hn
    have h1 : pEven (j + j) = Fintype.card (Nat.Partition j) := by
      simpa [two_mul] using pEven_two_mul j
    have h2 : pEven (j + j + 2) = Fintype.card (Nat.Partition (j + 1)) := by
      simpa [show j + j + 2 = 2 * (j + 1) by omega] using pEven_two_mul (j + 1)
    rw [h1, h2]
    refine Fintype.card_le_of_injective
      (fun p : Nat.Partition j ↦
        ({ parts := 1 ::ₘ p.parts
           parts_pos := fun hx ↦ by
             rcases Multiset.mem_cons.1 hx with rfl | hp
             · exact one_pos
             · exact p.parts_pos hp
           parts_sum := by rw [Multiset.sum_cons, p.parts_sum]; omega } :
          Nat.Partition (j + 1)))
      fun p₁ p₂ h ↦ by
        have hp : 1 ::ₘ p₁.parts = 1 ::ₘ p₂.parts := congrArg Nat.Partition.parts h
        exact Nat.Partition.ext ((Multiset.cons_inj_right 1).1 hp)
  · simp [pEven, hn]

@[simp] theorem pEvenGe4_zero : pEvenGe4 0 = 1 := by simp [pEvenGe4]

@[simp] theorem pEvenGe4_one : pEvenGe4 1 = 0 := by simp [pEvenGe4]

@[simp] theorem pEvenGe4_two : pEvenGe4 2 = 0 := by simp [pEvenGe4, pEven]

theorem pEvenGe4_of_odd {n : ℕ} (hn : Odd n) : pEvenGe4 n = 0 := by
  rcases n with _ | _ | k
  · exact absurd hn (by decide)
  · exact pEvenGe4_one
  · have hk : Odd k := by rcases hn with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    simp [pEvenGe4, pEven_of_odd hn, pEven_of_odd hk]

theorem pEven_eq_pEvenGe4_add (n : ℕ) :
    pEven (n + 2) = pEvenGe4 (n + 2) + pEven n := by
  simp only [pEvenGe4, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    show n + 2 ≠ 1 by omega, Nat.add_sub_cancel]
  exact (Nat.sub_add_cancel (pEven_le_pEven_add_two n)).symm

@[simp] theorem qOddStage_zero (n : ℕ) : qOddStage 0 n = if n = 0 then 1 else 0 := by
  simp [qOddStage]

theorem qOddStage_succ (N n : ℕ) :
    qOddStage (N + 1) n =
      qOddStage N n + if 2 * N + 1 ≤ n then qOddStage N (n - (2 * N + 1)) else 0 := rfl

theorem qOdd_eq_stage (n : ℕ) : qOdd n = qOddStage n n := rfl

@[simp] theorem qOdd_zero : qOdd 0 = 1 := rfl

@[simp] theorem qOdd_one : qOdd 1 = 1 := rfl

@[simp] theorem qOdd_two : qOdd 2 = 0 := by decide

@[simp] theorem qOdd_three : qOdd 3 = 1 := by decide

@[simp] theorem qOddGe3_one : qOddGe3 1 = 0 := by decide

@[simp] theorem qOddGe3_two : qOddGe3 2 = 0 := by decide

@[simp] theorem qOddGe3_three : qOddGe3 3 = 1 := by decide

theorem adamsFiberBetti_eq_sum (n : ℕ) :
    adamsFiberBetti n = ∑ a ∈ Finset.range (n + 1), pEven a * qOdd (n - a) := rfl

theorem adamsFiberCoverBetti_eq_sum (n : ℕ) :
    adamsFiberCoverBetti n = ∑ a ∈ Finset.range (n + 1), pEvenGe4 a * qOddGe3 (n - a) := rfl

theorem qOddStage_eq_of_le {N M n : ℕ} (hN : n ≤ 2 * N) (hNM : N ≤ M) :
    qOddStage M n = qOddStage N n := by
  induction M with
  | zero =>
    obtain rfl : N = 0 := by omega
    rfl
  | succ K ih =>
    rcases eq_or_lt_of_le hNM with rfl | hlt
    · rfl
    · have hNK : N ≤ K := Nat.lt_succ_iff.1 hlt
      have hgt : ¬ 2 * K + 1 ≤ n := by omega
      simp only [qOddStage, hgt, ↓reduceIte, add_zero]
      exact ih hNK

theorem qOddStage_eq_qOdd {N n : ℕ} (hN : n ≤ 2 * N) : qOddStage N n = qOdd n := by
  rcases le_total N n with hle | hle
  · exact (qOddStage_eq_of_le hN hle).symm
  · exact qOddStage_eq_of_le (by omega) hle

theorem qOddGe3Stage_eq_of_le {N M n : ℕ} (hN : n ≤ 2 * N + 2) (hNM : N ≤ M) :
    qOddGe3Stage M n = qOddGe3Stage N n := by
  induction M with
  | zero =>
    obtain rfl : N = 0 := by omega
    rfl
  | succ K ih =>
    rcases eq_or_lt_of_le hNM with rfl | hlt
    · rfl
    · have hNK : N ≤ K := Nat.lt_succ_iff.1 hlt
      have hgt : ¬ 2 * (K + 1) + 1 ≤ n := by omega
      simp only [qOddGe3Stage, hgt, ↓reduceIte, add_zero]
      exact ih hNK

theorem qOddGe3Stage_eq_qOddGe3 {N n : ℕ} (hN : n ≤ 2 * N + 2) :
    qOddGe3Stage N n = qOddGe3 n := by
  rcases le_total N n with hle | hle
  · exact (qOddGe3Stage_eq_of_le hN hle).symm
  · exact qOddGe3Stage_eq_of_le (by omega) hle

theorem qOddStage_succ_eq_qOddGe3Stage (N n : ℕ) :
    qOddStage (N + 1) n = qOddGe3Stage N n + if 1 ≤ n then qOddGe3Stage N (n - 1) else 0 := by
  induction N generalizing n with
  | zero => simp [qOddStage, qOddGe3Stage]
  | succ N ih =>
    rw [qOddStage, qOddGe3Stage, ih n]
    by_cases h1 : 1 ≤ n
    · simp only [h1, ↓reduceIte]
      rw [qOddGe3Stage]
      by_cases hd : 2 * (N + 1) + 1 ≤ n
      · simp only [hd, ↓reduceIte]
        rw [ih (n - (2 * (N + 1) + 1))]
        by_cases hd1 : 2 * (N + 1) + 1 ≤ n - 1
        · have hnd : 1 ≤ n - (2 * (N + 1) + 1) := by omega
          have hsub : n - (2 * (N + 1) + 1) - 1 = n - 1 - (2 * (N + 1) + 1) := by omega
          simp only [hd1, hnd, ↓reduceIte, hsub]
          omega
        · have hnd : ¬ 1 ≤ n - (2 * (N + 1) + 1) := by omega
          simp only [hd1, hnd, ↓reduceIte]
          omega
      · have hd1 : ¬ 2 * (N + 1) + 1 ≤ n - 1 := by omega
        simp only [hd, hd1, ↓reduceIte]
        omega
    · have hd : ¬ 2 * (N + 1) + 1 ≤ n := by omega
      simp only [h1, hd, ↓reduceIte]

theorem qOdd_eq_qOddGe3_add (n : ℕ) :
    qOdd n = qOddGe3 n + if 1 ≤ n then qOddGe3 (n - 1) else 0 := by
  have h1 : qOdd n = qOddStage (n + 1) n := (qOddStage_eq_qOdd (by omega)).symm
  have h2 : qOddGe3Stage n n = qOddGe3 n := rfl
  have h3 : 1 ≤ n → qOddGe3Stage n (n - 1) = qOddGe3 (n - 1) := fun _ ↦
    qOddGe3Stage_eq_qOddGe3 (by omega)
  rw [h1, qOddStage_succ_eq_qOddGe3Stage, h2]
  split_ifs with hn
  · rw [h3 hn]
  · rfl

private def auxConv (m : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (m + 1), pEven a * qOddGe3 (m - a)

private lemma adamsFiberBetti_eq_auxConv_add (n : ℕ) :
    adamsFiberBetti (n + 1) = auxConv (n + 1) + auxConv n := by
  unfold adamsFiberBetti auxConv
  simp_rw [qOdd_eq_qOddGe3_add, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ]
  have hlast : (if 1 ≤ n + 1 - (n + 1) then qOddGe3 (n + 1 - (n + 1) - 1) else 0) = 0 := by simp
  rw [hlast, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have h1 : 1 ≤ n + 1 - a := by omega
  rw [ite_eq_left h1, show n + 1 - a - 1 = n - a by omega]

private lemma auxConv_add_two (n : ℕ) :
    auxConv (n + 2) = adamsFiberCoverBetti (n + 2) + auxConv n := by
  have hL : auxConv (n + 2) =
      (∑ x ∈ Finset.range (n + 1), pEven (x + 2) * qOddGe3 (n - x)) +
        pEven 0 * qOddGe3 (n + 2) := by
    unfold auxConv
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.zero_add, pEven_zero, pEven_one, zero_mul, add_zero, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ by
      rw [show x + 1 + 1 = x + 2 by omega, show n + 2 - (x + 2) = n - x by omega]
  have hR : adamsFiberCoverBetti (n + 2) =
      (∑ x ∈ Finset.range (n + 1), pEvenGe4 (x + 2) * qOddGe3 (n - x)) +
        pEvenGe4 0 * qOddGe3 (n + 2) := by
    unfold adamsFiberCoverBetti
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.zero_add, pEvenGe4_zero, pEvenGe4_one, zero_mul, add_zero, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ by
      rw [show x + 1 + 1 = x + 2 by omega, show n + 2 - (x + 2) = n - x by omega]
  rw [hL, hR]
  have hsplit : ∑ x ∈ Finset.range (n + 1), pEven (x + 2) * qOddGe3 (n - x) =
      ∑ x ∈ Finset.range (n + 1), pEvenGe4 (x + 2) * qOddGe3 (n - x) + auxConv n := by
    unfold auxConv
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [pEven_eq_pEvenGe4_add, add_mul]
  rw [hsplit, pEven_zero, pEvenGe4_zero]
  omega

/-- **Exact Recursion Relating `adamsFiberBetti` and `adamsFiberCoverBetti`**:
`P(n + 1) = P(n) + P_SL(n + 1)` (`\label{thm:sct-usb-betti-rec}`). -/
theorem adamsFiberBetti_succ (n : ℕ) :
    adamsFiberBetti (n + 1) = adamsFiberBetti n + adamsFiberCoverBetti (n + 1) := by
  rcases n with _ | m
  · have hqg0 : qOddGe3 0 = 1 := by simp [qOddGe3, qOddGe3Stage]
    simp [adamsFiberBetti, adamsFiberCoverBetti, Finset.sum_range_succ, hqg0]
  · rw [adamsFiberBetti_eq_auxConv_add (m + 1), show m + 1 + 1 = m + 2 by omega,
      auxConv_add_two m, adamsFiberBetti_eq_auxConv_add m]
    omega

theorem adamsFiberBetti_zero : adamsFiberBetti 0 = 1 := by
  simp [adamsFiberBetti]

theorem adamsFiberCoverBetti_zero : adamsFiberCoverBetti 0 = 1 := by
  simp [adamsFiberCoverBetti, qOddGe3, qOddGe3Stage]

end CombinatorialBetti

/-! ### Section 2: General Serre Spectral Sequence Betti Upper Bound -/

section SerreBettiBound

private lemma finite_and_finrank_of_shortExact {K : Type} [Field K]
    {S : ShortComplex (ModuleCat.{0} K)} (hS : S.ShortExact)
    [Module.Finite K S.X₁] [Module.Finite K S.X₃] :
    Module.Finite K S.X₂ ∧
      Module.finrank K S.X₂ = Module.finrank K S.X₁ + Module.finrank K S.X₃ := by
  have hinj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  have hsurj : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
  have hker : LinearMap.range S.f.hom = LinearMap.ker S.g.hom := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change S.g (S.f y) = 0
      rw [← ModuleCat.comp_apply, S.zero]
      rfl
    · intro hx
      obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS.exact x hx
      exact ⟨y, hy⟩
  let e₁ : S.X₁ ≃ₗ[K] LinearMap.ker S.g.hom :=
    (LinearEquiv.ofInjective S.f.hom hinj).trans (LinearEquiv.ofEq _ _ hker)
  let e₃ : (S.X₂ ⧸ LinearMap.ker S.g.hom) ≃ₗ[K] S.X₃ :=
    LinearMap.quotKerEquivOfSurjective S.g.hom hsurj
  have _ : Module.Finite K (LinearMap.ker S.g.hom) := Module.Finite.equiv e₁
  have _ : Module.Finite K (S.X₂ ⧸ LinearMap.ker S.g.hom) := Module.Finite.equiv e₃.symm
  have hfin : Module.Finite K S.X₂ :=
    Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)
  refine ⟨hfin, ?_⟩
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker S.g.hom)
  rw [e₃.finrank_eq, ← e₁.finrank_eq] at hsum
  omega

private lemma finite_and_finrank_homology_le {K : Type} [Field K]
    (S : ShortComplex (ModuleCat.{0} K)) [Module.Finite K S.X₂] :
    Module.Finite K S.homology ∧ Module.finrank K S.homology ≤ Module.finrank K S.X₂ := by
  have hinj : Function.Injective S.iCycles.hom :=
    (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
  have hsurj : Function.Surjective S.homologyπ.hom :=
    (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance
  let eC : S.cycles ≃ₗ[K] LinearMap.range S.iCycles.hom := LinearEquiv.ofInjective _ hinj
  have _ : Module.Finite K S.cycles := Module.Finite.equiv eC.symm
  have hfinH : Module.Finite K S.homology := Module.Finite.of_surjective S.homologyπ.hom hsurj
  have hle₁ : Module.finrank K S.cycles ≤ Module.finrank K S.X₂ := by
    rw [eC.finrank_eq]
    exact Submodule.finrank_le (LinearMap.range S.iCycles.hom)
  have hle₂ : Module.finrank K S.homology ≤ Module.finrank K S.cycles :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  exact ⟨hfinH, hle₂.trans hle₁⟩

private lemma finite_and_finrank_spectralSequence_page_le {K : Type} [Field K]
    (E : HomologicalSpectralSequence (ModuleCat.{0} K) 2) (pq : ℤ × ℤ)
    [Module.Finite K ((E.page 2 le_rfl).X pq)] :
    ∀ (t : ℕ),
      Module.Finite K ((E.page (2 + (t : ℤ)) (by omega)).X pq) ∧
        Module.finrank K ((E.page (2 + (t : ℤ)) (by omega)).X pq) ≤
          Module.finrank K ((E.page 2 le_rfl).X pq) := by
  intro t
  induction t with
  | zero =>
    let e0 : (E.page 2 le_rfl).X pq ≅ (E.page (2 + ((0 : ℕ) : ℤ)) (by omega)).X pq :=
      eqToIso (by congr 1)
    refine ⟨Module.Finite.equiv e0.toLinearEquiv, ?_⟩
    rw [← e0.toLinearEquiv.finrank_eq]
  | succ t ih =>
    have hr : (2 : ℤ) ≤ 2 + (t : ℤ) := by omega
    have : Module.Finite K (((E.page (2 + (t : ℤ)) hr).sc pq).X₂) := ih.1
    obtain ⟨hfinH, hleH⟩ := finite_and_finrank_homology_le ((E.page (2 + (t : ℤ)) hr).sc pq)
    have : Module.Finite K ((E.page (2 + (t : ℤ)) hr).homology pq) := hfinH
    let eIso := E.iso (2 + (t : ℤ)) (2 + ((t + 1 : ℕ) : ℤ)) pq (by omega) hr
    refine ⟨Module.Finite.equiv eIso.toLinearEquiv, ?_⟩
    rw [← eIso.toLinearEquiv.finrank_eq]
    exact hleH.trans ih.2

private lemma finite_and_finrank_singularHomology_coeff {K : Type} [Field K]
    (X : TopCat.{0}) (M : ModuleCat.{0} K) [Module.Finite K M] (a : ℕ)
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) a).obj
      (ModuleCat.of K K)).obj X)] :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) a).obj M).obj X) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) a).obj M).obj X) =
        Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) a).obj
          (ModuleCat.of K K)).obj X) * Module.finrank K M := by
  have : (MonoidalCategory.tensorRight M).PreservesHomology :=
    Functor.preservesHomology_of_map_exact (MonoidalCategory.tensorRight M) fun S hS ↦
      Module.Flat.rTensor_shortComplex_exact M S hS
  let e₁ := (Functor.singularHomologyFunctorObjCompIso (MonoidalCategory.tensorRight M)
    (ModuleCat.of K K) a).app X
  let e₂ := ((singularHomologyFunctor (ModuleCat.{0} K) a).mapIso (λ_ M)).app X
  let H : ModuleCat.{0} K := ((singularHomologyFunctor (ModuleCat.{0} K) a).obj
    (ModuleCat.of K K)).obj X
  let e : (H ⊗ M) ≅ ((singularHomologyFunctor (ModuleCat.{0} K) a).obj M).obj X := e₁ ≪≫ e₂
  have : Module.Finite K (H ⊗ M : ModuleCat.{0} K) := by
    change Module.Finite K (TensorProduct K H M)
    infer_instance
  refine ⟨Module.Finite.equiv e.toLinearEquiv, ?_⟩
  rw [← e.toLinearEquiv.finrank_eq]
  exact Module.finrank_tensorProduct

/-- **General Serre Spectral Sequence Betti Upper Bound**: for any Serre fibration `p : E ⟶ B`
over a simply connected base `B` and any field `K`, if `H_a(B; K)` and `H_b(p⁻¹(b₀); K)` are
finite-dimensional for `a, b ≤ n`, then `H_n(E; K)` is finite-dimensional with
`dim_K H_n(E; K) ≤ ∑_{a=0}^n dim_K H_a(B; K) · dim_K H_{n-a}(p⁻¹(b₀); K)`
(`\label{thm:sct-usb-serre-betti}`). -/
theorem finite_and_finrank_singularHomology_total_le_sum {E B : TopCat.{0}} {p : E ⟶ B}
    [SimplyConnectedSpace B] (hp : TauCeti.TopCat.serreFibrations p) (b₀ : B)
    (K : Type) [Field K] (n : ℕ)
    (hB : ∀ a ≤ n, Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{0} K) a).obj (ModuleCat.of K K)).obj B))
    (hF : ∀ b ≤ n, Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).obj (p.fiber b₀))) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
        (ModuleCat.of K K)).obj E) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
          (ModuleCat.of K K)).obj E) ≤
        ∑ a ∈ Finset.range (n + 1),
          Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) a).obj
            (ModuleCat.of K K)).obj B) *
          Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) (n - a)).obj
            (ModuleCat.of K K)).obj (p.fiber b₀)) := by
  let S := p.arbitraryBaseSerreSpectralObject K
  let SS := arbitraryBaseHomologicalSerreSS p K
  obtain ⟨_, ⟨eAbut⟩, hFiltZero, hFiltTop, hPageIso⟩ := serreSS_strongConvergence hp K n
  have hFilt : ∀ t : ℕ, t ≤ n + 1 →
      Module.Finite K (S.abutmentFiltration ((t : ℤ) - 1) (-(n : ℤ))) ∧
        Module.finrank K (S.abutmentFiltration ((t : ℤ) - 1) (-(n : ℤ))) ≤
          ∑ a ∈ Finset.range t,
            Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) a).obj
              (ModuleCat.of K K)).obj B) *
            Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) (n - a)).obj
              (ModuleCat.of K K)).obj (p.fiber b₀)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hz : IsZero (S.abutmentFiltration (-1 : ℤ) (-(n : ℤ))) := hFiltZero (-1) (by omega)
      have _ : Subsingleton (S.abutmentFiltration (-1 : ℤ) (-(n : ℤ))) :=
        ModuleCat.isZero_iff_subsingleton.1 hz
      simpa using (⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]⟩ :
        Module.Finite K (S.abutmentFiltration (-1 : ℤ) (-(n : ℤ))) ∧
          Module.finrank K (S.abutmentFiltration (-1 : ℤ) (-(n : ℤ))) ≤ 0)
    | succ t ih =>
      intro ht
      obtain ⟨hfinPrev, hlePrev⟩ := ih (by omega)
      have := hB t (by omega)
      have := hF (n - t) (by omega)
      obtain ⟨hfinCoeff, hrankCoeff⟩ := finite_and_finrank_singularHomology_coeff B
        (((singularHomologyFunctor (ModuleCat.{0} K) (n - t)).obj (ModuleCat.of K K)).obj
          (p.fiber b₀)) t
      let e2 := arbitraryBaseHomologicalSerreSSSecondPageIso hp K b₀ t (n - t)
      have : Module.Finite K ((SS.page 2 le_rfl).X ((t : ℤ), ((n - t : ℕ) : ℤ))) :=
        Module.Finite.equiv e2.symm.toLinearEquiv
      have hrank2 : Module.finrank K ((SS.page 2 le_rfl).X ((t : ℤ), ((n - t : ℕ) : ℤ))) =
          Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) t).obj
            (ModuleCat.of K K)).obj B) *
          Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) (n - t)).obj
            (ModuleCat.of K K)).obj (p.fiber b₀)) :=
        e2.toLinearEquiv.finrank_eq.trans hrankCoeff
      obtain ⟨hfinPage, hlePage⟩ := finite_and_finrank_spectralSequence_page_le SS
        ((t : ℤ), ((n - t : ℕ) : ℤ)) n
      obtain ⟨eGr⟩ := hPageIso (2 + (n : ℤ)) (t : ℤ) ((n - t : ℕ) : ℤ) (by omega)
        (by omega) (by omega)
      have hDeg : -((t : ℤ) + ((n - t : ℕ) : ℤ)) = -(n : ℤ) := by omega
      let eEinf : ((SS.page (2 + (n : ℤ)) (by omega)).X ((t : ℤ), ((n - t : ℕ) : ℤ))) ≅
          S.EInfty ((t : ℤ) - 1) (-(n : ℤ)) :=
        eGr ≪≫ eqToIso (by rw [hDeg]) ≪≫ (S.EInftyIsoCokernel ((t : ℤ) - 1) (-(n : ℤ))).symm
      let hSC := S.shortComplexOpcyclesThreeδ₂Toδ₁
        (homOfLE (bot_le : (⊥ : EInt) ≤ (((t : ℤ) - 1 : ℤ) : EInt)))
        (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one ((t : ℤ) - 1)))
        (homOfLE (le_top : ((((t : ℤ) - 1) + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((((t : ℤ) - 1) + 1 : ℤ) : EInt)))
        (homOfLE (le_top : (((t : ℤ) - 1 : ℤ) : EInt) ≤ ⊤))
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) (sub_add_cancel _ _) rfl
      have hSE : hSC.ShortExact :=
        S.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact _ _ _ _ _ _ _ _ _ _ _ _
      have : Module.Finite K hSC.X₁ := hfinPrev
      have : Module.Finite K hSC.X₃ := Module.Finite.equiv eEinf.toLinearEquiv
      obtain ⟨hfinNext, hrankNext⟩ := finite_and_finrank_of_shortExact hSE
      have hEqIdx : ((t + 1 : ℕ) : ℤ) - 1 = ((t : ℤ) - 1) + 1 := by omega
      rw [hEqIdx]
      refine ⟨hfinNext, ?_⟩
      change Module.finrank K hSC.X₂ ≤ _
      rw [hrankNext, Finset.sum_range_succ]
      have hX3 : Module.finrank K hSC.X₃ =
          Module.finrank K ((SS.page (2 + (n : ℤ)) (by omega)).X ((t : ℤ), ((n - t : ℕ) : ℤ))) :=
        eEinf.symm.toLinearEquiv.finrank_eq
      rw [hX3]
      exact Nat.add_le_add hlePrev (hlePage.trans hrank2.le)
  obtain ⟨hfinTop, hleTop⟩ := hFilt (n + 1) le_rfl
  have hTopIdx : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  rw [hTopIdx] at hfinTop hleTop
  have _ : IsIso (S.abutmentFiltrationι (n : ℤ) (-(n : ℤ))) := hFiltTop (n : ℤ) le_rfl
  let eTot : S.abutmentFiltration (n : ℤ) (-(n : ℤ)) ≅
      ((singularHomologyFunctor (ModuleCat.{0} K) n).obj (ModuleCat.of K K)).obj E :=
    asIso (S.abutmentFiltrationι (n : ℤ) (-(n : ℤ))) ≪≫ eAbut
  refine ⟨Module.Finite.equiv eTot.toLinearEquiv, ?_⟩
  rw [← eTot.toLinearEquiv.finrank_eq]
  exact hleTop

end SerreBettiBound

/-! ### Section 3: Unitary and Special-Unitary Sphere Fibrations and Betti Bounds -/

section UnitarySpecialUnitary

/-- Homeomorphism between complex orthonormal `1`-frames `V_1(ℂ^n)` and the unit sphere in `ℂ^n`
(`\label{def:sct-usb-sphere}`). -/
def complexUnitFrameSphereHomeomorph (n : ℕ) :
    finiteOrthonormalFrame ℂ 1 n ≃ₜ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 where
  toFun f := ⟨WithLp.toLp 2 (f.1 0), by
    simpa [Metric.mem_sphere, dist_zero_right] using f.2.1 0⟩
  invFun v := ⟨fun _ ↦ WithLp.ofLp v.1, orthonormal_iff_ite.2 fun i j ↦ by
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp only [↓reduceIte, WithLp.toLp_ofLp]
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp⟩
  left_inv f := Subtype.ext <| funext fun i ↦ by rw [Subsingleton.elim i 0]
  right_inv v := Subtype.ext rfl
  continuous_toFun :=
    ((PiLp.continuous_toLp 2 _).comp
      ((continuous_apply 0).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun _ ↦ (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _

private lemma finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  have hmul := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n))
  rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at hmul
  omega

private lemma finite_and_finrank_singularHomology_unique {X : Type} [TopologicalSpace X]
    [Unique X] (K : Type) [Field K] (k : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
        (ModuleCat.of K K)).obj (TopCat.of X)) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
          (ModuleCat.of K K)).obj (TopCat.of X)) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · have : Unique (ZerothHomotopy X) :=
      ⟨⟨⟦default⟧⟩, fun c ↦ Quotient.inductionOn c fun x ↦ by
        change ⟦x⟧ = ⟦default⟧; rw [Subsingleton.elim x default]⟩
    let e0 : ((singularHomologyFunctor (ModuleCat.{0} K) 0).obj (ModuleCat.of K K)).obj
        (TopCat.of X) ≅ ModuleCat.of K K :=
      (TopCat.of X).singularHomology₀Iso (ModuleCat.of K K) ≪≫ coproductUniqueIso _
    refine ⟨Module.Finite.equiv e0.symm.toLinearEquiv, ?_⟩
    rw [e0.toLinearEquiv.finrank_eq]
    simp [Module.finrank_self]
  · have hz := isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of K K)
      (TopCat.of X) (Nat.succ_ne_zero k)
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} K) (k + 1)).obj
        (ModuleCat.of K K)).obj (TopCat.of X)) := ModuleCat.isZero_iff_subsingleton.1 hz
    refine ⟨inferInstance, ?_⟩
    simp [Module.finrank_zero_of_subsingleton]

private lemma finite_and_finrank_singularHomology_complexUnitFrame (n : ℕ) (K : Type) [Field K]
    (k : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
        (ModuleCat.of K K)).obj (TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n)))) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
          (ModuleCat.of K K)).obj (TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n)))) =
        (if k = 2 * n + 1 then 1 else 0) + (if k = 0 then 1 else 0) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin (1 + n))) = (2 * n + 1) + 1 := by
    rw [finrank_real_euclideanSpace_complex]; omega
  let eTop : TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n)) ≅
      TopCat.of (Metric.sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :=
    TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (complexUnitFrameSphereHomeomorph (1 + n))
  let eH := ((singularHomologyFunctor (ModuleCat.{0} K) k).obj (ModuleCat.of K K)).mapIso eTop
  have hSphRank := ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
    (ModuleCat.of K K) hfin k
  let eS := (sphereHomeomorphOfFinrankEq
    (hfin.trans (finrank_euclideanSpace_ulift_fin.{0} ((2 * n + 1) + 1)).symm)).trans
    (diskBoundaryHomeomorph ((2 * n + 1) + 1)).symm
  let eHS := ((singularHomologyFunctor (ModuleCat.{0} K) k).obj (ModuleCat.of K K)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.sphere.{0} (2 * n + 1)) eS)
  have : Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
      (ModuleCat.of K K)).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1))) :=
    Module.Finite.equiv eHS.symm.toLinearEquiv
  refine ⟨Module.Finite.equiv eH.symm.toLinearEquiv, ?_⟩
  rw [eH.toLinearEquiv.finrank_eq, hSphRank]
  simp [Module.finrank_self]

private lemma simplyConnectedSpace_complexUnitFrame {n : ℕ} (hn : 1 ≤ n) :
    SimplyConnectedSpace (finiteOrthonormalFrame ℂ 1 (1 + n)) := by
  have hfin : 2 < Module.rank ℝ (EuclideanSpace ℂ (Fin (1 + n))) := by
    rw [← Module.finrank_eq_rank, finrank_real_euclideanSpace_complex]
    exact_mod_cast (by omega : 2 < 2 * (1 + n))
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :=
    TauCeti.simplyConnectedSpace_sphere hfin 0 zero_le_one
  exact (complexUnitFrameSphereHomeomorph (1 + n)).toHomotopyEquiv.simplyConnectedSpace

private def unitaryOneHomeomorphSphere :
    unitaryGroup (Fin 1) ℂ ≃ₜ Metric.sphere (0 : ℂ) 1 where
  toFun A := ⟨A.1 0 0, by
    rw [Metric.mem_sphere, dist_zero_right]
    have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 A.2) 0) 0
    rw [Matrix.star_eq_conjTranspose] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def] at h
    have hsq : ‖A.1 0 0‖ ^ 2 = 1 := by
      have hc := congrArg Complex.re h
      simpa [Complex.conj_mul', Complex.normSq_eq_norm_sq, sq] using hc
    nlinarith [norm_nonneg (A.1 0 0)]⟩
  invFun z := ⟨Matrix.of fun _ _ ↦ z.1, by
    rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply_eq, Complex.star_def]
    have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]⟩
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  right_inv z := Subtype.ext rfl
  continuous_toFun := continuous_induced_rng.2
    ((continuous_apply (0 : Fin 1)).comp
      ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val))
  continuous_invFun := continuous_induced_rng.2
    (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_subtype_val)

/-- Reindexing homeomorphism `U(m) ≃ₜ U(n)` for `m = n` (`\label{def:sct-usb-congr}`). -/
def unitaryGroupCongrHomeomorph {m n : ℕ} (h : m = n) :
    unitaryGroup (Fin m) ℂ ≃ₜ unitaryGroup (Fin n) ℂ := by
  subst h; exact Homeomorph.refl _

/-- **Unitary Group Betti Upper Bound**: for every `N`, field `K`, and degree `k`,
`H_k(U(N); K)` is finite-dimensional of rank `≤ qOddStage N k` (`\label{thm:sct-usb-un}`). -/
theorem finite_and_finrank_singularHomology_unitaryGroup (N : ℕ) (K : Type) [Field K] :
    ∀ k : ℕ,
      Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
          (ModuleCat.of K K)).obj (TopCat.of (unitaryGroup (Fin N) ℂ))) ∧
        Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
            (ModuleCat.of K K)).obj (TopCat.of (unitaryGroup (Fin N) ℂ))) ≤ qOddStage N k := by
  induction N with
  | zero =>
    intro k
    have : Unique (unitaryGroup (Fin 0) ℂ) :=
      ⟨⟨1⟩, fun A ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
    obtain ⟨hfin, hrank⟩ := finite_and_finrank_singularHomology_unique
      (X := unitaryGroup (Fin 0) ℂ) K k
    exact ⟨hfin, by rw [hrank, qOddStage_zero]⟩
  | succ n ih =>
    rcases n with _ | m
    · intro k
      have hfinC : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
      let eTop := TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        unitaryOneHomeomorphSphere
      let eH := ((singularHomologyFunctor (ModuleCat.{0} K) k).obj (ModuleCat.of K K)).mapIso eTop
      have hSph := ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
        (ModuleCat.of K K) hfinC k
      let eS := (sphereHomeomorphOfFinrankEq
        (hfinC.trans (finrank_euclideanSpace_ulift_fin.{0} 2).symm)).trans
        (diskBoundaryHomeomorph 2).symm
      let eHS := ((singularHomologyFunctor (ModuleCat.{0} K) k).obj (ModuleCat.of K K)).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.sphere.{0} 1) eS)
      have : Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
          (ModuleCat.of K K)).obj (TopCat.of (Metric.sphere (0 : ℂ) 1))) :=
        Module.Finite.equiv eHS.symm.toLinearEquiv
      refine ⟨Module.Finite.equiv eH.symm.toLinearEquiv, ?_⟩
      rw [eH.toLinearEquiv.finrank_eq, hSph]
      simp only [qOddStage, Module.finrank_self, Nat.mul_zero, Nat.zero_add]
      rcases k with _ | _ | k <;> simp
    · intro k
      let n : ℕ := m + 1
      have : SimplyConnectedSpace (finiteOrthonormalFrame ℂ 1 (1 + n)) :=
        simplyConnectedSpace_complexUnitFrame (by omega)
      let p : TopCat.of (unitaryGroup (Fin (1 + n)) ℂ) ⟶
          TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n)) :=
        TopCat.ofHom ⟨unitaryFrameMap 1 n, continuous_unitaryFrameMap ℂ 1 n⟩
      have hp : TauCeti.TopCat.serreFibrations p := unitaryFrameMap_mem_serreFibrations
      let b₀ : finiteOrthonormalFrame ℂ 1 (1 + n) := standard ℂ (Nat.le_add_right 1 n)
      have hb₀ : b₀ = unitaryFrameMap 1 n (1 : unitaryGroup (Fin (1 + n)) ℂ) :=
        unitaryFrameMap_one.symm
      let eFib : unitaryGroup (Fin n) ℂ ≃ₜ p.fiber b₀ :=
        (unitaryFrameFiberHomeomorph ℂ 1 n).trans (Homeomorph.setCongr (by rw [hb₀]; rfl))
      have hFibBound (b : ℕ) :
          Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) b).obj
              (ModuleCat.of K K)).obj (p.fiber b₀)) ∧
            Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) b).obj
                (ModuleCat.of K K)).obj (p.fiber b₀)) ≤ qOddStage n b := by
        let eHB := ((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).mapIso
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := p.fiber b₀) eFib)
        have := (ih b).1
        refine ⟨Module.Finite.equiv eHB.toLinearEquiv, ?_⟩
        rw [← eHB.toLinearEquiv.finrank_eq]
        exact (ih b).2
      obtain ⟨hfinE, hleE⟩ := finite_and_finrank_singularHomology_total_le_sum hp b₀ K k
        (fun a _ ↦ (finite_and_finrank_singularHomology_complexUnitFrame n K a).1)
        (fun b _ ↦ (hFibBound b).1)
      let eU := TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (unitaryGroupCongrHomeomorph (Nat.add_comm n 1))
      let eHU := ((singularHomologyFunctor (ModuleCat.{0} K) k).obj (ModuleCat.of K K)).mapIso eU
      refine ⟨Module.Finite.equiv eHU.symm.toLinearEquiv, ?_⟩
      rw [eHU.toLinearEquiv.finrank_eq]
      refine hleE.trans ?_
      have hterm : ∑ a ∈ Finset.range (k + 1),
          Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) a).obj
            (ModuleCat.of K K)).obj (TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n)))) *
          Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) (k - a)).obj
            (ModuleCat.of K K)).obj (p.fiber b₀)) ≤
          ∑ a ∈ Finset.range (k + 1),
            ((if a = 2 * n + 1 then 1 else 0) + (if a = 0 then 1 else 0)) *
              qOddStage n (k - a) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [(finite_and_finrank_singularHomology_complexUnitFrame n K a).2]
        exact Nat.mul_le_mul_left _ (hFibBound (k - a)).2
      refine hterm.trans ?_
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_range]
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero]
      change (if 2 * n + 1 < k + 1 then qOddStage n (k - (2 * n + 1)) else 0) + qOddStage n k ≤
        qOddStage (n + 1) k
      conv_rhs => rw [qOddStage]
      by_cases hk : 2 * n + 1 ≤ k
      · have hlt : 2 * n + 1 < k + 1 := by omega
        simp only [hlt, hk, ↓reduceIte]
        omega
      · have hlt : ¬ 2 * n + 1 < k + 1 := by omega
        simp only [hlt, hk, ↓reduceIte]
        omega

/-- Last index in `Fin (1 + n)`, avoiding definitional mismatch with `Fin (n + 1)`. -/
private def lastIdx (n : ℕ) : Fin (1 + n) := ⟨n, by omega⟩

private lemma det_mem_unitary_of_mem {n : ℕ} (M : unitaryGroup (Fin (1 + n)) ℂ) :
    (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det ∈ unitary ℂ :=
  det_of_mem_unitary (A := (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ)) M.2

private lemma det_ne_zero_of_mem {n : ℕ} (M : unitaryGroup (Fin (1 + n)) ℂ) :
    (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det ≠ 0 := by
  intro hz
  have h := (det_mem_unitary_of_mem M).1
  rw [hz, mul_zero] at h
  exact zero_ne_one h

/-- Diagonal unitary matrix scaling coordinate `lastIdx n` by `(det M)⁻¹`. -/
private def detAdjustDiag (n : ℕ) (M : unitaryGroup (Fin (1 + n)) ℂ) :
    unitaryGroup (Fin (1 + n)) ℂ :=
  ⟨Matrix.diagonal (Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ))
      (lastIdx n) ((M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det)⁻¹), by
    have hdetU := det_mem_unitary_of_mem M
    have hne := det_ne_zero_of_mem M
    rw [mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Pi.star_apply]
      by_cases hi : i = lastIdx n
      · subst hi
        simp only [Function.update_self, star_inv₀]
        have hstar : star (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det =
            ((M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det)⁻¹ := by
          apply mul_right_cancel₀ hne
          rw [hdetU.1, inv_mul_cancel₀ hne]
        rw [hstar, inv_inv, mul_inv_cancel₀ hne]
      · simp [hi]
    · simp [hij]⟩

private lemma detAdjustDiag_det (n : ℕ) (M : unitaryGroup (Fin (1 + n)) ℂ) :
    ((M * detAdjustDiag n M : unitaryGroup (Fin (1 + n)) ℂ) :
      Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det = 1 := by
  have hne := det_ne_zero_of_mem M
  change ((M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ) *
      (detAdjustDiag n M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ)).det = 1
  rw [Matrix.det_mul, detAdjustDiag, Matrix.det_diagonal]
  have hprod : ∏ i : Fin (1 + n),
      Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ)) (lastIdx n)
        ((M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det)⁻¹ i =
      ((M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det)⁻¹ := by
    rw [Finset.prod_eq_single (lastIdx n)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprod, mul_inv_cancel₀ hne]

private lemma continuous_detAdjustDiag (n : ℕ) :
    Continuous (detAdjustDiag n) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    by_cases hi : i = lastIdx n
    · subst hi
      simp only [Function.update_self]
      refine Continuous.inv₀ (continuous_id.matrix_det.comp continuous_subtype_val) fun M ↦
        det_ne_zero_of_mem M
    · simp only [Function.update_of_ne hi]; exact continuous_const
  · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const

private lemma unitaryFrameMap_mul_detAdjustDiag {n : ℕ} (hn : 1 ≤ n)
    (M : unitaryGroup (Fin (1 + n)) ℂ) :
    unitaryFrameMap 1 n (M * detAdjustDiag n M) = unitaryFrameMap 1 n M := by
  refine Subtype.ext <| funext fun i ↦ ?_
  simp only [coe_unitaryFrameMap]
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  have hne : Fin.castAdd n (0 : Fin 1) ≠ lastIdx n := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_zero, lastIdx] at hval
    omega
  change ((M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ) *
      (detAdjustDiag n M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ)) *ᵥ
      Pi.single (Fin.castAdd n 0) 1 = _
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext j
  simp only [detAdjustDiag, Matrix.mulVec_diagonal, Pi.single_apply]
  by_cases hj : j = Fin.castAdd n 0
  · subst hj; simp [hne]
  · simp [hj]

private def suToU {n : ℕ} (A : specialUnitaryGroup (Fin n) ℂ) : unitaryGroup (Fin n) ℂ :=
  ⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1⟩

private lemma suToU_det {n : ℕ} (A : specialUnitaryGroup (Fin n) ℂ) :
    (A : Matrix (Fin n) (Fin n) ℂ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2

/-- Special unitary Stiefel map `SU(1 + n) → V_1(ℂ^{1+n})` (`\label{def:sct-usb-su}`). -/
def suFrameMap (n : ℕ) (A : specialUnitaryGroup (Fin (1 + n)) ℂ) :
    finiteOrthonormalFrame ℂ 1 (1 + n) :=
  unitaryFrameMap 1 n (suToU A)

/-- Continuity of `suFrameMap n` (`\label{lem:sct-usb-su-cont}`). -/
theorem continuous_suFrameMap (n : ℕ) : Continuous (suFrameMap n) :=
  (continuous_unitaryFrameMap ℂ 1 n).comp (continuous_subtype_val.subtype_mk _)

private lemma suFrameMap_mul (n : ℕ) (A B : specialUnitaryGroup (Fin (1 + n)) ℂ) :
    suFrameMap n (A * B) = unitaryMap (suToU A) (suFrameMap n B) :=
  unitaryFrameMap_mul (suToU A) (suToU B)

private lemma suFrameMap_one (n : ℕ) :
    suFrameMap n 1 = standard ℂ (Nat.le_add_right 1 n) :=
  unitaryFrameMap_one

private def suFromBlocksOne (n : ℕ) :
    specialUnitaryGroup (Fin n) ℂ →* specialUnitaryGroup (Fin (1 + n)) ℂ where
  toFun B := ⟨(UnitaryGroup.fromBlocksOne ℂ 1 n (suToU B)).1,
    Matrix.mem_specialUnitaryGroup_iff.2 ⟨(UnitaryGroup.fromBlocksOne ℂ 1 n (suToU B)).2, by
      rw [UnitaryGroup.coe_fromBlocksOne, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, one_mul]
      exact suToU_det B⟩⟩
  map_one' := Subtype.ext <| by
    change (UnitaryGroup.fromBlocksOne ℂ 1 n 1).1 = 1
    rw [map_one]; rfl
  map_mul' B₁ B₂ := Subtype.ext <| by
    change (UnitaryGroup.fromBlocksOne ℂ 1 n (suToU B₁ * suToU B₂)).1 = _
    rw [map_mul]; rfl

private lemma suFromBlocksOne_injective (n : ℕ) : Function.Injective (suFromBlocksOne n) := by
  intro B₁ B₂ h
  have hM : (UnitaryGroup.fromBlocksOne ℂ 1 n (suToU B₁)).1 =
      (UnitaryGroup.fromBlocksOne ℂ 1 n (suToU B₂)).1 :=
    congrArg (fun X : specialUnitaryGroup (Fin (1 + n)) ℂ ↦ X.1) h
  have hEq : suToU B₁ = suToU B₂ := UnitaryGroup.fromBlocksOne_injective ℂ 1 (Subtype.ext hM)
  exact Subtype.ext (congrArg (fun X : unitaryGroup (Fin n) ℂ ↦ X.1) hEq)

private lemma continuous_suFromBlocksOne (n : ℕ) : Continuous (suFromBlocksOne n) :=
  (continuous_subtype_val.comp
    ((UnitaryGroup.continuous_fromBlocksOne n).comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

private def suStabilizer (n : ℕ) : Subgroup (specialUnitaryGroup (Fin (1 + n)) ℂ) where
  carrier := {A | suFrameMap n A = standard ℂ (Nat.le_add_right 1 n)}
  one_mem' := suFrameMap_one n
  mul_mem' {A B} hA hB := by
    have hA' : unitaryFrameMap 1 n (suToU A) = standard ℂ (Nat.le_add_right 1 n) := hA
    have hB' : unitaryFrameMap 1 n (suToU B) = standard ℂ (Nat.le_add_right 1 n) := hB
    change unitaryFrameMap 1 n (suToU A * suToU B) = standard ℂ (Nat.le_add_right 1 n)
    rw [unitaryFrameMap_mul, hB']
    conv_lhs => rw [← unitaryFrameMap_one]
    rw [← unitaryFrameMap_mul, mul_one, hA']
  inv_mem' {A} hA := by
    have hA' : unitaryFrameMap 1 n (suToU A) = standard ℂ (Nat.le_add_right 1 n) := hA
    have h1 : suToU A⁻¹ = (suToU A)⁻¹ := rfl
    change unitaryFrameMap 1 n (suToU A⁻¹) = standard ℂ (Nat.le_add_right 1 n)
    rw [h1]
    have hmul := unitaryFrameMap_mul (suToU A)⁻¹ (suToU A)
    rw [inv_mul_cancel, hA'] at hmul
    conv_rhs at hmul => rw [← unitaryFrameMap_one]
    rw [← unitaryFrameMap_mul, mul_one] at hmul
    exact hmul.symm.trans unitaryFrameMap_one

private lemma suFrameMap_eq_iff {n : ℕ} {A B : specialUnitaryGroup (Fin (1 + n)) ℂ} :
    suFrameMap n A = suFrameMap n B ↔ A⁻¹ * B ∈ suStabilizer n := by
  have h1 : suToU (A⁻¹ * B) = (suToU A)⁻¹ * suToU B := rfl
  change unitaryFrameMap 1 n (suToU A) = unitaryFrameMap 1 n (suToU B) ↔
    unitaryFrameMap 1 n (suToU (A⁻¹ * B)) = standard ℂ (Nat.le_add_right 1 n)
  rw [h1, unitaryFrameMap_eq_unitaryFrameMap_iff, ← unitaryFrameMap_one, eq_comm,
    unitaryFrameMap_eq_unitaryFrameMap_iff, inv_one, one_mul]

private lemma range_suFromBlocksOne_eq_suStabilizer (n : ℕ) :
    (suFromBlocksOne n).range = suStabilizer n := by
  ext A
  constructor
  · rintro ⟨B, rfl⟩
    change unitaryFrameMap 1 n (UnitaryGroup.fromBlocksOne ℂ 1 n (suToU B)) =
      standard ℂ (Nat.le_add_right 1 n)
    rw [← unitaryFrameMap_one, unitaryFrameMap_eq_unitaryFrameMap_one_iff]
    exact ⟨suToU B, rfl⟩
  · intro hA
    have hU : suToU A ∈ (UnitaryGroup.fromBlocksOne ℂ 1 n).range := by
      rw [← unitaryFrameMap_eq_unitaryFrameMap_one_iff, unitaryFrameMap_one]
      exact hA
    obtain ⟨B, hB⟩ := hU
    have hdetB : (B : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
      have hd := congrArg (fun M : unitaryGroup (Fin (1 + n)) ℂ ↦
        (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det) hB
      simp only [UnitaryGroup.coe_fromBlocksOne, Matrix.det_reindex_self,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hd
      exact hd.trans (suToU_det A)
    refine ⟨⟨B.1, Matrix.mem_specialUnitaryGroup_iff.2 ⟨B.2, hdetB⟩⟩, Subtype.ext ?_⟩
    exact congrArg (fun M : unitaryGroup (Fin (1 + n)) ℂ ↦ M.1) hB

private def suStabilizerHomeomorph (n : ℕ) :
    specialUnitaryGroup (Fin n) ℂ ≃ₜ suStabilizer n :=
  ((continuous_suFromBlocksOne n).rangeFactorization.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective _ (suFromBlocksOne_injective n))).trans
    (Homeomorph.setCongr (by rw [← range_suFromBlocksOne_eq_suStabilizer, MonoidHom.coe_range]))

private def suFrameFiberHomeomorph (n : ℕ) :
    specialUnitaryGroup (Fin n) ℂ ≃ₜ
      (TopCat.ofHom ⟨suFrameMap n, continuous_suFrameMap n⟩ :
        TopCat.of (specialUnitaryGroup (Fin (1 + n)) ℂ) ⟶
          TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n))).fiber
        (standard ℂ (Nat.le_add_right 1 n)) :=
  (suStabilizerHomeomorph n).trans (Homeomorph.setCongr (by ext A; rfl))

private lemma surjective_suFrameMap {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (suFrameMap n) := fun f ↦ by
  obtain ⟨M, hM⟩ := surjective_unitaryFrameMap (𝕜 := ℂ) (r := 1) (m := n) f
  refine ⟨⟨(M * detAdjustDiag n M).1, Matrix.mem_specialUnitaryGroup_iff.2
    ⟨(M * detAdjustDiag n M).2, detAdjustDiag_det n M⟩⟩, ?_⟩
  change unitaryFrameMap 1 n (M * detAdjustDiag n M) = f
  rw [unitaryFrameMap_mul_detAdjustDiag hn M, hM]

/-- **Special Unitary Sphere Fibration**: for `n ≥ 1`, `suFrameMap n : SU(1 + n) ⟶ V_1(ℂ^{1+n})`
is a locally trivial bundle with fibre `SU(n)`, hence a Serre fibration
(`\label{thm:sct-usb-su-serre}`). -/
theorem suFrameMap_mem_serreFibrations {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom ⟨suFrameMap n, continuous_suFrameMap n⟩ :
        TopCat.of (specialUnitaryGroup (Fin (1 + n)) ℂ) ⟶
          TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n))) := by
  refine TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
    (F := specialUnitaryGroup (Fin n) ℂ) fun b ↦ ?_
  obtain ⟨g, rfl⟩ := surjective_suFrameMap hn b
  obtain ⟨U, hU, hstd, s, hs, -, hsec⟩ := exists_unitaryFrameMap_localSection (𝕜 := ℂ) (r := 1)
    (m := n)
  let sSU : finiteOrthonormalFrame ℂ 1 (1 + n) → specialUnitaryGroup (Fin (1 + n)) ℂ :=
    fun f ↦ ⟨(s f * detAdjustDiag n (s f)).1, Matrix.mem_specialUnitaryGroup_iff.2
      ⟨(s f * detAdjustDiag n (s f)).2, detAdjustDiag_det n (s f)⟩⟩
  have hsSU : ContinuousOn sSU U := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (continuous_subtype_val.comp_continuousOn
      (hs.mul ((continuous_detAdjustDiag n).comp_continuousOn hs))).congr fun _ _ ↦ rfl
  have hsecSU : ∀ f ∈ U, suFrameMap n (sSU f) = f := fun f hf ↦ by
    change unitaryFrameMap 1 n (s f * detAdjustDiag n (s f)) = f
    rw [unitaryFrameMap_mul_detAdjustDiag hn (s f), hsec f hf]
  let t : finiteOrthonormalFrame ℂ 1 (1 + n) → finiteOrthonormalFrame ℂ 1 (1 + n) :=
    unitaryMap (suToU g⁻¹)
  have ht : Continuous t := continuous_unitaryMap.comp (continuous_const.prodMk continuous_id)
  have hgt (f : finiteOrthonormalFrame ℂ 1 (1 + n)) : unitaryMap (suToU g) (t f) = f := by
    have h1 : suToU g * suToU g⁻¹ = 1 :=
      Subtype.ext ((Submonoid.coe_mul _ g g⁻¹).symm.trans
        (by rw [mul_inv_cancel, OneMemClass.coe_one]; rfl))
    rw [← unitaryMap_mul, h1, unitaryMap_one]
  let e := Subgroup.localSectionTrivializationOfCosetFibers
    (suStabilizer n) (continuous_suFrameMap n) (fun _ _ ↦ suFrameMap_eq_iff)
    (t ⁻¹' U) (hU.preimage ht) (fun f ↦ g * sSU (t f))
    (continuousOn_const.mul (hsSU.comp ht.continuousOn fun _ hf ↦ hf))
    fun f hf ↦ by rw [suFrameMap_mul, hsecSU _ hf, hgt]
  refine ⟨e.transFiberHomeomorph (suStabilizerHomeomorph n).symm, ?_⟩
  simp only [Bundle.Trivialization.transFiberHomeomorph, e,
    Subgroup.localSectionTrivializationOfCosetFibers_baseSet, mem_preimage, t]
  have h1 : suToU g⁻¹ * suToU g = 1 :=
    Subtype.ext ((Submonoid.coe_mul _ g⁻¹ g).symm.trans
      (by rw [inv_mul_cancel, OneMemClass.coe_one]; rfl))
  change unitaryMap (suToU g⁻¹) (unitaryFrameMap 1 n (suToU g)) ∈ U
  rw [← unitaryFrameMap_mul, h1, unitaryFrameMap_one]
  exact hstd

/-- Reindexing homeomorphism `SU(m) ≃ₜ SU(n)` for `m = n` (`\label{def:sct-usb-congr}`). -/
def suCongrHomeomorph {m n : ℕ} (h : m = n) :
    specialUnitaryGroup (Fin m) ℂ ≃ₜ specialUnitaryGroup (Fin n) ℂ := by
  subst h; exact Homeomorph.refl _

/-- **Simple Connectedness of `SU(N)`** for every `N : ℕ` (`\label{thm:sct-usb-su-sc}`). -/
theorem simplyConnectedSpace_specialUnitaryGroup (N : ℕ) :
    SimplyConnectedSpace (specialUnitaryGroup (Fin N) ℂ) := by
  induction N with
  | zero =>
    have : Unique (specialUnitaryGroup (Fin 0) ℂ) :=
      ⟨⟨1⟩, fun A ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
    infer_instance
  | succ n ih =>
    rcases n with _ | m
    · have : Unique (specialUnitaryGroup (Fin 1) ℂ) :=
        ⟨⟨1⟩, fun A ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          simpa [Matrix.det_fin_one] using suToU_det A⟩
      infer_instance
    · let n : ℕ := m + 1
      have : SimplyConnectedSpace (finiteOrthonormalFrame ℂ 1 (1 + n)) :=
        simplyConnectedSpace_complexUnitFrame (by omega)
      let p : TopCat.of (specialUnitaryGroup (Fin (1 + n)) ℂ) ⟶
          TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n)) :=
        TopCat.ofHom ⟨suFrameMap n, continuous_suFrameMap n⟩
      have hp : TauCeti.TopCat.serreFibrations p := suFrameMap_mem_serreFibrations (by omega)
      let b₀ : finiteOrthonormalFrame ℂ 1 (1 + n) := standard ℂ (Nat.le_add_right 1 n)
      let eFib : specialUnitaryGroup (Fin n) ℂ ≃ₜ p.fiber b₀ := suFrameFiberHomeomorph n
      have : SimplyConnectedSpace (p.fiber b₀) := eFib.symm.toHomotopyEquiv.simplyConnectedSpace
      have : PathConnectedSpace (specialUnitaryGroup (Fin (1 + n)) ℂ) :=
        TauCeti.TopCat.pathConnectedSpace_of_mem_serreFibrations hp b₀
      let e₀ : p.fiber b₀ := ⟨1, suFrameMap_one n⟩
      have hSub1 : Subsingleton (π_ 1 (specialUnitaryGroup (Fin (1 + n)) ℂ) 1) := by
        have : Subsingleton (π_ 1 (p.fiber b₀) e₀) :=
          HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
        have : Subsingleton (π_ 1 (finiteOrthonormalFrame ℂ 1 (1 + n)) b₀) :=
          HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
        refine ⟨fun a b ↦ ?_⟩
        suffices ∀ c : π_ 1 (specialUnitaryGroup (Fin (1 + n)) ℂ) 1, c = ⟦GenLoop.const⟧ from
          (this a).trans (this b).symm
        intro c
        have hpc : HomotopyGroup.map p.hom (suFrameMap_one n) c = ⟦GenLoop.const⟧ :=
          Subsingleton.elim _ _
        obtain ⟨d, hd⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp
          (e := e₀) (a := c)).2 hpc
        rw [← hd, Subsingleton.elim d ⟦GenLoop.const⟧, HomotopyGroup.map_mk, GenLoop.map_const]
      have : Subsingleton (FundamentalGroup (specialUnitaryGroup (Fin (1 + n)) ℂ) 1) :=
        HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
      have : SimplyConnectedSpace (specialUnitaryGroup (Fin (1 + n)) ℂ) :=
        TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup 1
      exact (suCongrHomeomorph (Nat.add_comm n 1)).toHomotopyEquiv.simplyConnectedSpace

/-- **Special Unitary Group Betti Upper Bound**: for `N ≥ 1`, field `K`, and degree `k`,
`H_k(SU(N); K)` is finite-dimensional of rank `≤ qOddGe3Stage (N - 1) k`
(`\label{thm:sct-usb-sun}`). -/
theorem finite_and_finrank_singularHomology_specialUnitaryGroup {N : ℕ} (hN : 1 ≤ N)
    (K : Type) [Field K] :
    ∀ k : ℕ,
      Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
          (ModuleCat.of K K)).obj (TopCat.of (specialUnitaryGroup (Fin N) ℂ))) ∧
        Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
            (ModuleCat.of K K)).obj (TopCat.of (specialUnitaryGroup (Fin N) ℂ))) ≤
          qOddGe3Stage (N - 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  clear hN
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    intro k
    have : Unique (specialUnitaryGroup (Fin 1) ℂ) :=
      ⟨⟨1⟩, fun A ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simpa [Matrix.det_fin_one] using suToU_det A⟩
    obtain ⟨hfin, hrank⟩ := finite_and_finrank_singularHomology_unique
      (X := specialUnitaryGroup (Fin 1) ℂ) K k
    exact ⟨hfin, by rw [hrank]; simp [qOddGe3Stage]⟩
  | succ m ih =>
    intro k
    let n : ℕ := m + 1
    have : SimplyConnectedSpace (finiteOrthonormalFrame ℂ 1 (1 + n)) :=
      simplyConnectedSpace_complexUnitFrame (by omega)
    let p : TopCat.of (specialUnitaryGroup (Fin (1 + n)) ℂ) ⟶
        TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n)) :=
      TopCat.ofHom ⟨suFrameMap n, continuous_suFrameMap n⟩
    have hp : TauCeti.TopCat.serreFibrations p := suFrameMap_mem_serreFibrations (by omega)
    let b₀ : finiteOrthonormalFrame ℂ 1 (1 + n) := standard ℂ (Nat.le_add_right 1 n)
    let eFib : specialUnitaryGroup (Fin n) ℂ ≃ₜ p.fiber b₀ := suFrameFiberHomeomorph n
    have hFibBound (b : ℕ) :
        Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) b).obj
            (ModuleCat.of K K)).obj (p.fiber b₀)) ∧
          Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) b).obj
              (ModuleCat.of K K)).obj (p.fiber b₀)) ≤ qOddGe3Stage m b := by
      let eHB := ((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := p.fiber b₀) eFib)
      have := (ih b).1
      refine ⟨Module.Finite.equiv eHB.toLinearEquiv, ?_⟩
      rw [← eHB.toLinearEquiv.finrank_eq]
      exact (ih b).2
    obtain ⟨hfinE, hleE⟩ := finite_and_finrank_singularHomology_total_le_sum hp b₀ K k
      (fun a _ ↦ (finite_and_finrank_singularHomology_complexUnitFrame n K a).1)
      (fun b _ ↦ (hFibBound b).1)
    let eSU := TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (suCongrHomeomorph (Nat.add_comm n 1))
    let eHSU := ((singularHomologyFunctor (ModuleCat.{0} K) k).obj (ModuleCat.of K K)).mapIso eSU
    refine ⟨Module.Finite.equiv eHSU.symm.toLinearEquiv, ?_⟩
    rw [eHSU.toLinearEquiv.finrank_eq]
    refine hleE.trans ?_
    have hterm : ∑ a ∈ Finset.range (k + 1),
        Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) a).obj
          (ModuleCat.of K K)).obj (TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n)))) *
        Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) (k - a)).obj
          (ModuleCat.of K K)).obj (p.fiber b₀)) ≤
        ∑ a ∈ Finset.range (k + 1),
          ((if a = 2 * n + 1 then 1 else 0) + (if a = 0 then 1 else 0)) *
            qOddGe3Stage m (k - a) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [(finite_and_finrank_singularHomology_complexUnitFrame n K a).2]
      exact Nat.mul_le_mul_left _ (hFibBound (k - a)).2
    refine hterm.trans ?_
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_range]
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero]
    change (if 2 * (m + 1) + 1 < k + 1 then qOddGe3Stage m (k - (2 * (m + 1) + 1)) else 0) +
        qOddGe3Stage m k ≤ qOddGe3Stage (m + 1) k
    rw [qOddGe3Stage]
    by_cases hk : 2 * (m + 1) + 1 ≤ k
    · have hlt : 2 * (m + 1) + 1 < k + 1 := by omega
      simp only [hlt, hk, ↓reduceIte]
      omega
    · have hlt : ¬ 2 * (m + 1) + 1 < k + 1 := by omega
      simp only [hlt, hk, ↓reduceIte]
      omega

/-- Product splitting `U(1 + n) ≃ₜ SU(1 + n) × Circle` (`\label{def:sct-usb-u-split}`). -/
def unitaryHomeomorphSpecialUnitaryProdCircle (n : ℕ) :
    unitaryGroup (Fin (1 + n)) ℂ ≃ₜ specialUnitaryGroup (Fin (1 + n)) ℂ × Circle where
  toFun M :=
    (⟨(M * detAdjustDiag n M).1, Matrix.mem_specialUnitaryGroup_iff.2
      ⟨(M * detAdjustDiag n M).2, detAdjustDiag_det n M⟩⟩,
     ⟨(M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det, by
       change (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det ∈ Metric.sphere (0 : ℂ) 1
       rw [mem_sphere_zero_iff_norm]
       have hdetU := det_mem_unitary_of_mem M
       have hc := congrArg Complex.re hdetU.1
       have hsq : ‖(M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det‖ ^ 2 = 1 := by
         simpa [Complex.conj_mul', Complex.normSq_eq_norm_sq, sq] using hc
       nlinarith [norm_nonneg (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det]⟩)
  invFun p :=
    ⟨p.1.1 * Matrix.diagonal (Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ)) (lastIdx n) p.2.1),
      by
        have hp2 : Matrix.diagonal (Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ))
            (lastIdx n) p.2.1) ∈ unitaryGroup (Fin (1 + n)) ℂ := by
          rw [mem_unitaryGroup_iff']
          ext i j
          rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
            Matrix.diagonal_mul_diagonal]
          simp only [Matrix.diagonal_apply, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, Pi.star_apply]
            by_cases hi : i = lastIdx n
            · subst hi
              simp only [Function.update_self, Complex.star_def]
              have hpnorm : ‖(p.2 : ℂ)‖ = 1 := Circle.norm_coe p.2
              rw [Complex.conj_mul', hpnorm]
              simp
            · simp [hi]
          · simp [hij]
        exact Submonoid.mul_mem _ (Matrix.mem_specialUnitaryGroup_iff.1 p.1.2).1 hp2⟩
  left_inv M := Subtype.ext <| by
    have hne := det_ne_zero_of_mem M
    change (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ) *
      (detAdjustDiag n M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ) *
      Matrix.diagonal (Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ)) (lastIdx n)
        (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det) = M.1
    rw [Matrix.mul_assoc]
    have hdiag : (detAdjustDiag n M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ) *
        Matrix.diagonal (Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ)) (lastIdx n)
          (M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det) = 1 := by
      simp only [detAdjustDiag, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        by_cases hi : i = lastIdx n
        · subst hi; simp [inv_mul_cancel₀ hne]
        · simp [hi]
      · simp [hij]
    rw [hdiag, Matrix.mul_one]
  right_inv p := by
    have hdetM : (p.1.1 * Matrix.diagonal (Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ))
        (lastIdx n) p.2.1)).det = p.2.1 := by
      rw [Matrix.det_mul, suToU_det p.1, one_mul, Matrix.det_diagonal]
      rw [Finset.prod_eq_single (lastIdx n)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hne : (p.2 : ℂ) ≠ 0 := Circle.coe_ne_zero p.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext hdetM)
    change p.1.1 * Matrix.diagonal (Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ)) (lastIdx n)
        p.2.1) *
      Matrix.diagonal (Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ)) (lastIdx n)
        ((p.1.1 * Matrix.diagonal (Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ)) (lastIdx n)
          p.2.1)).det)⁻¹) = p.1.1
    rw [hdetM, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i : Fin (1 + n) ↦
        Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ)) (lastIdx n) p.2.1 i *
        Function.update (fun _ : Fin (1 + n) ↦ (1 : ℂ)) (lastIdx n) (p.2.1)⁻¹ i) = 1 := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        by_cases hi : i = lastIdx n
        · subst hi; simp
        · simp [hi]
      · simp [hij]
    rw [hdiag, Matrix.mul_one]
  continuous_toFun :=
    ((continuous_subtype_val.comp
      (continuous_id.mul (continuous_detAdjustDiag n))).subtype_mk _).prodMk
      ((continuous_id.matrix_det.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp continuous_fst).mul ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      by_cases hi : i = lastIdx n
      · subst hi
        simp only [Function.update_self]
        exact continuous_subtype_val.comp continuous_snd
      · simp only [Function.update_of_ne hi]; exact continuous_const
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const

/-- `unitaryHomeomorphSpecialUnitaryProdCircle n` sends `A ∈ SU(1 + n)` to `(A, 1)`
(`\label{lem:sct-usb-u-split-su}`). -/
theorem unitaryHomeomorphSpecialUnitaryProdCircle_su (n : ℕ)
    (A : specialUnitaryGroup (Fin (1 + n)) ℂ) :
    unitaryHomeomorphSpecialUnitaryProdCircle n
        ⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1⟩ = (A, 1) := by
  have hdet : (A : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det = 1 := suToU_det A
  have hDiag : detAdjustDiag n ⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1⟩ = 1 := by
    refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
    simp only [detAdjustDiag, hdet, inv_one, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi : i = lastIdx n
      · subst hi; simp
      · simp [hi]
    · simp [hij]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext hdet)
  change ((⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1⟩ *
      detAdjustDiag n ⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1⟩ :
      unitaryGroup (Fin (1 + n)) ℂ) : Matrix _ _ ℂ) = A.1
  rw [hDiag, mul_one]

end UnitarySpecialUnitary

/-! ### Section 4: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `UnitarySphereBetti`:
1. Exact Betti counts `P(0)=1, P(1)=1, P_SL(1)=0, P_SL(2)=0`.
2. Concrete `SU(2)` homology bounds (`dim_ℚ H_1(SU(2); ℚ) = 0`, `dim_ℚ H_3(SU(2); ℚ) ≤ 1`).
3. Sharpness: `adamsFiberCoverBetti 1 < adamsFiberBetti 1` (`0 < 1`).
(`\label{prop:sct-usb-ground}`) -/
theorem ground_and_sharpness_unitarySphereBetti :
    adamsFiberBetti 0 = 1 ∧
      adamsFiberBetti 1 = 1 ∧
      adamsFiberCoverBetti 1 = 0 ∧
      adamsFiberCoverBetti 2 = 0 ∧
      Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (specialUnitaryGroup (Fin 2) ℂ))) = 0 ∧
      Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 3).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (specialUnitaryGroup (Fin 2) ℂ))) ≤ 1 ∧
      adamsFiberCoverBetti 1 < adamsFiberBetti 1 := by
  have hq0 : qOdd 0 = 1 := by simp [qOdd, qOddStage]
  have hq1 : qOdd 1 = 1 := by simp [qOdd, qOddStage]
  have hqg0 : qOddGe3 0 = 1 := by simp [qOddGe3, qOddGe3Stage]
  have hqg1 : qOddGe3 1 = 0 := by simp [qOddGe3, qOddGe3Stage]
  have hqg2 : qOddGe3 2 = 0 := by simp [qOddGe3, qOddGe3Stage]
  have hP1 : adamsFiberBetti 1 = 1 := by
    simp [adamsFiberBetti, Finset.sum_range_succ, pEven_zero, pEven_one, hq0, hq1]
  have hPSL1 : adamsFiberCoverBetti 1 = 0 := by
    simp [adamsFiberCoverBetti, Finset.sum_range_succ, pEvenGe4_zero, pEvenGe4_one, hqg0, hqg1]
  have hPSL2 : adamsFiberCoverBetti 2 = 0 := by
    simp [adamsFiberCoverBetti, Finset.sum_range_succ, pEvenGe4_zero, pEvenGe4_one, pEvenGe4_two,
      hqg0, hqg1, hqg2]
  have hSU1 := (finite_and_finrank_singularHomology_specialUnitaryGroup (N := 2) (by omega) ℚ 1).2
  have hSU3 := (finite_and_finrank_singularHomology_specialUnitaryGroup (N := 2) (by omega) ℚ 3).2
  have hqS1 : qOddGe3Stage 1 1 = 0 := by simp [qOddGe3Stage]
  have hqS3 : qOddGe3Stage 1 3 = 1 := by simp [qOddGe3Stage]
  rw [show 2 - 1 = 1 by omega, hqS1] at hSU1
  rw [show 2 - 1 = 1 by omega, hqS3] at hSU3
  exact ⟨adamsFiberBetti_zero, hP1, hPSL1, hPSL2, Nat.le_zero.1 hSU1, hSU3, by omega⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti
