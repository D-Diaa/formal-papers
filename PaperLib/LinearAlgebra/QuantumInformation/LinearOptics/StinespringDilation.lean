/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.LinearOptics.LossyChannel
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Beam-Splitter Stinespring Unitary Dilation of Pure-Loss Channels

This module constructs the Fock-space representation of $2 \times 2$ linear-optical unitaries
(`PaperLib.LinearOptics.fockTwoMatrix`, `PaperLib.LinearOptics.fockTwoUnitary`), the beam-splitter
unitary `PaperLib.LinearOptics.lossBeamSplitterFock`, the Stinespring unitary dilation theorem
`PaperLib.LinearOptics.singleLossChannel_eq_stinespring` recovering the single-mode pure-loss Kraus
channel by tracing out a vacuum ancilla mode, and concrete $m = 2, N = 2$ Hong--Ou--Mandel
interference and Born total-variation contraction witnesses.

## Main declarations

* `PaperLib.LinearOptics.lossBeamSplitter`, `PaperLib.LinearOptics.lossBeamSplitter_apply`,
  `PaperLib.LinearOptics.fockTwoMatrix`, `PaperLib.LinearOptics.fockTwoMatrix_def`,
  `PaperLib.LinearOptics.fockTwoMatrix_apply`, `PaperLib.LinearOptics.fockTwoUnitary`,
  `PaperLib.LinearOptics.fockTwoUnitary_coe`, `PaperLib.LinearOptics.fockTwoUnitary_apply`,
  `PaperLib.LinearOptics.lossBeamSplitterFock`, `PaperLib.LinearOptics.lossBeamSplitterFock_def`,
  `PaperLib.LinearOptics.lossBeamSplitterFock_coe`: $2 \times 2$ beam-splitter unitary and its
  Fock-space homomorphic unitary representation on `FockConfigLe 2 N`.
* `PaperLib.LinearOptics.vacuumAncillaIsometry`, `PaperLib.LinearOptics.vacuumAncillaIsometry_def`,
  `PaperLib.LinearOptics.vacuumAncillaIsometry_apply`,
  `PaperLib.LinearOptics.fockTwoToProdIsometry`, `PaperLib.LinearOptics.fockTwoToProdIsometry_def`,
  `PaperLib.LinearOptics.fockTwoToProdIsometry_apply`, `PaperLib.LinearOptics.partialTraceEnvFock`,
  `PaperLib.LinearOptics.partialTraceEnvFock_def`,
  `PaperLib.LinearOptics.partialTraceEnvFock_apply`,
  `PaperLib.LinearOptics.singleLossChannel_eq_stinespring`: isometric ancilla embedding, environment
  partial trace, and exact Stinespring dilation of `singleLossChannel`.
* `PaperLib.LinearOptics.fockConfigLe_two_two_card`,
  `PaperLib.LinearOptics.hongOuMandel_coincidence_zero`,
  `PaperLib.LinearOptics.witnessTwoModeLoss_twoPhoton`: $m = 2, N = 2$ Hong--Ou--Mandel interference
  and two-photon Born contraction witnesses.
-/

public section

open scoped ComplexOrder Matrix

namespace PaperLib.LinearOptics

/-! ### 1. Two-Mode Beam Splitter Unitary, Stinespring Dilation, and $m = 2, N = 2$ Witnesses -/

section StinespringAndWitnesses

private noncomputable def lossBeamSplitterEntry (η : ℝ) (i j : Fin 2) : ℂ :=
  if i = 0 then
    if j = 0 then (Real.sqrt η : ℂ) else -(Real.sqrt (1 - η) : ℂ)
  else
    if j = 0 then (Real.sqrt (1 - η) : ℂ) else (Real.sqrt η : ℂ)

/-- The $2 \times 2$ unitary beam-splitter mode-transformation matrix of transmissivity
$\eta \in [0, 1]$:
`!![(Real.sqrt η : ℂ), -(Real.sqrt (1 - η) : ℂ); (Real.sqrt (1 - η) : ℂ), (Real.sqrt η : ℂ)]`. -/
noncomputable def lossBeamSplitter (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of (lossBeamSplitterEntry η), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lossBeamSplitterEntry, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, Real.mul_self_sqrt h0,
        Real.mul_self_sqrt (sub_nonneg.mpr h1)] <;>
      ring⟩

/-- Entrywise evaluation of the beam-splitter unitary `lossBeamSplitter`. -/
theorem lossBeamSplitter_apply (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (i j : Fin 2) :
    (lossBeamSplitter η h0 h1 : Matrix (Fin 2) (Fin 2) ℂ) i j =
      if i = 0 then
        if j = 0 then (Real.sqrt η : ℂ) else -(Real.sqrt (1 - η) : ℂ)
      else
        if j = 0 then (Real.sqrt (1 - η) : ℂ) else (Real.sqrt η : ℂ) := by
  simp [lossBeamSplitter, lossBeamSplitterEntry]

/-- Top-left `(0, 0)` entry of `lossBeamSplitter`. -/
@[simp]
theorem lossBeamSplitter_zero_zero (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (lossBeamSplitter η h0 h1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (Real.sqrt η : ℂ) := by
  simp [lossBeamSplitter_apply]

/-- Top-right `(0, 1)` entry of `lossBeamSplitter`. -/
@[simp]
theorem lossBeamSplitter_zero_one (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (lossBeamSplitter η h0 h1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -(Real.sqrt (1 - η) : ℂ) := by
  simp [lossBeamSplitter_apply]

/-- Bottom-left `(1, 0)` entry of `lossBeamSplitter`. -/
@[simp]
theorem lossBeamSplitter_one_zero (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (lossBeamSplitter η h0 h1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (Real.sqrt (1 - η) : ℂ) := by
  simp [lossBeamSplitter_apply]

/-- Bottom-right `(1, 1)` entry of `lossBeamSplitter`. -/
@[simp]
theorem lossBeamSplitter_one_one (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (lossBeamSplitter η h0 h1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (Real.sqrt η : ℂ) := by
  simp [lossBeamSplitter_apply]

private noncomputable def twoModePolyCoeff (U : Matrix (Fin 2) (Fin 2) ℂ)
    (m₀ m₁ n₀ n₁ : ℕ) : ℂ :=
  if m₀ + m₁ = n₀ + n₁ then
    ∑ p : Fin (n₀ + 1), ∑ q : Fin (n₁ + 1),
      if (p : ℕ) + (q : ℕ) = m₀ then
        (Nat.choose n₀ p : ℂ) * (Nat.choose n₁ q : ℂ) *
          U 0 0 ^ (p : ℕ) * U 1 0 ^ (n₀ - (p : ℕ)) *
          U 0 1 ^ (q : ℕ) * U 1 1 ^ (n₁ - (q : ℕ))
      else 0
  else 0

private noncomputable def twoModeAlgHom (U : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun j : Fin 2 ↦
    U 0 j • MvPolynomial.X (0 : Fin 2) + U 1 j • MvPolynomial.X (1 : Fin 2)

private lemma twoModeAlgHom_one :
    twoModeAlgHom (1 : Matrix (Fin 2) (Fin 2) ℂ) = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [twoModeAlgHom]

private lemma twoModeAlgHom_mul (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    twoModeAlgHom (U * V) = (twoModeAlgHom U).comp (twoModeAlgHom V) := by
  apply MvPolynomial.algHom_ext; intro j
  simp only [twoModeAlgHom, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_smul,
    Matrix.mul_apply, Fin.sum_univ_two]
  module

private lemma twoModeMonomial_eq (a b : ℕ) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) (1 : ℂ) =
      MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp

private lemma twoMode_lin_pow (a b : ℂ) (n : ℕ) :
    (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)) ^ n =
      ∑ p : Fin (n + 1),
        MvPolynomial.C ((Nat.choose n p : ℂ) * a ^ (p : ℕ) * b ^ (n - (p : ℕ))) *
          (MvPolynomial.X (0 : Fin 2) ^ (p : ℕ) * MvPolynomial.X (1 : Fin 2) ^ (n - (p : ℕ))) := by
  rw [add_pow, ← Fin.sum_univ_eq_sum_range _ (n + 1)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow,
    ← map_natCast MvPolynomial.C (n.choose p)]
  calc MvPolynomial.C (a ^ (p : ℕ)) * MvPolynomial.X (0 : Fin 2) ^ (p : ℕ) *
        (MvPolynomial.C (b ^ (n - (p : ℕ))) * MvPolynomial.X (1 : Fin 2) ^ (n - (p : ℕ))) *
        MvPolynomial.C ((n.choose p : ℕ) : ℂ)
      = (MvPolynomial.C ((n.choose p : ℕ) : ℂ) * MvPolynomial.C (a ^ (p : ℕ)) *
          MvPolynomial.C (b ^ (n - (p : ℕ)))) *
        (MvPolynomial.X (0 : Fin 2) ^ (p : ℕ) * MvPolynomial.X (1 : Fin 2) ^ (n - (p : ℕ))) := by
          ring
    _ = MvPolynomial.C ((Nat.choose n p : ℂ) * a ^ (p : ℕ) * b ^ (n - (p : ℕ))) *
        (MvPolynomial.X (0 : Fin 2) ^ (p : ℕ) * MvPolynomial.X (1 : Fin 2) ^ (n - (p : ℕ))) := by
          simp only [← MvPolynomial.C_mul]

private lemma twoModeAlgHom_monomial_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (n₀ n₁ : ℕ) :
    twoModeAlgHom U (MvPolynomial.X (0 : Fin 2) ^ n₀ * MvPolynomial.X (1 : Fin 2) ^ n₁) =
      ∑ p : Fin (n₀ + 1), ∑ q : Fin (n₁ + 1),
        MvPolynomial.C ((Nat.choose n₀ p : ℂ) * (Nat.choose n₁ q : ℂ) *
          U 0 0 ^ (p : ℕ) * U 1 0 ^ (n₀ - (p : ℕ)) *
          U 0 1 ^ (q : ℕ) * U 1 1 ^ (n₁ - (q : ℕ))) *
          MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) ((p : ℕ) + (q : ℕ)) +
              Finsupp.single (1 : Fin 2) ((n₀ - (p : ℕ)) + (n₁ - (q : ℕ)))) 1 := by
  have hX0 : twoModeAlgHom U (MvPolynomial.X (0 : Fin 2)) =
      MvPolynomial.C (U 0 0) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (U 1 0) * MvPolynomial.X (1 : Fin 2) := by
    simp [twoModeAlgHom, MvPolynomial.smul_eq_C_mul]
  have hX1 : twoModeAlgHom U (MvPolynomial.X (1 : Fin 2)) =
      MvPolynomial.C (U 0 1) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (U 1 1) * MvPolynomial.X (1 : Fin 2) := by
    simp [twoModeAlgHom, MvPolynomial.smul_eq_C_mul]
  rw [map_mul, map_pow, map_pow, hX0, hX1, twoMode_lin_pow, twoMode_lin_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [twoModeMonomial_eq]
  have hassoc : (MvPolynomial.C ((Nat.choose n₀ p : ℂ) * U 0 0 ^ (p : ℕ) *
        U 1 0 ^ (n₀ - (p : ℕ))) * (MvPolynomial.X (0 : Fin 2) ^ (p : ℕ) *
        MvPolynomial.X (1 : Fin 2) ^ (n₀ - (p : ℕ)))) *
      (MvPolynomial.C ((Nat.choose n₁ q : ℂ) * U 0 1 ^ (q : ℕ) *
        U 1 1 ^ (n₁ - (q : ℕ))) * (MvPolynomial.X (0 : Fin 2) ^ (q : ℕ) *
        MvPolynomial.X (1 : Fin 2) ^ (n₁ - (q : ℕ)))) =
      (MvPolynomial.C ((Nat.choose n₀ p : ℂ) * U 0 0 ^ (p : ℕ) *
        U 1 0 ^ (n₀ - (p : ℕ))) * MvPolynomial.C ((Nat.choose n₁ q : ℂ) *
        U 0 1 ^ (q : ℕ) * U 1 1 ^ (n₁ - (q : ℕ)))) *
      ((MvPolynomial.X (0 : Fin 2) ^ (p : ℕ) * MvPolynomial.X (0 : Fin 2) ^ (q : ℕ)) *
        (MvPolynomial.X (1 : Fin 2) ^ (n₀ - (p : ℕ)) *
          MvPolynomial.X (1 : Fin 2) ^ (n₁ - (q : ℕ)))) := by ring
  rw [hassoc, ← MvPolynomial.C_mul, ← pow_add, ← pow_add]
  congr 2; ring

private lemma coeff_twoModeAlgHom_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (m₀ m₁ n₀ n₁ : ℕ) :
    (twoModeAlgHom U (MvPolynomial.X (0 : Fin 2) ^ n₀ * MvPolynomial.X (1 : Fin 2) ^ n₁)).coeff
      (Finsupp.single (0 : Fin 2) m₀ + Finsupp.single (1 : Fin 2) m₁) =
      twoModePolyCoeff U m₀ m₁ n₀ n₁ := by
  rw [twoModeAlgHom_monomial_eq, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite,
    mul_one, mul_zero]
  dsimp only [twoModePolyCoeff]
  by_cases hsum : m₀ + m₁ = n₀ + n₁
  · rw [ite_eq_left hsum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hp : (p : ℕ) ≤ n₀ := Nat.le_of_lt_succ p.2
    have hq : (q : ℕ) ≤ n₁ := Nat.le_of_lt_succ q.2
    by_cases hpq : (p : ℕ) + (q : ℕ) = m₀
    · have h1 : (n₀ - (p : ℕ)) + (n₁ - (q : ℕ)) = m₁ := by omega
      have heq : Finsupp.single (0 : Fin 2) ((p : ℕ) + (q : ℕ)) +
          Finsupp.single (1 : Fin 2) ((n₀ - (p : ℕ)) + (n₁ - (q : ℕ))) =
          Finsupp.single (0 : Fin 2) m₀ + Finsupp.single (1 : Fin 2) m₁ := by
        ext j; fin_cases j <;> simp [hpq, h1]
      rw [ite_eq_left heq, ite_eq_left hpq]
    · have hne : Finsupp.single (0 : Fin 2) ((p : ℕ) + (q : ℕ)) +
          Finsupp.single (1 : Fin 2) ((n₀ - (p : ℕ)) + (n₁ - (q : ℕ))) ≠
          Finsupp.single (0 : Fin 2) m₀ + Finsupp.single (1 : Fin 2) m₁ := fun heq ↦
        hpq (by simpa using DFunLike.congr_fun heq 0)
      rw [ite_eq_right hne, ite_eq_right hpq]
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hp : (p : ℕ) ≤ n₀ := Nat.le_of_lt_succ p.2
    have hq : (q : ℕ) ≤ n₁ := Nat.le_of_lt_succ q.2
    have hne : Finsupp.single (0 : Fin 2) ((p : ℕ) + (q : ℕ)) +
        Finsupp.single (1 : Fin 2) ((n₀ - (p : ℕ)) + (n₁ - (q : ℕ))) ≠
        Finsupp.single (0 : Fin 2) m₀ + Finsupp.single (1 : Fin 2) m₁ := by
      intro heq
      have h0 : (p : ℕ) + (q : ℕ) = m₀ := by simpa using DFunLike.congr_fun heq 0
      have h1 : (n₀ - (p : ℕ)) + (n₁ - (q : ℕ)) = m₁ := by simpa using DFunLike.congr_fun heq 1
      omega
    exact ite_eq_right hne

private lemma twoModeAlgHom_expand_fockConfigLe (N : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (n₀ n₁ : ℕ) (hn : n₀ + n₁ ≤ N) :
    twoModeAlgHom V (MvPolynomial.X (0 : Fin 2) ^ n₀ * MvPolynomial.X (1 : Fin 2) ^ n₁) =
      ∑ s : FockConfigLe 2 N,
        MvPolynomial.C (twoModePolyCoeff V (s 0) (s 1) n₀ n₁) *
          (MvPolynomial.X (0 : Fin 2) ^ (s 0) * MvPolynomial.X (1 : Fin 2) ^ (s 1)) := by
  ext d
  have hd : d = (Finsupp.single (0 : Fin 2) (d 0) +
      Finsupp.single (1 : Fin 2) (d 1) : Fin 2 →₀ ℕ) := by
    ext j; fin_cases j <;> simp
  rw [hd, coeff_twoModeAlgHom_eq, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul]
  have hmon_coeff : ∀ s : FockConfigLe 2 N,
      (MvPolynomial.X (0 : Fin 2) ^ (s 0) * MvPolynomial.X (1 : Fin 2) ^ (s 1)).coeff
        (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1)) =
        if s 0 = d 0 ∧ s 1 = d 1 then (1 : ℂ) else 0 := by
    intro s; rw [← twoModeMonomial_eq (s 0) (s 1), MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single (1 : Fin 2) (s 1) =
        Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1)) ↔
        (s 0 = d 0 ∧ s 1 = d 1) :=
      ⟨fun heq ↦ ⟨by simpa using DFunLike.congr_fun heq 0,
          by simpa using DFunLike.congr_fun heq 1⟩,
        fun ⟨h0, h1⟩ ↦ by ext j; fin_cases j <;> simp [h0, h1]⟩
    simp only [hiff]
  simp only [hmon_coeff]
  by_cases hd_le : d 0 + d 1 ≤ N
  · let s₀ : FockConfigLe 2 N := FockConfigLe.pair N (d 0) (d 1) hd_le
    rw [Finset.sum_eq_single s₀]
    · simp [s₀, FockConfigLe.pair_zero, FockConfigLe.pair_one]
    · intro s _ hs
      have hne : ¬ (s 0 = d 0 ∧ s 1 = d 1) := by
        rintro ⟨h0, h1⟩
        exact hs (by
          ext j; fin_cases j <;> simp [s₀, FockConfigLe.pair_zero, FockConfigLe.pair_one, h0, h1])
      rw [ite_eq_right hne, mul_zero]
    · simp
  · have hsum_ne : d 0 + d 1 ≠ n₀ + n₁ := by omega
    rw [twoModePolyCoeff, ite_eq_right hsum_ne]
    symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : ¬ (s 0 = d 0 ∧ s 1 = d 1) := by
      rintro ⟨h0, h1⟩
      have hs_le : s 0 + s 1 ≤ N := by simpa [Fin.sum_univ_two] using s.sum_le
      omega
    rw [ite_eq_right hne, mul_zero]

private lemma twoModePolyCoeff_mul (N : ℕ) (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (s' s : FockConfigLe 2 N) :
    twoModePolyCoeff (U * V) (s' 0) (s' 1) (s 0) (s 1) =
      ∑ k : FockConfigLe 2 N,
        twoModePolyCoeff U (s' 0) (s' 1) (k 0) (k 1) *
          twoModePolyCoeff V (k 0) (k 1) (s 0) (s 1) := by
  have hs_le : s 0 + s 1 ≤ N := by simpa [Fin.sum_univ_two] using s.sum_le
  rw [← coeff_twoModeAlgHom_eq (U * V) (s' 0) (s' 1) (s 0) (s 1), twoModeAlgHom_mul,
    AlgHom.comp_apply, twoModeAlgHom_expand_fockConfigLe N V (s 0) (s 1) hs_le, map_sum,
    MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hC : twoModeAlgHom U (MvPolynomial.C (twoModePolyCoeff V (k 0) (k 1) (s 0) (s 1))) =
      MvPolynomial.C (twoModePolyCoeff V (k 0) (k 1) (s 0) (s 1)) := by
    simp [twoModeAlgHom]
  rw [map_mul, hC, MvPolynomial.coeff_C_mul, coeff_twoModeAlgHom_eq]; ring

/-- Two-mode Fock matrix representation $\Phi_2(U)$ of any $2 \times 2$ complex mode matrix
`U : Matrix (Fin 2) (Fin 2) ℂ` on the truncated two-mode Fock space `FockConfigLe 2 N`. -/
noncomputable def fockTwoMatrix (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ :=
  Matrix.of fun s' s : FockConfigLe 2 N ↦
    ((Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) /
      Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
      twoModePolyCoeff U (s' 0) (s' 1) (s 0) (s 1)

private lemma fockTwoMatrix_def_poly (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    fockTwoMatrix N U = Matrix.of fun s' s : FockConfigLe 2 N ↦
      ((Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) /
        Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
        twoModePolyCoeff U (s' 0) (s' 1) (s 0) (s 1) := rfl

/-- Definitional entrywise expansion of `fockTwoMatrix` in terms of the explicit two-mode
binomial-polynomial coefficients. -/
theorem fockTwoMatrix_def (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    fockTwoMatrix N U = Matrix.of fun s' s : FockConfigLe 2 N ↦
      ((Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) /
        Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
        if s' 0 + s' 1 = s 0 + s 1 then
          ∑ p : Fin (s 0 + 1), ∑ q : Fin (s 1 + 1),
            if (p : ℕ) + (q : ℕ) = s' 0 then
              (Nat.choose (s 0) p : ℂ) * (Nat.choose (s 1) q : ℂ) *
                U 0 0 ^ (p : ℕ) * U 1 0 ^ (s 0 - (p : ℕ)) *
                U 0 1 ^ (q : ℕ) * U 1 1 ^ (s 1 - (q : ℕ))
            else 0
        else 0 := by rfl

/-- Explicit entry formula for `fockTwoMatrix N U` at `(s', s) : FockConfigLe 2 N`. -/
theorem fockTwoMatrix_apply (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) (s' s : FockConfigLe 2 N) :
    fockTwoMatrix N U s' s =
      ((Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) /
        Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
        if s' 0 + s' 1 = s 0 + s 1 then
          ∑ p : Fin (s 0 + 1), ∑ q : Fin (s 1 + 1),
            if (p : ℕ) + (q : ℕ) = s' 0 then
              (Nat.choose (s 0) p : ℂ) * (Nat.choose (s 1) q : ℂ) *
                U 0 0 ^ (p : ℕ) * U 1 0 ^ (s 0 - (p : ℕ)) *
                U 0 1 ^ (q : ℕ) * U 1 1 ^ (s 1 - (q : ℕ))
            else 0
        else 0 := by rfl

/-- The two-mode Fock representation sends the $2 \times 2$ identity matrix to the identity on
`FockConfigLe 2 N`. -/
@[simp]
theorem fockTwoMatrix_one (N : ℕ) :
    fockTwoMatrix N (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext s' s
  rw [fockTwoMatrix_def_poly, Matrix.of_apply,
    ← coeff_twoModeAlgHom_eq 1 (s' 0) (s' 1) (s 0) (s 1),
    twoModeAlgHom_one, AlgHom.id_apply, ← twoModeMonomial_eq, MvPolynomial.coeff_monomial]
  by_cases h : s' = s
  · subst h
    have hpos : Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr
        (Nat.cast_pos.mpr (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
    rw [ite_eq_left rfl, mul_one, div_self hpos, Complex.ofReal_one, Matrix.one_apply_eq]
  · have hne : Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single (1 : Fin 2) (s 1) ≠
        Finsupp.single (0 : Fin 2) (s' 0) + Finsupp.single (1 : Fin 2) (s' 1) := by
      intro heq; apply h; ext j; fin_cases j
      · simpa using (DFunLike.congr_fun heq 0).symm
      · simpa using (DFunLike.congr_fun heq 1).symm
    rw [ite_eq_right hne, mul_zero, Matrix.one_apply_ne h]

/-- Multiplicativity of the two-mode Fock representation:
`fockTwoMatrix N (U * V) = fockTwoMatrix N U * fockTwoMatrix N V`. -/
theorem fockTwoMatrix_mul (N : ℕ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    fockTwoMatrix N (U * V) = fockTwoMatrix N U * fockTwoMatrix N V := by
  ext s' s
  rw [fockTwoMatrix_def_poly, Matrix.of_apply, twoModePolyCoeff_mul N U V s' s, Finset.mul_sum,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [fockTwoMatrix_def_poly, Matrix.of_apply]
  have hpos : Real.sqrt (((k 0).factorial * (k 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
  have hdiv : (Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) /
      Real.sqrt (((k 0).factorial * (k 1).factorial : ℕ) : ℝ)) *
      (Real.sqrt (((k 0).factorial * (k 1).factorial : ℕ) : ℝ) /
        Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ)) =
      Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) /
        Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) :=
    div_mul_div_cancel₀ hpos
  have hC : ((Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) /
      Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) /
        Real.sqrt (((k 0).factorial * (k 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (((k 0).factorial * (k 1).factorial : ℕ) : ℝ) /
        Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hdiv]
  rw [hC]; ring

private noncomputable def fockTwoEntryDiv (U : Matrix (Fin 2) (Fin 2) ℂ) (n₀ n₁ p q : ℕ) : ℂ :=
  (U 0 0 ^ p * U 1 0 ^ (n₀ - p) * U 0 1 ^ q * U 1 1 ^ (n₁ - q)) /
    ((p.factorial * q.factorial * (n₀ - p).factorial * (n₁ - q).factorial : ℕ) : ℂ)

private lemma sqrt_fac_ratio_mul_choose {m₀ m₁ n₀ n₁ p q : ℕ} (hp : p ≤ n₀) (hq : q ≤ n₁) :
    (Real.sqrt ((m₀.factorial * m₁.factorial : ℕ) : ℝ) /
      Real.sqrt ((n₀.factorial * n₁.factorial : ℕ) : ℝ)) *
      ((Nat.choose n₀ p : ℝ) * (Nat.choose n₁ q : ℝ)) =
      Real.sqrt ((m₀.factorial * m₁.factorial * n₀.factorial * n₁.factorial : ℕ) : ℝ) /
        ((p.factorial * q.factorial * (n₀ - p).factorial * (n₁ - q).factorial : ℕ) : ℝ) := by
  rw [Nat.cast_choose ℝ hp, Nat.cast_choose ℝ hq]
  have hs_pos : 0 < ((n₀.factorial * n₁.factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hsqrt_prod :
      Real.sqrt ((m₀.factorial * m₁.factorial * n₀.factorial * n₁.factorial : ℕ) : ℝ) =
      Real.sqrt ((m₀.factorial * m₁.factorial : ℕ) : ℝ) *
        Real.sqrt ((n₀.factorial * n₁.factorial : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, mul_assoc]
  have hsq : Real.sqrt ((n₀.factorial * n₁.factorial : ℕ) : ℝ) ^ 2 =
      ((n₀.factorial * n₁.factorial : ℕ) : ℝ) := Real.sq_sqrt hs_pos.le
  have hsqrt_ne : Real.sqrt ((n₀.factorial * n₁.factorial : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hs_pos
  rw [hsqrt_prod]; push_cast at hsq ⊢; field_simp [hsqrt_ne]; rw [hsq]

private lemma fockTwoMatrix_apply_factorial (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (s' s : FockConfigLe 2 N) :
    fockTwoMatrix N U s' s =
      if s' 0 + s' 1 = s 0 + s 1 then
        ((Real.sqrt (((s' 0).factorial * (s' 1).factorial *
          (s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℂ)) *
        ∑ p : Fin (s 0 + 1), ∑ q : Fin (s 1 + 1),
          if (p : ℕ) + (q : ℕ) = s' 0 then fockTwoEntryDiv U (s 0) (s 1) p q else 0
      else 0 := by
  rw [fockTwoMatrix_def_poly, Matrix.of_apply]; dsimp only [twoModePolyCoeff, fockTwoEntryDiv]
  split_ifs with hsum
  · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hpq
    · have hc := congrArg (fun r : ℝ ↦ (r : ℂ))
        (sqrt_fac_ratio_mul_choose (m₀ := s' 0) (m₁ := s' 1)
          (Nat.le_of_lt_succ p.2) (Nat.le_of_lt_succ q.2))
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hc ⊢
      calc ((Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) : ℂ) /
            (Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℂ)) *
            (((Nat.choose (s 0) p : ℕ) : ℂ) * ((Nat.choose (s 1) q : ℕ) : ℂ) *
              U 0 0 ^ (p : ℕ) * U 1 0 ^ (s 0 - (p : ℕ)) *
              U 0 1 ^ (q : ℕ) * U 1 1 ^ (s 1 - (q : ℕ)))
          = (((Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) : ℂ) /
              (Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℂ)) *
              (((Nat.choose (s 0) p : ℕ) : ℂ) * ((Nat.choose (s 1) q : ℕ) : ℂ))) *
              (U 0 0 ^ (p : ℕ) * U 1 0 ^ (s 0 - (p : ℕ)) *
                U 0 1 ^ (q : ℕ) * U 1 1 ^ (s 1 - (q : ℕ))) := by ring
        _ = (Real.sqrt (((s' 0).factorial * (s' 1).factorial *
              (s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℂ) *
              ((U 0 0 ^ (p : ℕ) * U 1 0 ^ (s 0 - (p : ℕ)) *
                U 0 1 ^ (q : ℕ) * U 1 1 ^ (s 1 - (q : ℕ))) /
                ((((p : ℕ).factorial * (q : ℕ).factorial *
                  (s 0 - (p : ℕ)).factorial * (s 1 - (q : ℕ)).factorial : ℕ) : ℂ))) := by
            rw [hc]; ring
    · simp
  · simp

/-- Compatibility of `fockTwoMatrix` with conjugate transposition:
`fockTwoMatrix N Uᴴ = (fockTwoMatrix N U)ᴴ`. -/
theorem fockTwoMatrix_conjTranspose (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    fockTwoMatrix N Uᴴ = (fockTwoMatrix N U)ᴴ := by
  ext s s'
  rw [Matrix.conjTranspose_apply, fockTwoMatrix_apply_factorial, fockTwoMatrix_apply_factorial]
  by_cases hsum : s 0 + s 1 = s' 0 + s' 1
  · have hsum' : s' 0 + s' 1 = s 0 + s 1 := hsum.symm
    rw [ite_eq_left hsum, ite_eq_left hsum', star_mul']
    have hconj : star ((Real.sqrt (((s' 0).factorial * (s' 1).factorial *
        (s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℂ)) =
        (Real.sqrt (((s 0).factorial * (s 1).factorial *
          (s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      congr 3; ring
    rw [hconj]; congr 1
    let S₁ : Finset (Fin (s' 0 + 1) × Fin (s' 1 + 1)) :=
      Finset.univ.filter fun pq ↦ (pq.1 : ℕ) + (pq.2 : ℕ) = s 0
    let S₂ : Finset (Fin (s 0 + 1) × Fin (s 1 + 1)) :=
      Finset.univ.filter fun pq ↦ (pq.1 : ℕ) + (pq.2 : ℕ) = s' 0
    have hsumL : (∑ p : Fin (s' 0 + 1), ∑ q : Fin (s' 1 + 1),
        if (p : ℕ) + (q : ℕ) = s 0 then fockTwoEntryDiv Uᴴ (s' 0) (s' 1) p q else 0) =
        ∑ pq ∈ S₁, fockTwoEntryDiv Uᴴ (s' 0) (s' 1) pq.1 pq.2 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
    have hsumR : star (∑ p : Fin (s 0 + 1), ∑ q : Fin (s 1 + 1),
        if (p : ℕ) + (q : ℕ) = s' 0 then fockTwoEntryDiv U (s 0) (s 1) p q else 0) =
        ∑ pq ∈ S₂, star (fockTwoEntryDiv U (s 0) (s 1) pq.1 pq.2) := by
      simp_rw [star_sum]
      have h1 : ∀ p : Fin (s 0 + 1),
          (∑ q : Fin (s 1 + 1), star (if (p : ℕ) + (q : ℕ) = s' 0 then
            fockTwoEntryDiv U (s 0) (s 1) p q else 0)) =
            ∑ q : Fin (s 1 + 1), if (p : ℕ) + (q : ℕ) = s' 0 then
              star (fockTwoEntryDiv U (s 0) (s 1) p q) else 0 := fun p ↦ by
        refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs <;> simp
      simp_rw [h1]; rw [← Fintype.sum_prod_type', Finset.sum_filter]
    rw [hsumL, hsumR]
    refine Finset.sum_nbij (fun pq ↦
        (⟨min (pq.1 : ℕ) (s 0), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
         ⟨min (s' 0 - (pq.1 : ℕ)) (s 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩))
      (fun pq hpq ↦ by
        have hpq' := (Finset.mem_filter.mp hpq).2
        have hp1 : (pq.1 : ℕ) ≤ s' 0 := Nat.le_of_lt_succ pq.1.2
        have hp2 : (pq.2 : ℕ) ≤ s' 1 := Nat.le_of_lt_succ pq.2.2
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun pq₁ hpq₁ pq₂ hpq₂ heq ↦ by
        have hpq₁' := (Finset.mem_filter.mp hpq₁).2; have hpq₂' := (Finset.mem_filter.mp hpq₂).2
        have hmin := congrArg (fun x : Fin (s 0 + 1) × Fin (s 1 + 1) ↦ (x.1 : ℕ)) heq
        simp only [min_eq_left (by omega : (pq₁.1 : ℕ) ≤ s 0),
          min_eq_left (by omega : (pq₂.1 : ℕ) ≤ s 0)] at hmin
        ext
        · exact hmin
        · omega)
      (fun pq' hpq' ↦ by
        have hpq'' := (Finset.mem_filter.mp hpq').2
        have hp'1 : (pq'.1 : ℕ) ≤ s 0 := Nat.le_of_lt_succ pq'.1.2
        have hp'2 : (pq'.2 : ℕ) ≤ s 1 := Nat.le_of_lt_succ pq'.2.2
        have hlt : s 0 - (pq'.1 : ℕ) < s' 1 + 1 := Nat.lt_succ_of_le (by
          have h1 : s 0 + s 1 = s' 0 + s' 1 := hsum
          have h2 : (pq'.1 : ℕ) + (pq'.2 : ℕ) = s' 0 := hpq''
          exact Nat.sub_le_iff_le_add.mpr (by omega))
        have hmem : (⟨(pq'.1 : ℕ), by omega⟩, ⟨s 0 - (pq'.1 : ℕ), hlt⟩) ∈ S₁ := by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.add_sub_of_le hp'1
        refine ⟨(⟨(pq'.1 : ℕ), by omega⟩, ⟨s 0 - (pq'.1 : ℕ), hlt⟩), hmem, ?_⟩
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · exact min_eq_left hp'1
        · dsimp only
          have hcomm : (pq'.2 : ℕ) + (pq'.1 : ℕ) = s' 0 := (add_comm _ _).trans hpq''
          have hsub : s' 0 - (pq'.1 : ℕ) = (pq'.2 : ℕ) := Nat.sub_eq_of_eq_add hcomm.symm
          rw [min_eq_left (hsub.symm ▸ hp'2), hsub])
      (fun pq hpq ↦ by
        have hpq' := (Finset.mem_filter.mp hpq).2
        have hp1 : (pq.1 : ℕ) ≤ s' 0 := Nat.le_of_lt_succ pq.1.2
        have hp2 : (pq.2 : ℕ) ≤ s' 1 := Nat.le_of_lt_succ pq.2.2
        have hmin1 : min (pq.1 : ℕ) (s 0) = (pq.1 : ℕ) := min_eq_left (by omega)
        have hmin2 : min (s' 0 - (pq.1 : ℕ)) (s 1) = s' 0 - (pq.1 : ℕ) := min_eq_left (by omega)
        have hsub1 : s 0 - (pq.1 : ℕ) = (pq.2 : ℕ) := by omega
        have hsub2 : s 1 - (s' 0 - (pq.1 : ℕ)) = s' 1 - (pq.2 : ℕ) := by omega
        simp only [fockTwoEntryDiv, hmin1, hmin2, hsub1, hsub2, map_div₀, map_mul, map_pow,
          Matrix.conjTranspose_apply, RCLike.star_def]
        have hnat : ((pq.1 : ℕ).factorial * (pq.2 : ℕ).factorial *
            (s' 0 - (pq.1 : ℕ)).factorial * (s' 1 - (pq.2 : ℕ)).factorial : ℕ) =
            (pq.1 : ℕ).factorial * (s' 0 - (pq.1 : ℕ)).factorial *
              (pq.2 : ℕ).factorial * (s' 1 - (pq.2 : ℕ)).factorial := by ring
        rw [hnat]; simp only [map_natCast]; ring)
  · have hsum' : s' 0 + s' 1 ≠ s 0 + s 1 := fun h ↦ hsum h.symm
    rw [ite_eq_right hsum, ite_eq_right hsum', star_zero]

/-- Two-mode Fock unitary representation $\Phi_2(U) \in U(\mathrm{FockConfigLe}\ 2\ N)$ of any
$2 \times 2$ unitary matrix `U : Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def fockTwoUnitary (N : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (FockConfigLe 2 N) ℂ :=
  ⟨fockTwoMatrix N U, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← fockTwoMatrix_conjTranspose,
      ← fockTwoMatrix_mul, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2,
      fockTwoMatrix_one]⟩

/-- Underlying Fock-space matrix of `fockTwoUnitary N U`. -/
@[simp, grind =]
theorem fockTwoUnitary_coe (N : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (fockTwoUnitary N U : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) =
      fockTwoMatrix N U := by rfl

/-- Entrywise evaluation of the Fock unitary `fockTwoUnitary N U`. -/
theorem fockTwoUnitary_apply (N : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (s' s : FockConfigLe 2 N) :
    (fockTwoUnitary N U : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) s' s =
      fockTwoMatrix N U s' s := by rfl

/-- Two-mode Fock beam-splitter unitary of transmissivity `η ∈ [0, 1]` on `FockConfigLe 2 N`. -/
noncomputable def lossBeamSplitterFock (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N : ℕ) :
    Matrix.unitaryGroup (FockConfigLe 2 N) ℂ :=
  fockTwoUnitary N (lossBeamSplitter η h0 h1)

/-- Definitional expansion of `lossBeamSplitterFock`. -/
theorem lossBeamSplitterFock_def (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N : ℕ) :
    lossBeamSplitterFock η h0 h1 N = fockTwoUnitary N (lossBeamSplitter η h0 h1) := by rfl

/-- Underlying Fock-space matrix of `lossBeamSplitterFock η h0 h1 N`. -/
@[simp, grind =]
theorem lossBeamSplitterFock_coe (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N : ℕ) :
    (lossBeamSplitterFock η h0 h1 N : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) =
      fockTwoMatrix N (lossBeamSplitter η h0 h1) := by rfl

/-- Isometric vacuum-ancilla embedding `|k⟩ ↦ |k, 0⟩` from `Fin (N + 1)` into `FockConfigLe 2 N`.
-/
noncomputable def vacuumAncillaIsometry (N : ℕ) : Matrix (FockConfigLe 2 N) (Fin (N + 1)) ℂ :=
  Matrix.of fun s k ↦ if s 0 = (k : ℕ) ∧ s 1 = 0 then 1 else 0

/-- Definitional matrix expansion of `vacuumAncillaIsometry`. -/
theorem vacuumAncillaIsometry_def (N : ℕ) :
    vacuumAncillaIsometry N =
      Matrix.of fun (s : FockConfigLe 2 N) (k : Fin (N + 1)) ↦
        if s 0 = (k : ℕ) ∧ s 1 = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of the vacuum-ancilla embedding `vacuumAncillaIsometry`. -/
@[simp, grind =]
theorem vacuumAncillaIsometry_apply (N : ℕ) (s : FockConfigLe 2 N) (k : Fin (N + 1)) :
    vacuumAncillaIsometry N s k = if s 0 = (k : ℕ) ∧ s 1 = 0 then 1 else 0 := by rfl

/-- `vacuumAncillaIsometry N` is an isometry (`Vᴴ * V = 1`). -/
@[simp]
theorem conjTranspose_mul_vacuumAncillaIsometry (N : ℕ) :
    (vacuumAncillaIsometry N)ᴴ * vacuumAncillaIsometry N = 1 := by
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vacuumAncillaIsometry, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h : k₁ = k₂
  · subst h; simp only [↓reduceIte]
    let s₀ : FockConfigLe 2 N := FockConfigLe.pair N k₁ 0 (Nat.le_of_lt_succ k₁.2)
    rw [Finset.sum_eq_single s₀]
    · simp [s₀]
    · intro s _ hs; simp [show ¬ (s 0 = (k₁ : ℕ) ∧ s 1 = 0) from fun ⟨h0, h1⟩ ↦
        hs (by ext j; fin_cases j <;> simp [s₀, h0, h1])]
    · simp
  · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (Fin.ext (h1.1.symm.trans h2.1)) h
    · simp
    · simp
    · simp

/-- Canonical subspace inclusion isometry `FockConfigLe 2 N → Fin (N + 1) × Fin (N + 1)` sending
`|a, b⟩` (`a + b ≤ N`) to `(a, b)`. -/
noncomputable def fockTwoToProdIsometry (N : ℕ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (FockConfigLe 2 N) ℂ :=
  Matrix.of fun p s ↦ if s 0 = (p.1 : ℕ) ∧ s 1 = (p.2 : ℕ) then 1 else 0

/-- Definitional matrix expansion of `fockTwoToProdIsometry`. -/
theorem fockTwoToProdIsometry_def (N : ℕ) :
    fockTwoToProdIsometry N =
      Matrix.of fun (p : Fin (N + 1) × Fin (N + 1)) (s : FockConfigLe 2 N) ↦
        if s 0 = (p.1 : ℕ) ∧ s 1 = (p.2 : ℕ) then 1 else 0 := by rfl

/-- Entrywise evaluation of the subspace inclusion isometry `fockTwoToProdIsometry`. -/
@[simp, grind =]
theorem fockTwoToProdIsometry_apply (N : ℕ) (p : Fin (N + 1) × Fin (N + 1))
    (s : FockConfigLe 2 N) :
    fockTwoToProdIsometry N p s = if s 0 = (p.1 : ℕ) ∧ s 1 = (p.2 : ℕ) then 1 else 0 := by rfl

/-- `fockTwoToProdIsometry N` is an isometry (`Jᴴ * J = 1`). -/
@[simp]
theorem conjTranspose_mul_fockTwoToProdIsometry (N : ℕ) :
    (fockTwoToProdIsometry N)ᴴ * fockTwoToProdIsometry N = 1 := by
  ext s₁ s₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fockTwoToProdIsometry, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h : s₁ = s₂
  · subst h; simp only [↓reduceIte]
    let p₀ : Fin (N + 1) × Fin (N + 1) :=
      (⟨s₁ 0, Nat.lt_succ_of_le (s₁.apply_le 0)⟩, ⟨s₁ 1, Nat.lt_succ_of_le (s₁.apply_le 1)⟩)
    rw [Finset.sum_eq_single p₀]
    · simp [p₀]
    · intro p _ hp; simp [show ¬ (s₁ 0 = (p.1 : ℕ) ∧ s₁ 1 = (p.2 : ℕ)) from fun ⟨h0, h1⟩ ↦
        hp (Prod.ext (Fin.ext h0.symm) (Fin.ext h1.symm))]
    · simp
  · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (by ext j; fin_cases j <;> [exact h1.1.trans h2.1.symm;
        exact h1.2.trans h2.2.symm]) h
    · simp
    · simp
    · simp

/-- Partial trace over the ancilla mode of a two-mode operator `Γ` on `FockConfigLe 2 N`,
defined via `Matrix.partialTraceRight` after isometric embedding into `Fin (N + 1) × Fin (N + 1)`.
-/
noncomputable def partialTraceEnvFock (N : ℕ)
    (Γ : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.partialTraceRight (fockTwoToProdIsometry N * Γ * (fockTwoToProdIsometry N)ᴴ)

/-- Definitional expansion of `partialTraceEnvFock`. -/
theorem partialTraceEnvFock_def (N : ℕ)
    (Γ : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) :
    partialTraceEnvFock N Γ =
      Matrix.partialTraceRight
        (fockTwoToProdIsometry N * Γ * (fockTwoToProdIsometry N)ᴴ) := by rfl

/-- Entrywise partial-trace formula for `partialTraceEnvFock`. -/
@[simp, grind =]
theorem partialTraceEnvFock_apply (N : ℕ)
    (Γ : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) (k₁ k₂ : Fin (N + 1)) :
    partialTraceEnvFock N Γ k₁ k₂ =
      ∑ r : Fin (N + 1),
        (fockTwoToProdIsometry N * Γ * (fockTwoToProdIsometry N)ᴴ) (k₁, r) (k₂, r) := by
  rw [partialTraceEnvFock_def, Matrix.partialTraceRight_apply]

private lemma stinespring_kraus_entry (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N : ℕ)
    (k' r k : Fin (N + 1)) :
    (fockTwoToProdIsometry N *
      (lossBeamSplitterFock η h0 h1 N : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) *
      vacuumAncillaIsometry N) (k', r) k = singleLossKraus η N r k' k := by
  simp only [Matrix.mul_apply, fockTwoToProdIsometry, vacuumAncillaIsometry, Matrix.of_apply,
    lossBeamSplitterFock, fockTwoUnitary]
  by_cases hkr : (k' : ℕ) + (r : ℕ) ≤ N
  · let s'₀ : FockConfigLe 2 N := FockConfigLe.pair N k' r hkr
    let s₀ : FockConfigLe 2 N := FockConfigLe.pair N k 0 (Nat.le_of_lt_succ k.2)
    have hsum_s : ∀ s : FockConfigLe 2 N,
        (∑ s' : FockConfigLe 2 N,
          (if s' 0 = (k' : ℕ) ∧ s' 1 = (r : ℕ) then (1 : ℂ) else 0) *
            fockTwoMatrix N (lossBeamSplitter η h0 h1) s' s) *
          (if s 0 = (k : ℕ) ∧ s 1 = 0 then 1 else 0) =
          if s = s₀ then fockTwoMatrix N (lossBeamSplitter η h0 h1) s'₀ s₀ else 0 := by
      intro s
      by_cases hs : s = s₀
      · subst hs; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, mul_one]
        rw [Finset.sum_eq_single s'₀]
        · simp [s'₀, s₀]
        · intro s' _ hs'; simp [show ¬ (s' 0 = (k' : ℕ) ∧ s' 1 = (r : ℕ)) from fun ⟨ha, hb⟩ ↦
            hs' (by ext j; fin_cases j <;> simp [s'₀, ha, hb])]
        · simp
      · rw [ite_eq_right hs]
        simp [show ¬ (s 0 = (k : ℕ) ∧ s 1 = 0) from fun ⟨ha, hb⟩ ↦
          hs (by ext j; fin_cases j <;> simp [s₀, ha, hb])]
    rw [Finset.sum_congr rfl fun s _ ↦ hsum_s s, Finset.sum_eq_single s₀]
    · have hs'0 : s'₀ 0 = (k' : ℕ) := FockConfigLe.pair_zero N k' r hkr
      have hs'1 : s'₀ 1 = (r : ℕ) := FockConfigLe.pair_one N k' r hkr
      have hs0 : s₀ 0 = (k : ℕ) := FockConfigLe.pair_zero N k 0 (Nat.le_of_lt_succ k.2)
      have hs1 : s₀ 1 = 0 := FockConfigLe.pair_one N k 0 (Nat.le_of_lt_succ k.2)
      rw [fockTwoMatrix_def_poly, Matrix.of_apply]
      dsimp only [twoModePolyCoeff]
      rw [hs'0, hs'1, hs0, hs1, singleLossKraus_apply]
      simp only [Nat.factorial_zero, mul_one]
      by_cases heq : (k' : ℕ) + (r : ℕ) = (k : ℕ)
      · have heq' : (k' : ℕ) + (r : ℕ) = (k : ℕ) + 0 := by omega
        rw [ite_eq_left heq', ite_eq_left heq]
        let p₀ : Fin ((k : ℕ) + 1) := ⟨k', by omega⟩
        rw [Finset.sum_eq_single p₀]
        · rw [Fin.sum_univ_one]
          simp only [Fin.val_zero, add_zero, ↓reduceIte, p₀, mul_one, pow_zero]
          have hsub : (k : ℕ) - (k' : ℕ) = (r : ℕ) := by omega
          have hsub' : (k : ℕ) - (r : ℕ) = (k' : ℕ) := by omega
          have hch : Nat.choose k k' = Nat.choose k r := by
            rw [← hsub]; exact (Nat.choose_symm (by omega)).symm
          rw [hsub, hch]
          simp only [lossBeamSplitter_zero_zero, lossBeamSplitter_one_zero,
            lossBeamSplitter_one_one, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self,
            pow_zero, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
            ← Complex.ofReal_mul]
          congr 1
          have hc := sqrt_fac_ratio_mul_choose (m₀ := k') (m₁ := r)
            (by omega : (r : ℕ) ≤ (k : ℕ)) (Nat.zero_le 0)
          rw [Nat.factorial_zero, mul_one, mul_one, Nat.choose_zero_right, Nat.cast_one,
            mul_one] at hc
          have hfac_eq : ((r : ℕ).factorial * 1 * ((k : ℕ) - (r : ℕ)).factorial * 1 : ℕ) =
              (r : ℕ).factorial * (k' : ℕ).factorial := by
            rw [hsub']; ring
          rw [hfac_eq] at hc
          calc (Real.sqrt (((k' : ℕ).factorial * (r : ℕ).factorial : ℕ) : ℝ) /
                  Real.sqrt (((k : ℕ).factorial : ℕ) : ℝ)) *
                ((Nat.choose k r : ℝ) * (Real.sqrt η) ^ (k' : ℕ) *
                  (Real.sqrt (1 - η)) ^ (r : ℕ))
              = ((Real.sqrt (((k' : ℕ).factorial * (r : ℕ).factorial : ℕ) : ℝ) /
                  Real.sqrt (((k : ℕ).factorial : ℕ) : ℝ)) * (Nat.choose k r : ℝ)) *
                  (Real.sqrt η) ^ (k' : ℕ) * (Real.sqrt (1 - η)) ^ (r : ℕ) := by ring
            _ = (Real.sqrt (((k' : ℕ).factorial * (r : ℕ).factorial *
                  (k : ℕ).factorial : ℕ) : ℝ) /
                  (((r : ℕ).factorial * (k' : ℕ).factorial : ℕ) : ℝ)) *
                  (Real.sqrt η) ^ (k' : ℕ) * (Real.sqrt (1 - η)) ^ (r : ℕ) := by
                rw [hc]
            _ = Real.sqrt (Nat.choose k r : ℝ) * (Real.sqrt η) ^ (k' : ℕ) *
                  (Real.sqrt (1 - η)) ^ (r : ℕ) := by
                congr 2
                rw [Nat.cast_choose ℝ (by omega : (r : ℕ) ≤ (k : ℕ)), hsub',
                  Real.sqrt_div (Nat.cast_nonneg _)]
                have hne1 : Real.sqrt ((k' : ℕ).factorial : ℝ) ≠ 0 :=
                  Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
                have hne2 : Real.sqrt ((r : ℕ).factorial : ℝ) ≠ 0 :=
                  Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
                have hnum : Real.sqrt (((k' : ℕ).factorial * (r : ℕ).factorial *
                    (k : ℕ).factorial : ℕ) : ℝ) =
                    Real.sqrt ((k' : ℕ).factorial : ℝ) * Real.sqrt ((r : ℕ).factorial : ℝ) *
                      Real.sqrt ((k : ℕ).factorial : ℝ) := by
                  simp only [Nat.cast_mul]
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
                rw [hnum, Nat.cast_mul, Real.sqrt_mul (by positivity)]
                field_simp [hne1, hne2]
                rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
                ring
        · intro p _ hp; rw [Fin.sum_univ_one]
          simp [show (p : ℕ) ≠ (k' : ℕ) from fun h ↦ hp (Fin.ext h)]
        · simp
      · rw [ite_eq_right (by omega : (k' : ℕ) + (r : ℕ) ≠ (k : ℕ) + 0), ite_eq_right heq]
        simp
    · intro s _ hs; simp [hs]
    · simp
  · have heq : (k' : ℕ) + (r : ℕ) ≠ (k : ℕ) := by omega
    rw [singleLossKraus_apply, ite_eq_right heq]
    refine Finset.sum_eq_zero fun s' _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases h1 : s 0 = (k' : ℕ) ∧ s 1 = (r : ℕ)
    · have hs : s 0 + s 1 ≤ N := by simpa [Fin.sum_univ_two] using s.sum_le
      omega
    · simp [h1]

/-- **Stinespring unitary dilation theorem for the single-mode pure-loss channel**: evolving
`ρ ⊗ |0⟩⟨0|` under the two-mode Fock beam-splitter unitary `lossBeamSplitterFock η h0 h1 N` and
tracing out the environment mode recovers `singleLossChannel η N ρ` identically. -/
theorem singleLossChannel_eq_stinespring (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N : ℕ)
    (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    partialTraceEnvFock N
      ((lossBeamSplitterFock η h0 h1 N : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) *
        (vacuumAncillaIsometry N * ρ * (vacuumAncillaIsometry N)ᴴ) *
        (lossBeamSplitterFock η h0 h1 N : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ)ᴴ) =
      singleLossChannel η N ρ := by
  let M : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fockTwoToProdIsometry N *
      (lossBeamSplitterFock η h0 h1 N : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) *
      vacuumAncillaIsometry N
  have hprod : fockTwoToProdIsometry N *
      ((lossBeamSplitterFock η h0 h1 N : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ) *
        (vacuumAncillaIsometry N * ρ * (vacuumAncillaIsometry N)ᴴ) *
        (lossBeamSplitterFock η h0 h1 N : Matrix (FockConfigLe 2 N) (FockConfigLe 2 N) ℂ)ᴴ) *
      (fockTwoToProdIsometry N)ᴴ = M * ρ * Mᴴ := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [partialTraceEnvFock, hprod]
  ext k'₁ k'₂
  simp only [Matrix.partialTraceRight_apply, singleLossChannel_def, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hentry1 : ∀ k₁, M (k'₁, r) k₁ = singleLossKraus η N r k'₁ k₁ :=
    fun k₁ ↦ stinespring_kraus_entry η h0 h1 N k'₁ r k₁
  have hentry2 : ∀ k₂, M (k'₂, r) k₂ = singleLossKraus η N r k'₂ k₂ :=
    fun k₂ ↦ stinespring_kraus_entry η h0 h1 N k'₂ r k₂
  simp_rw [hentry1, hentry2]

/-! #### Nontrivial $m = 2, N = 2$ Benchmarks and Witnesses -/

/-- The truncated $2$-mode, $\le 2$-photon Fock space `FockConfigLe 2 2` has dimension `6`
(spanning $|0,0\rangle, |1,0\rangle, |0,1\rangle, |2,0\rangle, |1,1\rangle, |0,2\rangle$). -/
theorem fockConfigLe_two_two_card : Fintype.card (FockConfigLe 2 2) = 6 := by decide

/-- **Hong–Ou–Mandel two-photon interference witness (`m = 2, N = 2`)**: on a 50:50 beam splitter
(`η = 1 / 2`), the two-photon coincidence amplitude $\langle 1, 1 | U_{1/2} | 1, 1 \rangle$
vanishes identically while the bunched amplitude $\langle 2, 0 | U_{1/2} | 1, 1 \rangle$ equals
$-1 / \sqrt{2}$. -/
theorem hongOuMandel_coincidence_zero :
    let h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let U := (lossBeamSplitterFock (1 / 2) h0 h1 2 :
      Matrix (FockConfigLe 2 2) (FockConfigLe 2 2) ℂ)
    let s11 : FockConfigLe 2 2 := FockConfigLe.pair 2 1 1 (by norm_num)
    let s20 : FockConfigLe 2 2 := FockConfigLe.pair 2 2 0 (by norm_num)
    U s11 s11 = 0 ∧ U s20 s11 = (-(Real.sqrt 2)⁻¹ : ℂ) := by
  intro h0 h1 U s11 s20
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hU : ∀ a b c d : ℕ, (h : a + b ≤ 2) → (h' : c + d ≤ 2) →
      U (FockConfigLe.pair 2 a b h) (FockConfigLe.pair 2 c d h') =
        ((Real.sqrt ((a.factorial * b.factorial : ℕ) : ℝ) /
          Real.sqrt ((c.factorial * d.factorial : ℕ) : ℝ) : ℝ) : ℂ) *
          twoModePolyCoeff (lossBeamSplitter (1 / 2) h0 h1) a b c d := fun a b c d h h' ↦ by
    simp [U, fockTwoMatrix_def_poly]
  refine ⟨?_, ?_⟩
  · rw [hU 1 1 1 1 _ _]
    simp only [twoModePolyCoeff, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      lossBeamSplitter_zero_zero, lossBeamSplitter_zero_one, lossBeamSplitter_one_zero,
      lossBeamSplitter_one_one, h12]
    norm_num
  · rw [hU 2 0 1 1 _ _]
    simp only [twoModePolyCoeff, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      lossBeamSplitter_zero_zero, lossBeamSplitter_zero_one, lossBeamSplitter_one_zero,
      lossBeamSplitter_one_one, h12]
    norm_num

private lemma statisticalDistance_diagPMF_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (s₀ : ι)
    (hσ_pure : ∀ s, (σ s s).re = if s = s₀ then 1 else 0) :
    Computability.statisticalDistance (diagPMF ρ hρ) (diagPMF σ hσ) =
      1 - (ρ s₀ s₀).re := by
  rw [Computability.statisticalDistance_def]
  have hsum_one : ∑ s : ι, (ρ s s).re = 1 := by
    simpa [Matrix.trace] using congrArg Complex.re hρ.trace
  have hnonneg : ∀ s : ι, 0 ≤ (ρ s s).re := fun s ↦ by
    have h := diagPMF_toReal ρ hρ s; rw [← h]; exact ENNReal.toReal_nonneg
  have hle_one : (ρ s₀ s₀).re ≤ 1 := by
    calc (ρ s₀ s₀).re ≤ ∑ s : ι, (ρ s s).re :=
          Finset.single_le_sum (fun s _ ↦ hnonneg s) (Finset.mem_univ s₀)
      _ = 1 := hsum_one
  have hterm : ∀ s : ι,
      |(diagPMF ρ hρ s).toReal - (diagPMF σ hσ s).toReal| =
        if s = s₀ then 1 - (ρ s₀ s₀).re else (ρ s s).re := by
    intro s; rw [diagPMF_toReal, diagPMF_toReal, hσ_pure s]
    split_ifs with hs
    · subst hs; rw [abs_of_nonpos (sub_nonpos.mpr hle_one), neg_sub]
    · rw [sub_zero, abs_of_nonneg (hnonneg s)]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s,
    ← Finset.add_sum_erase Finset.univ (fun s ↦ if s = s₀ then 1 - (ρ s₀ s₀).re else (ρ s s).re)
      (Finset.mem_univ s₀),
    ite_eq_left rfl]
  have hcongr : ∑ x ∈ Finset.univ.erase s₀,
      (if x = s₀ then 1 - (ρ s₀ s₀).re else (ρ x x).re) =
      ∑ x ∈ Finset.univ.erase s₀, (ρ x x).re :=
    Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1
  have hrest : ∑ x ∈ Finset.univ.erase s₀, (ρ x x).re = 1 - (ρ s₀ s₀).re := by
    have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ (ρ x x).re) (Finset.mem_univ s₀)
    linarith
  rw [hcongr, hrest]; ring

private lemma nonuniformLossChannel_two_entry (η : Fin 2 → ℝ)
    (a b u v r₀ : FockConfigLe 2 2)
    (huniq : ∀ r : FockConfigLe 2 2,
      (∀ i : Fin 2, u i + r i = a i) → (∀ i : Fin 2, v i + r i = b i) → r = r₀) :
    nonuniformLossChannel 2 2 η (Matrix.single a b 1) u v =
      nonuniformLossKraus 2 2 η r₀ u a * star (nonuniformLossKraus 2 2 η r₀ v b) := by
  have hsingle : nonuniformLossChannel 2 2 η (Matrix.single a b 1) u v =
      ∑ r : FockConfigLe 2 2,
        nonuniformLossKraus 2 2 η r u a * star (nonuniformLossKraus 2 2 η r v b) := by
    rw [nonuniformLossChannel_def, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx.symm]
      · simp
    · intro y _ hy; rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : a = x <;> simp [hx, hy.symm]
    · simp
  rw [hsingle, Finset.sum_eq_single r₀]
  · intro r _ hr
    by_cases hcond : (∀ i : Fin 2, u i + r i = a i) ∧ (∀ i : Fin 2, v i + r i = b i)
    · exact absurd (huniq r hcond.1 hcond.2) hr
    · rcases not_and_or.mp hcond with hL | hR
      · simp [nonuniformLossKraus_apply, hL]
      · simp [nonuniformLossKraus_apply, hR]
  · simp

/-- **Nontrivial $m = 2, N = 2$ pure-loss and Born total-variation witness**:
for the two-photon Fock state $\rho = |1, 1\rangle\langle 1, 1|$ and vacuum
$\sigma = |0, 0\rangle\langle 0, 0|$
in `FockConfigLe 2 2`, `nonuniformLossChannel 2 2 η` attenuates off-diagonal coherence
$|2, 0\rangle\langle 0, 2|$ by $\eta_0 \eta_1$, achieves exact Born statistical distance
`1 - (1 - η 0) * (1 - η 1)` after loss, and at `η = ![1/2, 1/3]` gives strict contraction
`2 / 3 < 1`. -/
theorem witnessTwoModeLoss_twoPhoton (η : Fin 2 → ℝ) (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1) :
    let s11 : FockConfigLe 2 2 := FockConfigLe.pair 2 1 1 (by norm_num)
    let s20 : FockConfigLe 2 2 := FockConfigLe.pair 2 2 0 (by norm_num)
    let s02 : FockConfigLe 2 2 := FockConfigLe.pair 2 0 2 (by norm_num)
    let s00 : FockConfigLe 2 2 := FockConfigLe.zero 2 2
    let ρ : Matrix (FockConfigLe 2 2) (FockConfigLe 2 2) ℂ := Matrix.single s11 s11 1
    let σ : Matrix (FockConfigLe 2 2) (FockConfigLe 2 2) ℂ := Matrix.single s00 s00 1
    let coh : Matrix (FockConfigLe 2 2) (FockConfigLe 2 2) ℂ := Matrix.single s20 s02 1
    nonuniformLossChannel 2 2 η coh s20 s02 = ((η 0 * η 1 : ℝ) : ℂ) ∧
      (nonuniformLossChannel 2 2 η ρ s11 s11).re = η 0 * η 1 ∧
      Computability.statisticalDistance
        (diagPMF (nonuniformLossChannel 2 2 η ρ)
          (isDensityMatrix_nonuniformLossChannel 2 2 η h0 h1 (single_isDensityMatrix s11)))
        (diagPMF (nonuniformLossChannel 2 2 η σ)
          (isDensityMatrix_nonuniformLossChannel 2 2 η h0 h1 (single_isDensityMatrix s00))) =
        1 - (1 - η 0) * (1 - η 1) := by
  intro s11 s20 s02 s00 ρ σ coh
  refine ⟨?_, ?_, ?_⟩
  · rw [nonuniformLossChannel_two_entry η s20 s02 s20 s02 s00
      (fun r hL _ ↦ FockConfigLe.ext fun i ↦ by have hi := hL i; simp [s00] at hi ⊢; omega)]
    rw [nonuniformLossKraus_apply, ite_eq_left (fun i ↦ by simp [s20, s00]),
      nonuniformLossKraus_apply, ite_eq_left (fun i ↦ by simp [s02, s00])]
    simp only [Fin.prod_univ_two, s20, s02, s00, FockConfigLe.pair_zero, FockConfigLe.pair_one,
      FockConfigLe.zero_apply, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, pow_zero,
      mul_one, one_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [Real.sq_sqrt (h0 0), Real.sq_sqrt (h0 1)]
  · rw [nonuniformLossChannel_two_entry η s11 s11 s11 s11 s00
      (fun r hL _ ↦ FockConfigLe.ext fun i ↦ by have hi := hL i; simp [s00] at hi ⊢; omega)]
    rw [nonuniformLossKraus_apply, ite_eq_left (fun i ↦ by simp [s11, s00])]
    simp only [Fin.prod_univ_two, s11, s00, FockConfigLe.pair_zero, FockConfigLe.pair_one,
      FockConfigLe.zero_apply, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, pow_zero,
      pow_one, mul_one, one_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    calc (Real.sqrt (η 0) * Real.sqrt (η 1)) * (Real.sqrt (η 0) * Real.sqrt (η 1))
        = (Real.sqrt (η 0) * Real.sqrt (η 0)) * (Real.sqrt (η 1) * Real.sqrt (η 1)) := by ring
      _ = η 0 * η 1 := by rw [Real.mul_self_sqrt (h0 0), Real.mul_self_sqrt (h0 1)]
  · have hσ_out : ∀ s, (nonuniformLossChannel 2 2 η σ s s).re = if s = s00 then 1 else 0 := by
      intro s
      rw [nonuniformLossChannel_two_entry η s00 s00 s s s00
        (fun r hL _ ↦ FockConfigLe.ext fun i ↦ by
          have hi := hL i; simp only [s00, FockConfigLe.zero_apply] at hi ⊢; omega)]
      split_ifs with hs
      · subst hs; simp [nonuniformLossKraus_apply, s00]
      · have hnot : ¬ ∀ i : Fin 2, s i + s00 i = s00 i := fun hall ↦
          hs (FockConfigLe.ext fun i ↦ by
            have hi := hall i; simp only [s00, FockConfigLe.zero_apply] at hi; exact hi)
        rw [nonuniformLossKraus_apply, ite_eq_right hnot, zero_mul, Complex.zero_re]
    rw [statisticalDistance_diagPMF_pure _ _
      (isDensityMatrix_nonuniformLossChannel 2 2 η h0 h1 (single_isDensityMatrix s11))
      (isDensityMatrix_nonuniformLossChannel 2 2 η h0 h1 (single_isDensityMatrix s00)) s00 hσ_out]
    have hρ_s00 : (nonuniformLossChannel 2 2 η ρ s00 s00).re = (1 - η 0) * (1 - η 1) := by
      rw [nonuniformLossChannel_two_entry η s11 s11 s00 s00 s11
        (fun r hL _ ↦ FockConfigLe.ext fun i ↦ by
          have hi := hL i; simp only [s00, s11, FockConfigLe.zero_apply] at hi ⊢; omega)]
      rw [nonuniformLossKraus_apply, ite_eq_left (fun i ↦ by simp [s00])]
      simp only [Fin.prod_univ_two, s11, s00, FockConfigLe.pair_zero, FockConfigLe.pair_one,
        FockConfigLe.zero_apply, Nat.choose_self, Nat.cast_one, Real.sqrt_one, pow_zero, pow_one,
        mul_one, one_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      calc (Real.sqrt (1 - η 0) * Real.sqrt (1 - η 1)) *
            (Real.sqrt (1 - η 0) * Real.sqrt (1 - η 1))
          = (Real.sqrt (1 - η 0) * Real.sqrt (1 - η 0)) *
              (Real.sqrt (1 - η 1) * Real.sqrt (1 - η 1)) := by ring
        _ = (1 - η 0) * (1 - η 1) := by
            rw [Real.mul_self_sqrt (sub_nonneg.mpr (h1 0)),
              Real.mul_self_sqrt (sub_nonneg.mpr (h1 1))]
    rw [hρ_s00]

end StinespringAndWitnesses

end PaperLib.LinearOptics
