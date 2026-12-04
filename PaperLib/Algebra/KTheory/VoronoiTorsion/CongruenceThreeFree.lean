/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minkowski Torsion-Freeness and Finite Index of Level-3 Principal Congruence Subgroups

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
Minkowski's torsion-freeness theorem, finite-index bounds for principal congruence subgroups
$\Gamma_N(\mathcal{O}_F, m) \le \mathrm{SL}_N(\mathcal{O}_F)$, and explicit single-exponential
discriminant estimates over algebraic number fields:

1. **Unimodular Rows, Principal Congruence Subgroups, and Matrix Deviation**:
   `IsUnimodularVec`, `prinCongSubgroup`, `matrixDeviation`, `matrixDeviation_mul`, and
   `mem_prinCongSubgroup_iff_dvd_deviation`.
2. **Minkowski $3$-Adic Valuation Ascension and Torsion-Freeness**:
   `forall_three_pow_dvd_matrixDeviation` and `prinCongSubgroup_three_torsion_free`.
3. **$\mathbb{Z}$-Basis Quotient Equivalence, Finite Index, and Discriminant Bounds**:
   `ringOfIntegersModSpanEquiv`, `prinCongSubgroup_index_le_pow`, `half_le_log_two_discr`,
   `three_pow_le_exp_discr`, and `discr_pow_le_exp_discr`, together with sharpness witnesses in
   levels $m = 1$ and $m = 2$.
-/

public noncomputable section

open NumberField Matrix
open scoped BigOperators NumberField

namespace PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree

universe u

/-! ### 0. Unimodular Vectors and Principal Congruence Subgroups -/

/-- Unimodularity predicate `Ideal.span (Set.range v) = ⊤` on a vector `v : Fin N → R`
(`\label{vt-ctf:def-unimodular}`). -/
@[expose] def IsUnimodularVec {R : Type u} [CommRing R] {N : ℕ} (v : Fin N → R) : Prop :=
  Ideal.span (Set.range v) = ⊤

/-- Unfolding characterization of `IsUnimodularVec` (`\label{vt-ctf:def-unimodular}`). -/
@[simp]
theorem isUnimodularVec_iff {R : Type u} [CommRing R] {N : ℕ} (v : Fin N → R) :
    IsUnimodularVec v ↔ Ideal.span (Set.range v) = ⊤ :=
  Iff.rfl

/-- Standard unit basis vector `Pi.single 0 1` is unimodular (`\label{vt-ctf:def-unimodular}`). -/
theorem isUnimodularVec_single_one {R : Type u} [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    IsUnimodularVec (Pi.single (⟨0, hN⟩ : Fin N) (1 : R)) := by
  rw [isUnimodularVec_iff, Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨⟨0, hN⟩, ?_⟩
  simp

/-- Entrywise principal congruence subgroup `Γ_N(R, m) ≤ SL_N(R)` modulo `m • R`
(`\label{vt-ctf:def-princong}`). -/
@[expose] def prinCongSubgroup (R : Type u) [CommRing R] (N m : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin N) R) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(m : R)}))).ker

/-- Membership characterization for `prinCongSubgroup R N m` (`\label{vt-ctf:def-princong}`). -/
@[simp]
theorem mem_prinCongSubgroup_iff {R : Type u} [CommRing R] {N m : ℕ}
    {γ : Matrix.SpecialLinearGroup (Fin N) R} :
    γ ∈ prinCongSubgroup R N m ↔
      Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(m : R)})) γ = 1 :=
  Iff.rfl

/-- Normality of `prinCongSubgroup R N m` in `SL_N(R)` (`\label{vt-ctf:def-princong}`). -/
instance instNormalPrinCongSubgroup (R : Type u) [CommRing R] (N m : ℕ) :
    (prinCongSubgroup R N m).Normal :=
  MonoidHom.normal_ker _

/-! ### 1. Matrix Deviation Carrier and Entrywise Congruence Characterization -/

/-- Deviation matrix $\gamma - I_N \in M_N(R)$ of an element $\gamma \in \mathrm{SL}_N(R)$ from
the identity matrix (`\label{vt-ctf:def-matrix-deviation}`). -/
@[expose]
def matrixDeviation {R : Type u} [CommRing R] {N : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  γ.1 - 1

private theorem one_add_matrixDeviation {R : Type u} [CommRing R] {N : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin N) R) :
    1 + matrixDeviation γ = γ.1 :=
  add_sub_cancel 1 γ.1

private theorem matrixDeviation_eq_zero_iff {R : Type u} [CommRing R] {N : ℕ}
    {γ : Matrix.SpecialLinearGroup (Fin N) R} :
    matrixDeviation γ = 0 ↔ γ = 1 := by
  unfold matrixDeviation
  rw [sub_eq_zero]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h, SpecialLinearGroup.coe_one]⟩

/-- Multiplicative cocycle identity
$(\gamma_1 \gamma_2 - I_N) = (\gamma_1 - I_N) + (\gamma_2 - I_N) +
  (\gamma_1 - I_N)(\gamma_2 - I_N)$
on $\mathrm{SL}_N(R)$ (`\label{vt-ctf:prop-deviation-mul}`). -/
theorem matrixDeviation_mul {R : Type u} [CommRing R] {N : ℕ}
    (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin N) R) :
    matrixDeviation (γ₁ * γ₂) =
      matrixDeviation γ₁ + matrixDeviation γ₂ +
        matrixDeviation γ₁ * matrixDeviation γ₂ := by
  unfold matrixDeviation
  change γ₁.1 * γ₂.1 - 1 = (γ₁.1 - 1) + (γ₂.1 - 1) + (γ₁.1 - 1) * (γ₂.1 - 1)
  rw [mul_sub, sub_mul, one_mul, mul_one]
  abel

/-- Entrywise divisibility characterization of the principal congruence subgroup:
$\gamma \in \Gamma_N(R, m)$ if and only if $(m : R)$ divides every entry of
`matrixDeviation γ` (`\label{vt-ctf:prop-mem-dvd}`). -/
theorem mem_prinCongSubgroup_iff_dvd_deviation {R : Type u} [CommRing R] {N m : ℕ}
    {γ : Matrix.SpecialLinearGroup (Fin N) R} :
    γ ∈ prinCongSubgroup R N m ↔
      ∀ i j : Fin N, (m : R) ∣ matrixDeviation γ i j := by
  rw [mem_prinCongSubgroup_iff, SpecialLinearGroup.ext_iff]
  unfold matrixDeviation
  constructor
  · intro h i j
    have hij := h i j
    simp only [SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      SpecialLinearGroup.coe_one] at hij
    have h1 :
        Ideal.Quotient.mk (Ideal.span {(m : R)}) ((1 : Matrix (Fin N) (Fin N) R) i j) =
          (1 : Matrix (Fin N) (Fin N) (R ⧸ Ideal.span {(m : R)})) i j := by
      by_cases heq : i = j
      · subst heq
        simp
      · simp [Matrix.one_apply_ne heq]
    rw [← h1, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hij
    simpa only [Matrix.sub_apply] using hij
  · intro h i j
    have hij := h i j
    simp only [SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      SpecialLinearGroup.coe_one]
    have h1 :
        Ideal.Quotient.mk (Ideal.span {(m : R)}) ((1 : Matrix (Fin N) (Fin N) R) i j) =
          (1 : Matrix (Fin N) (Fin N) (R ⧸ Ideal.span {(m : R)})) i j := by
      by_cases heq : i = j
      · subst heq
        simp
      · simp [Matrix.one_apply_ne heq]
    rw [← h1, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    simpa only [Matrix.sub_apply] using hij

/-! ### 2. Minkowski `3`-Adic Valuation Ascension and Torsion-Freeness -/

private theorem intCast_dvd_ringOfIntegers_iff (F : Type u) [Field F] [NumberField F]
    (a : ℤ) (x : 𝓞 F) :
    (a : 𝓞 F) ∣ x ↔
      ∀ s : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
        a ∣ (Module.Free.chooseBasis ℤ (𝓞 F)).repr x s := by
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  constructor
  · rintro ⟨y, rfl⟩ s
    have hmul : (a : 𝓞 F) * y = a • y := zsmul_eq_mul y a |>.symm
    rw [hmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right a (b.repr y s)
  · intro hdvd
    choose c hc using hdvd
    let g : Module.Free.ChooseBasisIndex ℤ (𝓞 F) →₀ ℤ :=
      Finsupp.equivFunOnFinite.symm c
    refine ⟨b.repr.symm g, ?_⟩
    apply b.repr.injective
    ext s
    have hmul : (a : 𝓞 F) * b.repr.symm g = a • b.repr.symm g :=
      zsmul_eq_mul (b.repr.symm g) a |>.symm
    rw [hmul, map_zsmul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul]
    change b.repr x s = a * c s
    exact hc s

private theorem dvd_of_three_dvd_natCast_mul (F : Type u) [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {x : 𝓞 F}
    (hdvd : (3 : 𝓞 F) ∣ (p : 𝓞 F) * x) :
    (3 : 𝓞 F) ∣ x := by
  have h3_cast : (3 : 𝓞 F) = ((3 : ℤ) : 𝓞 F) := by norm_num
  have hp_cast : ((p : ℕ) : 𝓞 F) = ((p : ℤ) : 𝓞 F) := by simp
  rw [h3_cast, intCast_dvd_ringOfIntegers_iff] at hdvd ⊢
  intro s
  have hs := hdvd s
  have hmul : (p : 𝓞 F) * x = (p : ℤ) • x := by
    rw [hp_cast, zsmul_eq_mul]
  rw [hmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul] at hs
  have hcop_nat : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr hp3.symm
  have hcop_int : IsCoprime (3 : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop_nat
  exact hcop_int.dvd_of_dvd_mul_left hs

private theorem eq_zero_of_forall_three_pow_dvd (F : Type u) [Field F] [NumberField F]
    {x : 𝓞 F} (h : ∀ r : ℕ, (3 : 𝓞 F) ^ r ∣ x) :
    x = 0 := by
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  apply b.repr.injective
  rw [map_zero]
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  let r : ℕ := (b.repr x s).natAbs + 1
  have hr : (((3 : ℤ) ^ r : ℤ) : 𝓞 F) ∣ x := by
    push_cast
    exact h r
  have coord_dvd : (3 : ℤ) ^ r ∣ b.repr x s :=
    (intCast_dvd_ringOfIntegers_iff F ((3 : ℤ) ^ r) x).mp hr s
  have hle : ((3 : ℤ) ^ r).natAbs ≤ (b.repr x s).natAbs :=
    Int.natAbs_le_of_dvd_ne_zero coord_dvd hne
  have hpow_abs : ((3 : ℤ) ^ r).natAbs = 3 ^ r := by
    rw [Int.natAbs_pow]
    rfl
  rw [hpow_abs] at hle
  have hlt : r < 3 ^ r := Nat.lt_pow_self (by norm_num : 1 < 3)
  omega

private theorem smul_pow_matrix {R : Type u} [CommRing R] {N : ℕ}
    (c : R) (Y : Matrix (Fin N) (Fin N) R) :
    ∀ m : ℕ, (c • Y) ^ m = (c ^ m) • (Y ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, smul_pow_matrix c Y m, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← pow_succ, ← pow_succ]

private theorem natCast_matrix_eq_smul_one {R : Type u} [CommRing R] {N : ℕ} :
    ∀ n : ℕ, (n : Matrix (Fin N) (Fin N) R) = (n : R) • 1
  | 0 => by simp
  | n + 1 => by
      rw [Nat.cast_succ, Nat.cast_succ, natCast_matrix_eq_smul_one n, add_smul, one_smul]

private theorem add_cube_matrix {R : Type u} [CommRing R] {N : ℕ}
    (Z : Matrix (Fin N) (Fin N) R) :
    (1 + Z) ^ 3 = 1 + (3 : R) • Z + (3 : R) • Z ^ 2 + Z ^ 3 := by
  have htwo : ∀ A : Matrix (Fin N) (Fin N) R, (2 : R) • A = A + A := two_smul R
  have hthree : ∀ A : Matrix (Fin N) (Fin N) R, (3 : R) • A = A + A + A := fun A ↦ by
    have h3_eq : (3 : R) = 2 + 1 := by norm_num
    rw [h3_eq, add_smul, htwo A, one_smul]
  rw [hthree Z, hthree (Z ^ 2)]
  simp only [pow_succ, pow_zero, one_mul, mul_one, add_mul, mul_add]
  abel

private theorem three_ne_zero_ringOfIntegers (F : Type u) [Field F] [NumberField F] :
    (3 : 𝓞 F) ≠ 0 := by
  intro h3
  have _ : CharZero (𝓞 F) := inferInstance
  exact absurd (Nat.cast_eq_zero.mp h3) (by norm_num)

private theorem dvd_succ_pow_of_cube_eq_one (F : Type u) [Field F] [NumberField F]
    {N : ℕ} {γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F)} (hpow : γ ^ 3 = 1)
    {t : ℕ} (hdvd : ∀ i j : Fin N, (3 : 𝓞 F) ^ (t + 1) ∣ matrixDeviation γ i j) :
    ∀ i j : Fin N, (3 : 𝓞 F) ^ (t + 2) ∣ matrixDeviation γ i j := by
  choose Y hY using hdvd
  let M : Matrix (Fin N) (Fin N) (𝓞 F) := Matrix.of Y
  have hZ : matrixDeviation γ = ((3 : 𝓞 F) ^ (t + 1)) • M :=
    Matrix.ext fun i j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply]
      exact hY i j
  have h1Z : (1 + matrixDeviation γ) ^ 3 = 1 := by
    rw [one_add_matrixDeviation]
    exact congr_arg Subtype.val hpow
  rw [add_cube_matrix] at h1Z
  intro i j
  have hij :
      ((3 : 𝓞 F) • matrixDeviation γ + (3 : 𝓞 F) • (matrixDeviation γ) ^ 2 +
        (matrixDeviation γ) ^ 3) i j = 0 := by
    have hsub :
        (1 + (3 : 𝓞 F) • matrixDeviation γ + (3 : 𝓞 F) • (matrixDeviation γ) ^ 2 +
            (matrixDeviation γ) ^ 3) - 1 = 0 :=
      sub_eq_zero.mpr h1Z
    have hsimp :
        (1 + (3 : 𝓞 F) • matrixDeviation γ + (3 : 𝓞 F) • (matrixDeviation γ) ^ 2 +
            (matrixDeviation γ) ^ 3) - 1 =
          (3 : 𝓞 F) • matrixDeviation γ + (3 : 𝓞 F) • (matrixDeviation γ) ^ 2 +
            (matrixDeviation γ) ^ 3 := by
      abel
    rw [hsimp] at hsub
    exact congr_fun (congr_fun hsub i) j
  rw [hZ, smul_pow_matrix, smul_pow_matrix] at hij
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
  have hMi : M i j = Y i j := rfl
  rw [hMi] at hij
  let W : 𝓞 F :=
    (3 : 𝓞 F) ^ t * (M ^ 2) i j + (3 : 𝓞 F) ^ (2 * t) * (M ^ 3) i j
  have hfactor :
      (3 : 𝓞 F) ^ (t + 2) * (Y i j + (3 : 𝓞 F) * W) = 0 := by
    calc (3 : 𝓞 F) ^ (t + 2) * (Y i j + (3 : 𝓞 F) * W)
        = (3 : 𝓞 F) * ((3 : 𝓞 F) ^ (t + 1) * Y i j) +
            (3 : 𝓞 F) * (((3 : 𝓞 F) ^ (t + 1)) ^ 2 * (M ^ 2) i j) +
            ((3 : 𝓞 F) ^ (t + 1)) ^ 3 * (M ^ 3) i j := by
              dsimp [W]
              ring
      _ = 0 := hij
  have hpow_ne : (3 : 𝓞 F) ^ (t + 2) ≠ 0 :=
    pow_ne_zero (t + 2) (three_ne_zero_ringOfIntegers F)
  have hYW : Y i j + (3 : 𝓞 F) * W = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hpow_ne
  have hY_dvd : (3 : 𝓞 F) ∣ Y i j :=
    ⟨-W, by linear_combination hYW⟩
  rcases hY_dvd with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [hY i j, hu]
  ring

private theorem dvd_succ_pow_of_prime_ne_three_pow_eq_one (F : Type u) [Field F] [NumberField F]
    {N : ℕ} {γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F)}
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hpow : γ ^ p = 1)
    {t : ℕ} (hdvd : ∀ i j : Fin N, (3 : 𝓞 F) ^ (t + 1) ∣ matrixDeviation γ i j) :
    ∀ i j : Fin N, (3 : 𝓞 F) ^ (t + 2) ∣ matrixDeviation γ i j := by
  choose Y hY using hdvd
  let M : Matrix (Fin N) (Fin N) (𝓞 F) := Matrix.of Y
  have hZ : matrixDeviation γ = ((3 : 𝓞 F) ^ (t + 1)) • M :=
    Matrix.ext fun i j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply]
      exact hY i j
  have hZ_pow :
      ∀ m : ℕ, (matrixDeviation γ) ^ m = (((3 : 𝓞 F) ^ (t + 1)) ^ m) • (M ^ m) :=
    fun m ↦ by rw [hZ, smul_pow_matrix]
  have h1Z : (matrixDeviation γ + 1) ^ p = 1 := by
    rw [add_comm, one_add_matrixDeviation]
    exact congr_arg Subtype.val hpow
  have hexp := (Commute.one_right (matrixDeviation γ)).add_pow p
  rw [h1Z] at hexp
  have hp_two : 2 ≤ p := hp.two_le
  obtain ⟨q, hpq⟩ : ∃ q : ℕ, p = q + 2 := ⟨p - 2, by omega⟩
  have hsplit :
      (∑ m ∈ Finset.range (p + 1),
          (matrixDeviation γ) ^ m * (1 : Matrix (Fin N) (Fin N) (𝓞 F)) ^ (p - m) *
            (p.choose m : Matrix (Fin N) (Fin N) (𝓞 F))) =
        1 + (matrixDeviation γ) * (p : Matrix (Fin N) (Fin N) (𝓞 F)) +
          ∑ m ∈ Finset.range (q + 1),
            (matrixDeviation γ) ^ (m + 2) *
              (p.choose (m + 2) : Matrix (Fin N) (Fin N) (𝓞 F)) := by
    have hp1 : p + 1 = q + 1 + 1 + 1 := by omega
    rw [hp1, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      pow_one, Nat.choose_one_right, add_assoc]
    abel
  rw [hsplit] at hexp
  intro i j
  have hsum_zero :
      ((matrixDeviation γ) * (p : Matrix (Fin N) (Fin N) (𝓞 F)) +
        ∑ m ∈ Finset.range (q + 1),
          (matrixDeviation γ) ^ (m + 2) *
            (p.choose (m + 2) : Matrix (Fin N) (Fin N) (𝓞 F))) i j = 0 := by
    have hsub :
        (1 + (matrixDeviation γ) * (p : Matrix (Fin N) (Fin N) (𝓞 F)) +
            ∑ m ∈ Finset.range (q + 1),
              (matrixDeviation γ) ^ (m + 2) *
                (p.choose (m + 2) : Matrix (Fin N) (Fin N) (𝓞 F))) - 1 = 0 :=
      sub_eq_zero.mpr hexp.symm
    have hsimp :
        (1 + (matrixDeviation γ) * (p : Matrix (Fin N) (Fin N) (𝓞 F)) +
            ∑ m ∈ Finset.range (q + 1),
              (matrixDeviation γ) ^ (m + 2) *
                (p.choose (m + 2) : Matrix (Fin N) (Fin N) (𝓞 F))) - 1 =
          (matrixDeviation γ) * (p : Matrix (Fin N) (Fin N) (𝓞 F)) +
            ∑ m ∈ Finset.range (q + 1),
              (matrixDeviation γ) ^ (m + 2) *
                (p.choose (m + 2) : Matrix (Fin N) (Fin N) (𝓞 F)) := by
      abel
    rw [hsimp] at hsub
    exact congr_fun (congr_fun hsub i) j
  have hmul_natCast :
      ∀ (A : Matrix (Fin N) (Fin N) (𝓞 F)) (n : ℕ),
        (A * (n : Matrix (Fin N) (Fin N) (𝓞 F))) i j = (n : 𝓞 F) * A i j := by
    intro A n
    rw [natCast_matrix_eq_smul_one n, mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.add_apply, Matrix.sum_apply, hmul_natCast, hY i j] at hsum_zero
  let S : 𝓞 F :=
    ∑ m ∈ Finset.range (q + 1),
      (p.choose (m + 2) : 𝓞 F) *
        ((3 : 𝓞 F) ^ t * ((3 : 𝓞 F) ^ (t + 1)) ^ m * (M ^ (m + 2)) i j)
  have htail :
      (∑ m ∈ Finset.range (q + 1),
          ((matrixDeviation γ) ^ (m + 2) *
            (p.choose (m + 2) : Matrix (Fin N) (Fin N) (𝓞 F))) i j) =
        (3 : 𝓞 F) ^ (t + 2) * S := by
    dsimp [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hmul_natCast, hZ_pow (m + 2), Matrix.smul_apply, smul_eq_mul]
    ring
  rw [htail] at hsum_zero
  have hfactor :
      (3 : 𝓞 F) ^ (t + 1) * ((p : 𝓞 F) * Y i j + (3 : 𝓞 F) * S) = 0 := by
    calc (3 : 𝓞 F) ^ (t + 1) * ((p : 𝓞 F) * Y i j + (3 : 𝓞 F) * S)
        = (p : 𝓞 F) * ((3 : 𝓞 F) ^ (t + 1) * Y i j) + (3 : 𝓞 F) ^ (t + 2) * S := by ring
      _ = 0 := hsum_zero
  have hpow_ne : (3 : 𝓞 F) ^ (t + 1) ≠ 0 :=
    pow_ne_zero (t + 1) (three_ne_zero_ringOfIntegers F)
  have hpY : (p : 𝓞 F) * Y i j + (3 : 𝓞 F) * S = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hpow_ne
  have hdvd_pY : (3 : 𝓞 F) ∣ (p : 𝓞 F) * Y i j :=
    ⟨-S, by linear_combination hpY⟩
  have hdvd_Y : (3 : 𝓞 F) ∣ Y i j :=
    dvd_of_three_dvd_natCast_mul F hp hp3 hdvd_pY
  rcases hdvd_Y with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [hY i j, hu]
  ring

/-- **Minkowski $3$-adic valuation tower**: if $\gamma \in \Gamma_N(\mathcal{O}_F, 3)$ satisfies
$\gamma^p = 1$ for a prime $p$, then $(3 : \mathcal{O}_F)^r$ divides every entry of
`matrixDeviation γ` for all $r \in \mathbb{N}$ (`\label{vt-ctf:prop-three-adic-tower}`). -/
theorem forall_three_pow_dvd_matrixDeviation (F : Type u) [Field F] [NumberField F]
    {N : ℕ} {γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F)}
    (hγ : γ ∈ prinCongSubgroup (𝓞 F) N 3) {p : ℕ} (hp : p.Prime) (hpow : γ ^ p = 1) :
    ∀ (r : ℕ) (i j : Fin N), (3 : 𝓞 F) ^ r ∣ matrixDeviation γ i j := by
  have hsucc : ∀ t : ℕ, ∀ i j : Fin N, (3 : 𝓞 F) ^ (t + 1) ∣ matrixDeviation γ i j := by
    intro t
    induction t with
    | zero =>
        intro i j
        rw [zero_add, pow_one]
        exact (mem_prinCongSubgroup_iff_dvd_deviation.mp hγ) i j
    | succ t ih =>
        by_cases hp3 : p = 3
        · subst hp3
          exact dvd_succ_pow_of_cube_eq_one F hpow ih
        · exact dvd_succ_pow_of_prime_ne_three_pow_eq_one F hp hp3 hpow ih
  intro r i j
  cases r with
  | zero =>
      rw [pow_zero]
      exact one_dvd _
  | succ t =>
      exact hsucc t i j

private theorem eq_one_of_prime_pow_eq_one (F : Type u) [Field F] [NumberField F]
    {N : ℕ} {γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F)}
    (hγ : γ ∈ prinCongSubgroup (𝓞 F) N 3) {p : ℕ} (hp : p.Prime) (hpow : γ ^ p = 1) :
    γ = 1 := by
  apply matrixDeviation_eq_zero_iff.mp
  refine Matrix.ext fun i j ↦ ?_
  exact eq_zero_of_forall_three_pow_dvd F fun r ↦
    forall_three_pow_dvd_matrixDeviation F hγ hp hpow r i j

/-- **Minkowski's torsion-freeness theorem**: over the ring of integers $\mathcal{O}_F$ of any
number field $F$, every finite-order element of the level-$3$ principal congruence subgroup
$\Gamma_N(\mathcal{O}_F, 3)$ is trivial (`\label{vt-ctf:thm-torsion-free}`). -/
theorem prinCongSubgroup_three_torsion_free (F : Type u) [Field F] [NumberField F]
    {N : ℕ} {γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F)}
    (hγ : γ ∈ prinCongSubgroup (𝓞 F) N 3) {k : ℕ} (hk : 0 < k) (hpow : γ ^ k = 1) :
    γ = 1 := by
  induction k using Nat.strongRecOn generalizing γ with
  | ind k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        simpa using hpow
      · have hp : k.minFac.Prime := Nat.minFac_prime hk1
        obtain ⟨m, hkm⟩ := Nat.minFac_dvd k
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · omega
          · exact hpos
        have hm_lt : m < k := by
          calc m = 1 * m := (one_mul m).symm
            _ < k.minFac * m := Nat.mul_lt_mul_of_pos_right hp.one_lt hm_pos
            _ = k := hkm.symm
        have hδ_mem : γ ^ m ∈ prinCongSubgroup (𝓞 F) N 3 :=
          Subgroup.pow_mem (prinCongSubgroup (𝓞 F) N 3) hγ m
        have hδ_pow : (γ ^ m) ^ k.minFac = 1 := by
          rw [← pow_mul, mul_comm, ← hkm]
          exact hpow
        have hδ_eq : γ ^ m = 1 :=
          eq_one_of_prime_pow_eq_one F hδ_mem hp hδ_pow
        exact ih m hm_lt hγ hm_pos hδ_eq

/-! ### 3. `ℤ`-Basis Quotient Equivalence and Finite Index Bound -/

/-- Canonical additive equivalence
$\mathcal{O}_F / (m) \simeq_+ (\iota \to \mathbb{Z}/m\mathbb{Z})$ induced by a $\mathbb{Z}$-basis
of the ring of integers $\mathcal{O}_F$ (`\label{vt-ctf:def-mod-span-equiv}`). -/
@[expose]
def ringOfIntegersModSpanEquiv (F : Type u) [Field F] [NumberField F] (m : ℕ) :
    (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) ≃+
      (Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ZMod m) :=
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  let φ : 𝓞 F →+ (Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ZMod m) :=
    { toFun := fun x s ↦ (b.repr x s : ZMod m)
      map_zero' := by
        ext s
        simp
      map_add' := fun x y ↦ by
        ext s
        simp }
  have hsurj : Function.Surjective φ := by
    intro f
    choose z hz using fun s ↦ ZMod.intCast_surjective (f s)
    let g : Module.Free.ChooseBasisIndex ℤ (𝓞 F) →₀ ℤ :=
      Finsupp.equivFunOnFinite.symm z
    refine ⟨b.repr.symm g, ?_⟩
    ext s
    change (b.repr (b.repr.symm g) s : ZMod m) = f s
    rw [LinearEquiv.apply_symm_apply]
    exact hz s
  have hker : φ.ker = (Ideal.span {(m : 𝓞 F)}).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton]
    have hzero :
        φ x = 0 ↔ ∀ s, ((b.repr x s : ℤ) : ZMod m) = 0 := by
      simp [φ, funext_iff]
    rw [hzero]
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hdvd
      choose c hc using hdvd
      let g : Module.Free.ChooseBasisIndex ℤ (𝓞 F) →₀ ℤ :=
        Finsupp.equivFunOnFinite.symm c
      refine ⟨b.repr.symm g, ?_⟩
      apply b.repr.injective
      ext s
      have hmul : (m : 𝓞 F) * b.repr.symm g = (m : ℤ) • b.repr.symm g := by
        rw [← Int.cast_natCast m, zsmul_eq_mul]
      rw [hmul, map_zsmul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul]
      exact hc s
    · rintro ⟨y, rfl⟩ s
      have hmul : (m : 𝓞 F) * y = (m : ℤ) • y := by
        rw [← Int.cast_natCast m, zsmul_eq_mul]
      rw [hmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right (m : ℤ) (b.repr y s)
  (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Explicit coordinate formula for `ringOfIntegersModSpanEquiv F m` on a residue class
`Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)}) x` (`\label{vt-ctf:prop-mod-span-mk}`). -/
@[simp]
theorem ringOfIntegersModSpanEquiv_mk_apply (F : Type u) [Field F] [NumberField F]
    (m : ℕ) (x : 𝓞 F) (s : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ringOfIntegersModSpanEquiv F m (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)}) x) s =
      ((Module.Free.chooseBasis ℤ (𝓞 F)).repr x s : ZMod m) :=
  rfl

/-- Inverse evaluation of `ringOfIntegersModSpanEquiv F m` on any integer coordinate family
`s ↦ (z s : ZMod m)`, reconstructing the residue class of the corresponding $\mathbb{Z}$-basis
combination (`\label{vt-ctf:prop-mod-span-symm}`). -/
theorem ringOfIntegersModSpanEquiv_symm_apply (F : Type u) [Field F] [NumberField F]
    (m : ℕ) (z : Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℤ) :
    (ringOfIntegersModSpanEquiv F m).symm (fun s ↦ (z s : ZMod m)) =
      Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)})
        ((Module.Free.chooseBasis ℤ (𝓞 F)).repr.symm (Finsupp.equivFunOnFinite.symm z)) := by
  apply (ringOfIntegersModSpanEquiv F m).injective
  rw [AddEquiv.apply_symm_apply]
  ext s
  rw [ringOfIntegersModSpanEquiv_mk_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Finiteness and exact cardinality $|\mathcal{O}_F / (m)| = m^{[F : \mathbb{Q}]}$, together with
finite index and the bound
$[\mathrm{SL}_N(\mathcal{O}_F) : \Gamma_N(\mathcal{O}_F, m)] \le m^{[F : \mathbb{Q}] N^2}$ for
every $m \ge 1$ (`\label{vt-ctf:thm-index-bound}`). -/
theorem prinCongSubgroup_index_le_pow (F : Type u) [Field F] [NumberField F]
    (N m : ℕ) [NeZero m] :
    Finite (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) ∧
      Nat.card (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) = m ^ Module.finrank ℚ F ∧
      (prinCongSubgroup (𝓞 F) N m).FiniteIndex ∧
      (prinCongSubgroup (𝓞 F) N m).index ≤ m ^ (Module.finrank ℚ F * N ^ 2) := by
  let Q := 𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let e := ringOfIntegersModSpanEquiv F m
  have hQ_fin : Finite Q := Finite.of_equiv (ι → ZMod m) e.symm.toEquiv
  have hcard_ι : Fintype.card ι = Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 F), NumberField.RingOfIntegers.rank F]
  have hcard_zmod : Nat.card (ZMod m) = m := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hQ_card : Nat.card Q = m ^ Module.finrank ℚ F := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, hcard_zmod, Nat.card_eq_fintype_card, hcard_ι]
  let redHom :
      Matrix.SpecialLinearGroup (Fin N) (𝓞 F) →* Matrix.SpecialLinearGroup (Fin N) Q :=
    Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)}))
  have hprin_eq : prinCongSubgroup (𝓞 F) N m = redHom.ker :=
    Subgroup.ext fun _ ↦ mem_prinCongSubgroup_iff
  have hMat_fin : Finite (Matrix (Fin N) (Fin N) Q) := inferInstance
  have hSL_fin : Finite (Matrix.SpecialLinearGroup (Fin N) Q) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hran_fin : Finite redHom.range :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hcard_mat : Nat.card (Matrix (Fin N) (Fin N) Q) = m ^ (Module.finrank ℚ F * N ^ 2) := by
    let fEquiv : Matrix (Fin N) (Fin N) Q ≃ (Fin N × Fin N → Q) :=
      Equiv.curry (Fin N) (Fin N) Q |>.symm
    rw [Nat.card_congr fEquiv, Nat.card_fun, hQ_card, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]
  have hcard_sl :
      Nat.card (Matrix.SpecialLinearGroup (Fin N) Q) ≤ m ^ (Module.finrank ℚ F * N ^ 2) := by
    rw [← hcard_mat]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hcard_ran : Nat.card redHom.range ≤ m ^ (Module.finrank ℚ F * N ^ 2) :=
    le_trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) hcard_sl
  have hidx_eq : (prinCongSubgroup (𝓞 F) N m).index = Nat.card redHom.range := by
    rw [hprin_eq, Subgroup.index_ker]
  have hpos : 0 < Nat.card redHom.range := Nat.card_pos
  have hfinIdx : (prinCongSubgroup (𝓞 F) N m).FiniteIndex :=
    ⟨hidx_eq ▸ ne_of_gt hpos⟩
  exact ⟨hQ_fin, hQ_card, hfinIdx, hidx_eq ▸ hcard_ran⟩


/-! ### 4. Discriminant Logarithm Lower Bounds, Exponential Estimates, and Level Sharpness -/

/-- Lower bound `1 / 2 ≤ log(2 |D_F|)` from `discr F ≠ 0` (`\label{vt-ctf:prop-discr-log}`). -/
theorem half_le_log_two_discr (F : Type u) [Field F] [NumberField F] :
    (1 : ℝ) / 2 ≤ Real.log (2 * ((NumberField.discr F).natAbs : ℝ)) := by
  have hexp_le : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at hneg
    have hpos : (0 : ℝ) < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp ((1 : ℝ) / 2) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp ((1 : ℝ) / 2)
          = (-(1 / 2 : ℝ) + 1) * Real.exp ((1 : ℝ) / 2) := by ring
        _ ≤ (Real.exp ((1 : ℝ) / 2))⁻¹ * Real.exp ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hneg hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have h1 : (1 : ℝ) ≤ ((NumberField.discr F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_le
    |>.trans (Real.log_le_log (by norm_num) (by linarith))

/-- Nonnegativity of `log(2 |D_F|)` (`\label{vt-ctf:prop-discr-log}`). -/
theorem log_two_discr_nonneg (F : Type u) [Field F] [NumberField F] :
    0 ≤ Real.log (2 * ((NumberField.discr F).natAbs : ℝ)) :=
  le_trans (by norm_num) (half_le_log_two_discr F)

/-- Explicit single-exponential discriminant bound for the level-three congruence index factor
`3 ^ ([F : ℚ] * N ^ 2)` when `1 ≤ N` (`\label{vt-ctf:prop-discr-log}`). -/
theorem three_pow_le_exp_discr (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) :
    ((3 ^ (Module.finrank ℚ F * N ^ 2) : ℕ) : ℝ) ≤
      Real.exp (6 * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 3 *
        Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) := by
  have h3_exp : (3 : ℝ) ≤ Real.exp 3 := by
    have hexp := Real.add_one_le_exp (3 : ℝ)
    linarith
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hmul_pos : 0 < Module.finrank ℚ F ^ 2 * N :=
    Nat.mul_pos (Nat.pow_pos hd) hN
  have hnat_le : Module.finrank ℚ F * N ^ 2 ≤ (Module.finrank ℚ F * N) ^ 3 := by
    calc Module.finrank ℚ F * N ^ 2
        ≤ (Module.finrank ℚ F * N ^ 2) * (Module.finrank ℚ F ^ 2 * N) :=
          Nat.le_mul_of_pos_right _ hmul_pos
      _ = (Module.finrank ℚ F * N) ^ 3 := by ring
  have hreal_le :
      ((Module.finrank ℚ F * N ^ 2 : ℕ) : ℝ) ≤
        ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hnat_le
  have hlog : (1 : ℝ) / 2 ≤ Real.log (2 * ((NumberField.discr F).natAbs : ℝ)) :=
    half_le_log_two_discr F
  have hcube_nonneg : 0 ≤ ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 3 := by positivity
  calc ((3 ^ (Module.finrank ℚ F * N ^ 2) : ℕ) : ℝ)
      = (3 : ℝ) ^ (Module.finrank ℚ F * N ^ 2) := by
          push_cast
          rfl
    _ ≤ (Real.exp 3) ^ (Module.finrank ℚ F * N ^ 2) :=
        pow_le_pow_left₀ (by norm_num) h3_exp _
    _ = Real.exp (((Module.finrank ℚ F * N ^ 2 : ℕ) : ℝ) * 3) :=
        (Real.exp_nat_mul 3 (Module.finrank ℚ F * N ^ 2)).symm
    _ ≤ Real.exp (6 * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 3 *
          Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) := by
        apply Real.exp_le_exp.mpr
        nlinarith

/-- Explicit single-exponential discriminant bound for `(2 * |D_F|) ^ ([F : ℚ] * N ^ 3)` when
`1 ≤ N` (`\label{vt-ctf:prop-discr-log}`). -/
theorem discr_pow_le_exp_discr (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) :
    (((2 * (NumberField.discr F).natAbs) ^ (Module.finrank ℚ F * N ^ 3) : ℕ) : ℝ) ≤
      Real.exp (48 * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 6 *
        Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) := by
  have hd_abs_pos : 0 < (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hbase_pos : (0 : ℝ) < 2 * ((NumberField.discr F).natAbs : ℝ) := by positivity
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hmul_pos : 0 < Module.finrank ℚ F ^ 5 * N ^ 3 :=
    Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos hN)
  have hnat_le : Module.finrank ℚ F * N ^ 3 ≤ 48 * (Module.finrank ℚ F * N) ^ 6 := by
    have hstep1 : Module.finrank ℚ F * N ^ 3 ≤ (Module.finrank ℚ F * N) ^ 6 := by
      calc Module.finrank ℚ F * N ^ 3
          ≤ (Module.finrank ℚ F * N ^ 3) * (Module.finrank ℚ F ^ 5 * N ^ 3) :=
            Nat.le_mul_of_pos_right _ hmul_pos
        _ = (Module.finrank ℚ F * N) ^ 6 := by ring
    exact le_trans hstep1 (Nat.le_mul_of_pos_left _ (by norm_num))
  have hreal_le :
      ((Module.finrank ℚ F * N ^ 3 : ℕ) : ℝ) ≤
        48 * ((Module.finrank ℚ F * N : ℕ) ^ 6 : ℝ) := by
    exact_mod_cast hnat_le
  calc (((2 * (NumberField.discr F).natAbs) ^ (Module.finrank ℚ F * N ^ 3) : ℕ) : ℝ)
      = (2 * ((NumberField.discr F).natAbs : ℝ)) ^ (Module.finrank ℚ F * N ^ 3) := by
          push_cast
          rfl
    _ = (Real.exp (Real.log (2 * ((NumberField.discr F).natAbs : ℝ)))) ^
          (Module.finrank ℚ F * N ^ 3) := by
          rw [Real.exp_log hbase_pos]
    _ = Real.exp (((Module.finrank ℚ F * N ^ 3 : ℕ) : ℝ) *
          Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) :=
        (Real.exp_nat_mul (Real.log (2 * ((NumberField.discr F).natAbs : ℝ)))
          (Module.finrank ℚ F * N ^ 3)).symm
    _ ≤ Real.exp (48 * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) := by
        apply Real.exp_le_exp.mpr
        refine mul_le_mul_of_nonneg_right ?_ (log_two_discr_nonneg F)
        simpa using hreal_le

/-- Companion matrix $\begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$
of $X^2 + X + 1$, witnessing nontrivial $3$-torsion at congruence level $m = 1$
(`\label{vt-ctf:def-companion-order-three}`). -/
@[expose]
def companionOrderThreeSL2 : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![(0 : ℤ), -1], ![1, -1]], by
    rw [Matrix.det_fin_two_of]
    norm_num⟩

/-- Exact order-$3$ torsion of `companionOrderThreeSL2` inside $\Gamma_2(\mathbb{Z}, 1)$ and
non-membership in $\Gamma_2(\mathbb{Z}, 3)$ (`\label{vt-ctf:prop-sharpness-level-one}`). -/
theorem companionOrderThreeSL2_order_three :
    companionOrderThreeSL2 ∈ prinCongSubgroup ℤ 2 1 ∧
      companionOrderThreeSL2 ^ 3 = 1 ∧
      companionOrderThreeSL2 ≠ 1 ∧
      companionOrderThreeSL2 ∉ prinCongSubgroup ℤ 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_prinCongSubgroup_iff_dvd_deviation]
    intro i j
    exact one_dvd _
  · apply Subtype.ext
    rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_one]
    refine Matrix.ext fun i j ↦ ?_
    have h3 :
        companionOrderThreeSL2.1 ^ 3 =
          companionOrderThreeSL2.1 * companionOrderThreeSL2.1 * companionOrderThreeSL2.1 := by
      rw [pow_succ, sq]
    rw [h3]
    fin_cases i
    · fin_cases j
      · simp [companionOrderThreeSL2, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [companionOrderThreeSL2, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [companionOrderThreeSL2, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [companionOrderThreeSL2, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h1
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 0
    simp [companionOrderThreeSL2] at h00
  · intro h3
    have hdvd := (mem_prinCongSubgroup_iff_dvd_deviation.mp h3) 1 0
    have hval : matrixDeviation companionOrderThreeSL2 1 0 = 1 := by
      simp [matrixDeviation, companionOrderThreeSL2]
    rw [hval] at hdvd
    norm_num at hdvd

/-- Trace $-1$ and nontriviality of the square of `companionOrderThreeSL2` in
$\mathrm{SL}_2(\mathbb{Z})$ (`\label{vt-ctf:prop-companion-trace}`). -/
theorem companionOrderThreeSL2_trace_and_sq :
    companionOrderThreeSL2.1.trace = -1 ∧
      companionOrderThreeSL2 ^ 2 ≠ 1 := by
  refine ⟨?_, ?_⟩
  · simp [companionOrderThreeSL2, Matrix.trace, Fin.sum_univ_two]
  · intro hsq
    have h01 := congr_fun (congr_fun (congr_arg Subtype.val hsq) 0) 1
    rw [SpecialLinearGroup.coe_pow, sq] at h01
    simp [companionOrderThreeSL2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Sharpness at congruence level $m = 2$ via nontrivial $2$-torsion
$-I_2 \in \Gamma_2(\mathbb{Z}, 2)$, paired with the concrete rational specialization
$[\mathrm{SL}_N(\mathcal{O}_{\mathbb{Q}}) : \Gamma_N(\mathcal{O}_{\mathbb{Q}}, 3)] \le 3^{N^2}$
(`\label{vt-ctf:cor-level-two-and-rat}`). -/
theorem level_two_torsion_and_rat_index (N : ℕ) :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ prinCongSubgroup ℤ 2 2 ∧
      (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ^ 2 = 1 ∧
      (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ≠ 1 ∧
      (prinCongSubgroup (𝓞 ℚ) N 3).index ≤ 3 ^ (N ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_prinCongSubgroup_iff_dvd_deviation]
    intro i j
    fin_cases i
    · fin_cases j
      · exact ⟨-1, by simp [matrixDeviation]⟩
      · exact ⟨0, by simp [matrixDeviation]⟩
    · fin_cases j
      · exact ⟨0, by simp [matrixDeviation]⟩
      · exact ⟨-1, by simp [matrixDeviation]⟩
  · apply Subtype.ext
    simp [sq]
  · intro h1
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 0
    simp at h00
  · have hidx := (prinCongSubgroup_index_le_pow ℚ N 3).2.2.2
    simpa [Module.finrank_self] using hidx


end PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree

end
