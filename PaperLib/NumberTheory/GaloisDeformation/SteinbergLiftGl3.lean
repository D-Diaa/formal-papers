/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.Nilpotent.Defs

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Steinberg Monodromy and Smooth Local Lifting in Rank Three

When $\ell \neq p$, tame local Galois deformations at $v \mid p$ of residue cardinality $q_v$ are
governed by $(N, \Phi)$ with $\Phi N = q_v N \Phi$. Following Clozel, Harris, and Taylor (*Publ.
Math. IHÉS* **108**, 2008, Section 2.4.3, Proposition 2.4.12) and Shotton (*Duke Math. J.* **167**,
2018, Sections 3–4), at a Steinberg point in rank $n = 3$ residual monodromy is conjugate to
$N_{\mathrm{St}} = E_{0,1} + E_{1,2}$, cutting out a formally smooth local framed lifting problem of
relative tangent dimension $n^2 = 9$ and DVR Krull dimension $1 + 9 = 10$.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.SteinbergLiftGl3
/-! ### 1. Subtraction-Free $\ell \neq p$ Steinberg Local Places and Dimension Invariants -/
/-- Shift parameters encoding $\ell = 2 s_\ell + 5 \ge 5$ and $q_v = (s_q + 2)^{s_f + 1} \ge 2$. -/
structure SteinbergLocalPlace where
  /-- Shift parameter $s_\ell \in \mathbb{N}$ determining $\ell = 2 s_\ell + 5$. -/
  primeShift : ℕ
  /-- Shift parameter $s_q \in \mathbb{N}$ determining $p_0 = s_q + 2$. -/
  qBaseShift : ℕ
  /-- Shift parameter $s_f \in \mathbb{N}$ determining $f_v = s_f + 1$. -/
  inertShift : ℕ
/-- Odd coefficient prime parameter $\ell = 2 s_\ell + 5 \ge 5$. -/
def steinbergEll (P : SteinbergLocalPlace) : ℕ := 2 * P.primeShift + 5
/-- Base residue cardinality parameter $p_0 = s_q + 2 \ge 2$. -/
def steinbergQBase (P : SteinbergLocalPlace) : ℕ := P.qBaseShift + 2
/-- Positive inertial degree $f_v = s_f + 1 \ge 1$. -/
def steinbergInertDeg (P : SteinbergLocalPlace) : ℕ := P.inertShift + 1
/-- Local residue cardinality $q_v = (s_q + 2)^{s_f + 1} \ge 2$. -/
def steinbergResidueCard (P : SteinbergLocalPlace) : ℕ := (steinbergQBase P) ^ (steinbergInertDeg
    P)
/-- Simp unfolding rule for `steinbergResidueCard`. -/
@[scoped simp] theorem steinbergResidueCard_apply (P : SteinbergLocalPlace) : steinbergResidueCard
    P = (steinbergQBase P) ^ (steinbergInertDeg P) := rfl
/-- Positivity bounds $p_0 \ge 2$ and $f_v \ge 1$ for `SteinbergLocalPlace`. -/
theorem steinbergQBase_and_inertDeg_bounds (P : SteinbergLocalPlace) : 2 ≤ steinbergQBase P ∧ 1 ≤
    steinbergInertDeg P :=
  ⟨Nat.le_add_left 2 P.qBaseShift, Nat.le_add_left 1 P.inertShift⟩
/-- Every `SteinbergLocalPlace` has odd $\ell \ge 5$ and residue cardinality $q_v \ge 2$. -/
theorem steinbergLocalPlace_bounds (P : SteinbergLocalPlace) : 5 ≤ steinbergEll P ∧ Odd
    (steinbergEll P) ∧ 2 ≤ steinbergResidueCard P := by
  refine ⟨by unfold steinbergEll
             omega, ⟨P.primeShift + 2, by unfold steinbergEll
                                          ring⟩, ?_⟩
  rw [steinbergResidueCard_apply]
  unfold steinbergInertDeg
  rw [pow_succ]
  have hbase := (steinbergQBase_and_inertDeg_bounds P).1
  exact le_trans (by norm_num : 2 ≤ 1 * 2)
    (Nat.mul_le_mul (Nat.one_le_pow P.inertShift (steinbergQBase P) (by omega)) hbase)
/-- Multiplicative cyclotomic triple homomorphism $t \mapsto (t^{q^2}, t^q, t)$. -/
def steinbergCycloTripleHom {R : Type*} [CommRing R] (q : ℕ) : Rˣ →* Rˣ × Rˣ × Rˣ where
  toFun t := (t ^ (q ^ 2), (t ^ q, t))
  map_one' := Prod.ext (one_pow (q ^ 2)) (Prod.ext (one_pow q) rfl)
  map_mul' s t := Prod.ext (mul_pow s t (q ^ 2)) (Prod.ext (mul_pow s t q) rfl)
/-- Local-place specialization $t \mapsto (t^{q_v^2}, t^{q_v}, t)$ of `steinbergCycloTripleHom`. -/
def steinbergPlaceCycloHom (P : SteinbergLocalPlace) (R : Type*) [CommRing R] : Rˣ →* Rˣ × Rˣ × Rˣ
  := steinbergCycloTripleHom (steinbergResidueCard P)
/-- Consecutive $q$-power Steinberg eigenvalue ratio laws. -/
theorem steinbergPlaceCycloHom_ratios (P : SteinbergLocalPlace) {R : Type*} [CommRing R] (q : ℕ) (t
    : Rˣ) : (steinbergCycloTripleHom q t).1 = ((steinbergCycloTripleHom q t).2.1) ^ q ∧
    (steinbergPlaceCycloHom P R t).1 = ((steinbergPlaceCycloHom P R t).2.1) ^ (steinbergResidueCard
    P) ∧ (steinbergPlaceCycloHom P R t).2.1 = ((steinbergPlaceCycloHom P R t).2.2) ^
    (steinbergResidueCard P) := by
  have hpow : ∀ m : ℕ, t ^ (m ^ 2) = (t ^ m) ^ m := fun m ↦ by rw [← pow_mul, sq]
  exact ⟨hpow q, hpow (steinbergResidueCard P), rfl⟩
/-- Subtraction-free principal nilpotent conjugation-orbit dimension $\sum_{i < n} 2i$. -/
def steinbergNilpOrbitDim (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (2 * i)
/-- Adapted Steinberg Frobenius fiber dimension $n$. -/
def steinbergFrobFiberDim (n : ℕ) : ℕ := n
/-- Steinberg framed local relative tangent dimension $n(n-1) + n = n^2$. -/
def steinbergRelTangentDim (n : ℕ) : ℕ := steinbergNilpOrbitDim n + steinbergFrobFiberDim n
/-- Raw ambient framed $(N, \Phi)$ parameter dimension $2 n^2$. -/
def steinbergRawParamDim (n : ℕ) : ℕ := 2 * n ^ 2
/-- Universal framed Steinberg local deformation ring Krull dimension $1 + n^2$ over a DVR. -/
def steinbergDvrKrullDim (n : ℕ) : ℕ := 1 + steinbergRelTangentDim n
/-- For every rank $n \in \mathbb{N}$, orbit plus Frobenius fiber dimension equals $n^2$. -/
theorem steinbergRelTangentDim_eq_sq (n : ℕ) : steinbergRelTangentDim n = n ^ 2 ∧
    steinbergRawParamDim n = steinbergRelTangentDim n + n ^ 2 ∧ steinbergDvrKrullDim n = 1 + n ^ 2
    := by
  have hrel : steinbergRelTangentDim n = n ^ 2 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold steinbergRelTangentDim steinbergNilpOrbitDim steinbergFrobFiberDim at ih ⊢
      rw [Finset.sum_range_succ]
      linear_combination ih
  exact ⟨hrel, by rw [steinbergRawParamDim, hrel, two_mul], by rw [steinbergDvrKrullDim, hrel]⟩
/-- Parity guards for the rank-$n$ Steinberg orbit, relative tangent, and DVR dimensions. -/
theorem steinbergDim_parity_guards (n : ℕ) : Even (steinbergNilpOrbitDim n) ∧ (Odd
    (steinbergRelTangentDim n) ↔ Odd n) ∧ (Even (steinbergDvrKrullDim n) ↔ Odd n) := by
  have hsum_even : Even (steinbergNilpOrbitDim n) := by
    unfold steinbergNilpOrbitDim
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases ih with ⟨m, hm⟩
      exact ⟨m + k, by linear_combination hm⟩
  have hrel := (steinbergRelTangentDim_eq_sq n).1
  refine ⟨hsum_even, by rw [hrel, Nat.odd_pow_iff (by norm_num : 2 ≠ 0)], ?_⟩
  rw [(steinbergRelTangentDim_eq_sq n).2.2]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hn ↦ ?_⟩
  · rcases Nat.even_or_odd (n ^ 2) with ⟨t, ht⟩ | hodd
    · omega
    · exact (Nat.odd_pow_iff (by norm_num : 2 ≠ 0)).mp hodd
  · rcases (Nat.odd_pow_iff (by norm_num : 2 ≠ 0)).mpr hn with ⟨t, ht⟩
    exact ⟨t + 1, by linear_combination ht⟩
/-- Rank-three Steinberg dimension evaluation: orbit $6$, fiber $3$, tangent $9$, DVR $10$. -/
theorem steinbergDim_gl3_values : steinbergNilpOrbitDim 3 = 6 ∧ steinbergFrobFiberDim 3 = 3 ∧
    steinbergRelTangentDim 3 = 9 ∧ steinbergDvrKrullDim 3 = 10 := by
  refine ⟨?_, rfl, (steinbergRelTangentDim_eq_sq 3).1, (steinbergRelTangentDim_eq_sq 3).2.2⟩
  unfold steinbergNilpOrbitDim
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
/-- Raw ambient parameter decomposition $18 = 9 + 9$ in rank $n = 3$. -/
theorem steinbergRawParamDim_gl3 : steinbergRawParamDim 3 = 18 ∧ steinbergRawParamDim 3 =
    steinbergRelTangentDim 3 + 9 :=
  ⟨rfl, (congrArg (· + 9) (steinbergRelTangentDim_eq_sq 3).1).symm⟩
/-! ### 2. Principal Nilpotent Jordan Monodromy, Centralizer, and Bruhat Flag Rigidity -/
@[local simp]
private theorem slg_vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private theorem slg_forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, hk⟩ => absurd hk (by omega)
private theorem slg_matrix3_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 :
    A 1 2 = B 1 2) (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B :=
  Matrix.ext <| slg_forall_fin3 (slg_forall_fin3 h00 h01 h02) (slg_forall_fin3 h10 h11 h12)
    (slg_forall_fin3 h20 h21 h22)
private theorem slg_one_entries {R : Type*} [Semiring R] : (1 : Matrix (Fin 3) (Fin 3) R) =
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
  have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by norm_num)
  have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
  have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
  exact slg_matrix3_ext (Matrix.one_apply_eq 0) (Matrix.one_apply_ne h01) (Matrix.one_apply_ne h02)
    (Matrix.one_apply_ne h01.symm) (Matrix.one_apply_eq 1) (Matrix.one_apply_ne h12)
    (Matrix.one_apply_ne h02.symm) (Matrix.one_apply_ne h12.symm) (Matrix.one_apply_eq 2)
/-- Standard principal nilpotent Jordan monodromy matrix $N_{\mathrm{St}} = E_{0,1} + E_{1,2}$. -/
def steinbergStdNilp3 (R : Type*) [Semiring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
private theorem slg_mul_steinbergStdNilp3 {R : Type*} [Semiring R] (C : Matrix (Fin 3) (Fin 3) R) :
    C * steinbergStdNilp3 R = Matrix.of ![![0, C 0 0, C 0 1], ![0, C 1 0, C 1 1], ![0, C 2 0, C 2
    1]] := by
  refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [Matrix.mul_apply, Fin.sum_univ_three]
  all_goals dsimp [steinbergStdNilp3]
  all_goals simp only [mul_zero, mul_one, add_zero, zero_add]
private theorem slg_steinbergStdNilp3_mul {R : Type*} [Semiring R] (C : Matrix (Fin 3) (Fin 3) R) :
    steinbergStdNilp3 R * C = Matrix.of ![![C 1 0, C 1 1, C 1 2], ![C 2 0, C 2 1, C 2 2], ![0, 0,
    0]] := by
  refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [Matrix.mul_apply, Fin.sum_univ_three]
  all_goals dsimp [steinbergStdNilp3]
  all_goals simp only [zero_mul, one_mul, add_zero, zero_add]
/-- The square of `steinbergStdNilp3 R` equals $E_{0,2}$. -/
@[scoped simp] theorem steinbergStdNilp3_sq (R : Type*) [Semiring R] : (steinbergStdNilp3 R) ^ 2 =
    Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]] :=
  (sq (steinbergStdNilp3 R)).trans (slg_mul_steinbergStdNilp3 (steinbergStdNilp3 R))
/-- Cube vanishing and trace vanishing of `steinbergStdNilp3 R` and its square. -/
theorem steinbergStdNilp3_cube_and_trace (R : Type*) [Semiring R] : (steinbergStdNilp3 R) ^ 3 = 0 ∧
    Matrix.trace (steinbergStdNilp3 R) = 0 ∧ Matrix.trace ((steinbergStdNilp3 R) ^ 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_succ, steinbergStdNilp3_sq, slg_mul_steinbergStdNilp3]
    exact slg_matrix3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [Matrix.trace, Fin.sum_univ_three]
    dsimp [steinbergStdNilp3]
    simp only [add_zero]
  · rw [steinbergStdNilp3_sq, Matrix.trace, Fin.sum_univ_three]
    dsimp
    simp only [add_zero]
/-- Over any nontrivial semiring $R$, $N_{\mathrm{St}}$ has exact nilpotency index $3$. -/
theorem steinbergStdNilp3_index_three (R : Type*) [Semiring R] [Nontrivial R] : steinbergStdNilp3 R
    ≠ 0 ∧ (steinbergStdNilp3 R) ^ 2 ≠ 0 ∧ (steinbergStdNilp3 R) ^ 3 = 0 := by
  refine ⟨fun h ↦ one_ne_zero (congrFun (congrFun h 0) 1), ?_,
    (steinbergStdNilp3_cube_and_trace R).1⟩
  intro h
  have h02 := congrFun (congrFun h 0) 2
  rw [steinbergStdNilp3_sq] at h02
  exact one_ne_zero h02
/-- Centralizer $R$-subalgebra $\mathfrak{z}_{M_3(R)}(N_{\mathrm{St}})$. -/
def steinbergCentralizer3 (R : Type*) [CommRing R] : Subalgebra R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {C | C * steinbergStdNilp3 R = steinbergStdNilp3 R * C}
  mul_mem' {A B} hA hB := show (A * B) * _ = _ * (A * B) by
    rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  one_mem' := (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  add_mem' {A B} hA hB := show (A + B) * _ = _ * (A + B) by
    rw [Matrix.add_mul, Matrix.mul_add, hA, hB]
  zero_mem' := (Matrix.zero_mul _).trans (Matrix.mul_zero _).symm
  algebraMap_mem' r := Algebra.commutes r (steinbergStdNilp3 R)
/-- Membership in `steinbergCentralizer3 R` is commutation with `steinbergStdNilp3 R`. -/
@[scoped simp] theorem mem_steinbergCentralizer3_iff {R : Type*} [CommRing R] {C : Matrix (Fin 3)
    (Fin 3) R} : C ∈ steinbergCentralizer3 R ↔ C * steinbergStdNilp3 R = steinbergStdNilp3 R * C :=
  Iff.rfl
/-- Polynomial-in-$N_{\mathrm{St}}$ matrix $a I_3 + b N_{\mathrm{St}} + c N_{\mathrm{St}}^2$. -/
def steinbergPolyNilpMatrix3 {R : Type*} [CommRing R] (v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  v 0 • (1 : Matrix (Fin 3) (Fin 3) R) + v 1 • steinbergStdNilp3 R + v 2 • (steinbergStdNilp3 R ^ 2)
private theorem slg_polyNilpMatrix3_eq_of {R : Type*} [CommRing R] (v : Fin 3 → R) :
    steinbergPolyNilpMatrix3 v = Matrix.of ![![v 0, v 1, v 2], ![0, v 0, v 1], ![0, 0, v 0]] := by
  unfold steinbergPolyNilpMatrix3
  rw [slg_one_entries, steinbergStdNilp3_sq]
  refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  all_goals dsimp [steinbergStdNilp3]
  all_goals ring
/-- Commutation with $N_{\mathrm{St}}$ holds iff $C = C_{0,0} I_3 + C_{0,1} N_{\mathrm{St}} +
C_{0,2} N_{\mathrm{St}}^2$. -/
theorem mem_steinbergCentralizer3_iff_eq_poly {R : Type*} [CommRing R] (C : Matrix (Fin 3) (Fin 3)
    R) : C ∈ steinbergCentralizer3 R ↔ C = steinbergPolyNilpMatrix3 ![C 0 0, C 0 1, C 0 2] := by
  rw [mem_steinbergCentralizer3_iff, slg_mul_steinbergStdNilp3, slg_steinbergStdNilp3_mul,
    slg_polyNilpMatrix3_eq_of]
  refine ⟨fun h ↦ slg_matrix3_ext rfl rfl rfl (congrFun (congrFun h 0) 0).symm
    (congrFun (congrFun h 0) 1).symm (congrFun (congrFun h 0) 2).symm
    (congrFun (congrFun h 1) 0).symm (congrFun (congrFun h 2) 2)
    ((congrFun (congrFun h 0) 1).trans (congrFun (congrFun h 1) 2)).symm, fun h ↦ ?_⟩
  exact slg_matrix3_ext (congrFun (congrFun h 1) 0).symm (congrFun (congrFun h 1) 1).symm (congrFun
    (congrFun h 1) 2).symm (congrFun (congrFun h 2) 0).symm ((congrFun (congrFun h 1) 0).trans
    (congrFun (congrFun h 2) 1).symm) ((congrFun (congrFun h 1) 1).trans (congrFun (congrFun h 2)
    2).symm) rfl (congrFun (congrFun h 2) 0) (congrFun (congrFun h 2) 1)
/-- Coordinate $R$-linear isomorphism onto $\mathfrak{z}_{M_3(R)}(N_{\mathrm{St}})$. -/
def steinbergCentralizerEquiv3 (R : Type*) [CommRing R] : (Fin 3 → R) ≃ₗ[R] steinbergCentralizer3 R
    where
  toFun v := ⟨steinbergPolyNilpMatrix3 v, by
    have hN : steinbergStdNilp3 R ∈ steinbergCentralizer3 R := rfl
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _)
      (v 0)) (Subalgebra.smul_mem _ hN (v 1))) (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hN 2)
      (v 2))⟩
  map_add' u v := Subtype.ext <| by
    change steinbergPolyNilpMatrix3 (u + v) = steinbergPolyNilpMatrix3 u + steinbergPolyNilpMatrix3
      v
    unfold steinbergPolyNilpMatrix3
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r v := Subtype.ext <| by
    change steinbergPolyNilpMatrix3 (r • v) = r • steinbergPolyNilpMatrix3 v
    unfold steinbergPolyNilpMatrix3
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_smul, smul_add]
  invFun C := ![C.1 0 0, C.1 0 1, C.1 0 2]
  left_inv v := funext fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ | i
    · change (steinbergPolyNilpMatrix3 v) 0 0 = v 0
      rw [steinbergPolyNilpMatrix3, steinbergStdNilp3_sq, Matrix.add_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq]
      dsimp [steinbergStdNilp3]
      ring
    · change (steinbergPolyNilpMatrix3 v) 0 1 = v 1
      rw [steinbergPolyNilpMatrix3, steinbergStdNilp3_sq, Matrix.add_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply_ne (Fin.ne_of_val_ne (by norm_num))]
      dsimp [steinbergStdNilp3]
      ring
    · change (steinbergPolyNilpMatrix3 v) 0 ⟨2, hi⟩ = v ⟨2, hi⟩
      rw [steinbergPolyNilpMatrix3, steinbergStdNilp3_sq, Matrix.add_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply_ne (Fin.ne_of_val_ne (by norm_num))]
      dsimp [steinbergStdNilp3]
      ring
    · omega
  right_inv C := Subtype.ext ((mem_steinbergCentralizer3_iff_eq_poly C.1).mp C.2).symm
/-- Over any field $K$, $\mathfrak{z}_{M_3(K)}(N_{\mathrm{St}})$ has dimension $3$. -/
theorem finrank_steinbergCentralizer3 (K : Type*) [Field K] : Function.Bijective
    (steinbergCentralizerEquiv3 K) ∧ FiniteDimensional K (steinbergCentralizer3 K) ∧ Module.finrank
    K (steinbergCentralizer3 K) = 3 := by
  refine ⟨(steinbergCentralizerEquiv3 K).bijective,
    Module.Finite.equiv (steinbergCentralizerEquiv3 K), ?_⟩
  rw [← (steinbergCentralizerEquiv3 K).finrank_eq, Module.finrank_pi, Fintype.card_fin]
/-- Six-coordinate projection $\pi_{\mathrm{orb}} : M_3(R) \to R^6$. -/
def steinbergOrbitCoordMap3 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R →ₗ[R] (Fin 6 → R)
    where
  toFun X k :=
    if k.val = 0 then X 1 0 else if k.val = 1 then X 2 0 else if k.val = 2 then X 2 1
    else if k.val = 3 then X 0 0 - X 1 1 else if k.val = 4 then X 1 1 - X 2 2 else X 0 1 - X 1 2
  map_add' X Y := funext fun k ↦ by
    simp only [Matrix.add_apply, Pi.add_apply]
    split_ifs
    all_goals ring
  map_smul' r X := funext fun k ↦ by
    simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    all_goals ring
/-- Kernel of `steinbergOrbitCoordMap3 R` equals `steinbergCentralizer3 R`. -/
theorem ker_steinbergOrbitCoordMap3 (R : Type*) [CommRing R] : LinearMap.ker
    (steinbergOrbitCoordMap3 R) = (steinbergCentralizer3 R).toSubmodule := by
  ext X
  rw [LinearMap.mem_ker, Subalgebra.mem_toSubmodule, mem_steinbergCentralizer3_iff_eq_poly,
    slg_polyNilpMatrix3_eq_of]
  constructor
  · intro h
    have h3 : X 0 0 - X 1 1 = 0 := congrFun h 3
    have h4 : X 1 1 - X 2 2 = 0 := congrFun h 4
    exact slg_matrix3_ext rfl rfl rfl (congrFun h 0) (sub_eq_zero.mp h3).symm (sub_eq_zero.mp
      (congrFun h 5 : X 0 1 - X 1 2 = 0)).symm (congrFun h 1) (congrFun h 2) ((sub_eq_zero.mp
      h4).symm.trans (sub_eq_zero.mp h3).symm)
  · intro h
    ext ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
    · exact congrFun (congrFun h 1) 0
    · exact congrFun (congrFun h 2) 0
    · exact congrFun (congrFun h 2) 1
    · exact sub_eq_zero.mpr (congrFun (congrFun h 1) 1).symm
    · exact sub_eq_zero.mpr ((congrFun (congrFun h 1) 1).trans (congrFun (congrFun h 2) 2).symm)
    · exact sub_eq_zero.mpr (congrFun (congrFun h 1) 2).symm
    · omega
/-- Orbit quotient $R$-linear equivalence onto $R^6$. -/
def steinbergOrbitQuotEquiv3 (R : Type*) [CommRing R] : (Matrix (Fin 3) (Fin 3) R ⧸
    (steinbergCentralizer3 R).toSubmodule) ≃ₗ[R] (Fin 6 → R) := by
  let sec : (Fin 6 → R) →ₗ[R] Matrix (Fin 3) (Fin 3) R :=
    { toFun := fun u ↦ Matrix.of fun i j ↦
        if i.val = 0 then (if j.val = 0 then u 3 + u 4 else if j.val = 1 then u 5 else 0)
        else if i.val = 1 then (if j.val = 0 then u 0 else if j.val = 1 then u 4 else 0)
        else (if j.val = 0 then u 1 else if j.val = 1 then u 2 else 0)
      map_add' := fun u v ↦ Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
        split_ifs
        all_goals ring
      map_smul' := fun r u ↦ Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs
        all_goals ring }
  have hcomp : ∀ u : Fin 6 → R, steinbergOrbitCoordMap3 R (sec u) = u := fun u ↦ funext fun k ↦ by
    rcases k with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
    all_goals try rfl
    · exact add_sub_cancel_right (u 3) (u 4)
    · exact sub_zero (u 4)
    · exact sub_zero (u 5)
    · omega
  refine LinearEquiv.ofLinearMap
    ((steinbergCentralizer3 R).toSubmodule.liftQ (steinbergOrbitCoordMap3 R)
      (le_of_eq (ker_steinbergOrbitCoordMap3 R).symm))
    ((steinbergCentralizer3 R).toSubmodule.mkQ.comp sec) (LinearMap.ext hcomp)
    (Submodule.linearMap_qext _ (LinearMap.ext fun X ↦ ?_))
  change Submodule.Quotient.mk (sec (steinbergOrbitCoordMap3 R X)) = Submodule.Quotient.mk X
  rw [Submodule.Quotient.eq, ← ker_steinbergOrbitCoordMap3 R, LinearMap.mem_ker, map_sub, hcomp,
    sub_self]
/-- Over any field $K$, $M_3(K) / \mathfrak{z}_{M_3(K)}(N_{\mathrm{St}})$ has dimension $6$. -/
theorem finrank_steinbergOrbitQuot3 (K : Type*) [Field K] : Function.Bijective
    (steinbergOrbitQuotEquiv3 K) ∧ FiniteDimensional K (Matrix (Fin 3) (Fin 3) K ⧸
    (steinbergCentralizer3 K).toSubmodule) ∧ Module.finrank K (Matrix (Fin 3) (Fin 3) K ⧸
    (steinbergCentralizer3 K).toSubmodule) = 6 ∧ Module.finrank K (steinbergCentralizer3 K) +
    Module.finrank K (Matrix (Fin 3) (Fin 3) K ⧸ (steinbergCentralizer3 K).toSubmodule) =
    Module.finrank K (Matrix (Fin 3) (Fin 3) K) := by
  have h6 : Module.finrank K
      (Matrix (Fin 3) (Fin 3) K ⧸ (steinbergCentralizer3 K).toSubmodule) = 6 := by
    rw [(steinbergOrbitQuotEquiv3 K).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  refine ⟨(steinbergOrbitQuotEquiv3 K).bijective,
    Module.Finite.equiv (steinbergOrbitQuotEquiv3 K).symm, h6, ?_⟩
  rw [(finrank_steinbergCentralizer3 K).2.2, h6, Module.finrank_matrix, Fintype.card_fin,
    CommSemiring.finrank_self]
/-- Right Lie commutator map $\mathrm{ad}_{N_{\mathrm{St}}}(X) = X N_{\mathrm{St}} -
N_{\mathrm{St}} X$ on $M_3(R)$. -/
def steinbergAdjointMap3 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R →ₗ[R] Matrix (Fin 3)
    (Fin 3) R where
  toFun X := X * steinbergStdNilp3 R - steinbergStdNilp3 R * X
  map_add' _ _ := by noncomm_ring
  map_smul' _ _ := by simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
/-- Kernel of $\mathrm{ad}_{N_{\mathrm{St}}}$ equals $\mathfrak{z}_{M_3(R)}(N_{\mathrm{St}})$. -/
theorem ker_steinbergAdjointMap3 (R : Type*) [CommRing R] : LinearMap.ker (steinbergAdjointMap3 R)
    = (steinbergCentralizer3 R).toSubmodule :=
  Submodule.ext fun _ ↦ sub_eq_zero
/-- Bijective commutator isomorphism onto $\mathrm{im}(\mathrm{ad}_{N_{\mathrm{St}}})$. -/
noncomputable def steinbergCommutatorRangeEquiv3 (R : Type*) [CommRing R] : (Matrix (Fin 3) (Fin 3)
    R ⧸ (steinbergCentralizer3 R).toSubmodule) ≃ₗ[R] LinearMap.range (steinbergAdjointMap3 R) :=
  (Submodule.quotEquivOfEq _ _ (ker_steinbergAdjointMap3 R).symm).trans
    (steinbergAdjointMap3 R).quotKerEquivRange
/-- Over any field $K$, $\mathrm{im}(\mathrm{ad}_{N_{\mathrm{St}}})$ has dimension $6$. -/
theorem finrank_range_steinbergAdjointMap3 (K : Type*) [Field K] : Function.Bijective
    (steinbergCommutatorRangeEquiv3 K) ∧ FiniteDimensional K (LinearMap.range (steinbergAdjointMap3
    K)) ∧ Module.finrank K (LinearMap.range (steinbergAdjointMap3 K)) = 6 := by
  refine ⟨(steinbergCommutatorRangeEquiv3 K).bijective, inferInstance, ?_⟩
  rw [← (steinbergCommutatorRangeEquiv3 K).finrank_eq, (finrank_steinbergOrbitQuot3 K).2.2.1]
/-- Predicate for strictly lower-triangular matrices $L \in \mathfrak{n}_3^-(R)$. -/
def IsSteinbergStrictLower3 {R : Type*} [Zero R] (L : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ i j : Fin 3, i ≤ j → L i j = 0
/-- Predicate for upper-triangular matrices $M \in \mathfrak{b}_3(R)$. -/
def IsSteinbergUpperTri3 {R : Type*} [Zero R] (M : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ i j : Fin 3, j < i → M i j = 0
/-- The principal nilpotent $N_{\mathrm{St}}$ lies in $\mathfrak{b}_3(R)$. -/
theorem isSteinbergUpperTri3_steinbergStdNilp3 (R : Type*) [Semiring R] : IsSteinbergUpperTri3
    (steinbergStdNilp3 R) := by
  rintro ⟨_ | _ | _ | i, hi⟩ ⟨_ | _ | _ | j, hj⟩ hij
  all_goals try rfl
  all_goals simp only [Fin.lt_def] at hij
  all_goals omega
/-- Strict lower-triangular constructor in $\mathfrak{n}_3^-(R)$ from $(x, y, z) \in R^3$. -/
def steinbergStrictLowerFromCoords3 {R : Type*} [Zero R] (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 0, 0], ![x, 0, 0], ![z, y, 0]]
/-- Every `steinbergStrictLowerFromCoords3 x y z` satisfies `IsSteinbergStrictLower3`. -/
theorem isSteinbergStrictLower3_fromCoords {R : Type*} [Zero R] (x y z : R) :
    IsSteinbergStrictLower3 (steinbergStrictLowerFromCoords3 x y z) := by
  rintro ⟨_ | _ | _ | i, hi⟩ ⟨_ | _ | _ | j, hj⟩ hij
  all_goals try rfl
  all_goals simp only [Fin.le_def] at hij
  all_goals omega
private theorem slg_strictLower_eq_coords {R : Type*} [Zero R] {L : Matrix (Fin 3) (Fin 3) R} (hL :
    IsSteinbergStrictLower3 L) : L = steinbergStrictLowerFromCoords3 (L 1 0) (L 2 1) (L 2 0) :=
  slg_matrix3_ext (hL 0 0 (le_refl 0)) (hL 0 1 (Fin.le_def.mpr (by norm_num)))
    (hL 0 2 (Fin.le_def.mpr (by norm_num))) rfl (hL 1 1 (le_refl 1))
    (hL 1 2 (Fin.le_def.mpr (by norm_num))) rfl rfl (hL 2 2 (le_refl 2))
private theorem slg_strictLowerFromCoords3_sq {R : Type*} [CommRing R] (x y z : R) :
    (steinbergStrictLowerFromCoords3 x y z) ^ 2 = Matrix.of ![![0, 0, 0], ![0, 0, 0], ![y * x, 0,
    0]] := by
  rw [sq]
  refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [Matrix.mul_apply, Fin.sum_univ_three]
  all_goals dsimp [steinbergStrictLowerFromCoords3]
  all_goals ring
/-- Every $L \in \mathfrak{n}_3^-(R)$ has $L^3 = 0$, so $I_3 + L$ has inverse $I_3 - L + L^2$. -/
theorem steinbergStrictLower3_unipotent_inv {R : Type*} [CommRing R] {L : Matrix (Fin 3) (Fin 3) R}
    (hL : IsSteinbergStrictLower3 L) : L ^ 3 = 0 ∧ (1 + L) * (1 - L + L ^ 2) = 1 ∧ (1 - L + L ^ 2)
    * (1 + L) = 1 := by
  have hL3 : L ^ 3 = 0 := by
    rw [slg_strictLower_eq_coords hL, pow_succ, slg_strictLowerFromCoords3_sq]
    refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [Matrix.mul_apply, Fin.sum_univ_three]
    all_goals dsimp [steinbergStrictLowerFromCoords3]
    all_goals ring
  refine ⟨hL3, ?_, ?_⟩
  · calc (1 + L) * (1 - L + L ^ 2) = 1 + L ^ 3 := by noncomm_ring
      _ = 1 := by rw [hL3, add_zero]
  · calc (1 - L + L ^ 2) * (1 + L) = 1 + L ^ 3 := by noncomm_ring
      _ = 1 := by rw [hL3, add_zero]
/-- Unipotent lower Bruhat big-cell embedding $(x, y, z) \mapsto I_3 + L(x, y, z)$. -/
def steinbergLowerBruhatGL3 {R : Type*} [CommRing R] (x y z : R) : Matrix.GeneralLinearGroup (Fin
    3) R where
  val := 1 + steinbergStrictLowerFromCoords3 x y z
  inv := 1 - steinbergStrictLowerFromCoords3 x y z + (steinbergStrictLowerFromCoords3 x y z) ^ 2
  val_inv := (steinbergStrictLower3_unipotent_inv (isSteinbergStrictLower3_fromCoords x y z)).2.1
  inv_val := (steinbergStrictLower3_unipotent_inv (isSteinbergStrictLower3_fromCoords x y z)).2.2
/-- **Bruhat big-cell adapted flag rigidity** over any reduced commutative ring $R$. -/
theorem steinbergBruhatFlag_upperTri_iff_eq_zero {R : Type*} [CommRing R] [IsReduced R] {L : Matrix
    (Fin 3) (Fin 3) R} (hL : IsSteinbergStrictLower3 L) : IsSteinbergUpperTri3 ((1 - L + L ^ 2) *
    steinbergStdNilp3 R * (1 + L)) ↔ L = 0 := by
  constructor
  · intro hup
    set x := L 1 0
    set y := L 2 1
    set z := L 2 0
    have hcoords : L = steinbergStrictLowerFromCoords3 x y z := slg_strictLower_eq_coords hL
    have hmat : (1 - L + L ^ 2) * steinbergStdNilp3 R * (1 + L) =
        Matrix.of ![![x, 1, 0], ![z - x ^ 2, y - x, 1],
          ![(y * x - z) * x - y * z, (y * x - z) - y ^ 2, -y]] := by
      rw [hcoords, slg_strictLowerFromCoords3_sq, slg_one_entries]
      refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply]
      all_goals dsimp [steinbergStdNilp3, steinbergStrictLowerFromCoords3]
      all_goals ring
    have heq10 : z - x ^ 2 = 0 :=
      (congrFun (congrFun hmat 1) 0).symm.trans (hup 1 0 (Fin.lt_def.mpr (by norm_num)))
    have heq20 : (y * x - z) * x - y * z = 0 :=
      (congrFun (congrFun hmat 2) 0).symm.trans (hup 2 0 (Fin.lt_def.mpr (by norm_num)))
    have heq21 : (y * x - z) - y ^ 2 = 0 :=
      (congrFun (congrFun hmat 2) 1).symm.trans (hup 2 1 (Fin.lt_def.mpr (by norm_num)))
    have hx0 : x = 0 := IsNilpotent.eq_zero ⟨3, by linear_combination -(x + y) * heq10 - heq20⟩
    have hz0 : z = 0 := by linear_combination heq10 + x * hx0
    have hy0 : y = 0 := IsNilpotent.eq_zero ⟨2, by linear_combination -heq21 + y * hx0 - hz0⟩
    rw [hcoords, hx0, hy0, hz0]
    exact slg_matrix3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rintro rfl
    simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Matrix.one_mul, Matrix.mul_one]
    exact isSteinbergUpperTri3_steinbergStdNilp3 R
/-! ### 3. Tame Weil–Deligne Monodromy and Closed-Subscheme Representability -/
/-- Submodule of adapted Frobenius matrices $\{\Phi \in M_3(R) \mid \Phi N_{\mathrm{St}} = q
N_{\mathrm{St}} \Phi\}$. -/
def steinbergMonodromyFrobSubmodule3 {R : Type*} [CommRing R] (q : R) : Submodule R (Matrix (Fin 3)
    (Fin 3) R) where
  carrier := {Φ | Φ * steinbergStdNilp3 R = q • (steinbergStdNilp3 R * Φ)}
  add_mem' {Φ Ψ} hΦ hΨ := show (Φ + Ψ) * _ = q • (_ * (Φ + Ψ)) by
    rw [Matrix.add_mul, Matrix.mul_add, smul_add, hΦ, hΨ]
  zero_mem' := (Matrix.zero_mul _).trans
    ((congrArg (q • ·) (Matrix.mul_zero _)).trans
      (smul_zero (A := Matrix (Fin 3) (Fin 3) R) q)).symm
  smul_mem' r {Φ} hΦ := show (r • Φ) * _ = q • (_ * (r • Φ)) by
    rw [Matrix.smul_mul, hΦ, Matrix.mul_smul, smul_comm]
/-- Membership rule for `steinbergMonodromyFrobSubmodule3`. -/
@[scoped simp] theorem mem_steinbergMonodromyFrobSubmodule3_iff {R : Type*} [CommRing R] {q : R}
    {Φ : Matrix (Fin 3) (Fin 3) R} :
    Φ ∈ steinbergMonodromyFrobSubmodule3 q ↔
      Φ * steinbergStdNilp3 R = q • (steinbergStdNilp3 R * Φ) := Iff.rfl
/-- Upper-triangular Steinberg Frobenius matrix parameterized by $v = (\alpha, \beta, \gamma)$. -/
def steinbergFrobFromCoords3 {R : Type*} [CommRing R] (q : R) (v : Fin 3 → R) : Matrix (Fin 3) (Fin
    3) R :=
  Matrix.of ![![q ^ 2 * v 0, q * v 1, v 2], ![0, q * v 0, v 1], ![0, 0, v 0]]
/-- **Unconditional Weil–Deligne adapted Frobenius characterization**. -/
theorem steinbergMonodromyFrob_iff_eq_coords {R : Type*} [CommRing R] (q : R) (Φ : Matrix (Fin 3)
    (Fin 3) R) : Φ * steinbergStdNilp3 R = q • (steinbergStdNilp3 R * Φ) ↔ Φ =
    steinbergFrobFromCoords3 q ![Φ 2 2, Φ 1 2, Φ 0 2] := by
  rw [slg_mul_steinbergStdNilp3, slg_steinbergStdNilp3_mul]
  constructor
  · intro h
    have h20 : Φ 2 0 = 0 := (congrFun (congrFun h 2) 1).trans (mul_zero q)
    have h21 : Φ 2 1 = 0 := (congrFun (congrFun h 2) 2).trans (mul_zero q)
    have h10 : Φ 1 0 = 0 := (congrFun (congrFun h 1) 1).trans ((congrArg (q * ·) h21).trans
      (mul_zero q))
    have h11 : Φ 1 1 = q * Φ 2 2 := congrFun (congrFun h 1) 2
    have h01 : Φ 0 0 = q * Φ 1 1 := congrFun (congrFun h 0) 1
    have h00 : Φ 0 0 = q ^ 2 * Φ 2 2 := by linear_combination h01 + q * h11
    exact slg_matrix3_ext h00 (congrFun (congrFun h 0) 2) rfl h10 h11 rfl h20 h21 rfl
  · intro h
    let v : Fin 3 → R := ![Φ 2 2, Φ 1 2, Φ 0 2]
    change Φ = steinbergFrobFromCoords3 q v at h
    refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [h]
    all_goals simp only [Matrix.smul_apply, smul_eq_mul]
    all_goals dsimp [steinbergFrobFromCoords3]
    all_goals ring
/-- Upper-triangularity and diagonal ratios of $\Phi N_{\mathrm{St}} = q N_{\mathrm{St}} \Phi$. -/
theorem steinbergMonodromyFrob_upperTri_and_diag {R : Type*} [CommRing R] {q : R} {Φ : Matrix (Fin
    3) (Fin 3) R} (hΦ : Φ * steinbergStdNilp3 R = q • (steinbergStdNilp3 R * Φ)) :
    IsSteinbergUpperTri3 Φ ∧ Φ 0 0 = q ^ 2 * Φ 2 2 ∧ Φ 1 1 = q * Φ 2 2 ∧ Φ 0 1 = q * Φ 1 2 := by
  have heq := (steinbergMonodromyFrob_iff_eq_coords q Φ).mp hΦ
  refine ⟨?_, congrFun (congrFun heq 0) 0, congrFun (congrFun heq 1) 1,
    congrFun (congrFun heq 0) 1⟩
  rw [heq]
  rintro ⟨_ | _ | _ | i, hi⟩ ⟨_ | _ | _ | j, hj⟩ hij
  all_goals try rfl
  all_goals simp only [Fin.lt_def] at hij
  all_goals omega
/-- Explicit $R$-linear isomorphism $R^3 \xrightarrow{\sim} \mathcal{F}_q(R)$. -/
def steinbergMonodromyFrobEquiv3 {R : Type*} [CommRing R] (q : R) : (Fin 3 → R) ≃ₗ[R]
    steinbergMonodromyFrobSubmodule3 q where
  toFun v := ⟨steinbergFrobFromCoords3 q v, by
    rw [mem_steinbergMonodromyFrobSubmodule3_iff, steinbergMonodromyFrob_iff_eq_coords]
    ext ⟨_ | _ | _ | i, hi⟩ ⟨_ | _ | _ | j, hj⟩
    all_goals rfl⟩
  map_add' u v := Subtype.ext <| Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
    rcases i with _ | _ | _ | i
    all_goals rcases j with _ | _ | _ | j
    all_goals try omega
    all_goals dsimp [steinbergFrobFromCoords3]
    all_goals ring
  map_smul' r v := Subtype.ext <| Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
    rcases i with _ | _ | _ | i
    all_goals rcases j with _ | _ | _ | j
    all_goals try omega
    all_goals change steinbergFrobFromCoords3 q (r • v) _ _ = r * steinbergFrobFromCoords3 q v _ _
    all_goals dsimp [steinbergFrobFromCoords3]
    all_goals ring
  invFun Φ := ![Φ.1 2 2, Φ.1 1 2, Φ.1 0 2]
  left_inv v := funext fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl | ⟨_ + 3, h⟩ => absurd h (by omega)
  right_inv Φ := Subtype.ext ((steinbergMonodromyFrob_iff_eq_coords q Φ.1).mp Φ.2).symm
/-- Over any field $K$, $\mathcal{F}_q(K)$ has dimension $3$, and $6 + 3 = 9$. -/
theorem finrank_steinbergMonodromyFrob3 (K : Type*) [Field K] (q : K) : Function.Bijective
    (steinbergMonodromyFrobEquiv3 q) ∧ FiniteDimensional K (steinbergMonodromyFrobSubmodule3 q) ∧
    Module.finrank K (steinbergMonodromyFrobSubmodule3 q) = 3 ∧ Module.finrank K (Matrix (Fin 3)
    (Fin 3) K ⧸ (steinbergCentralizer3 K).toSubmodule) + Module.finrank K
    (steinbergMonodromyFrobSubmodule3 q) = 9 := by
  have h3 : Module.finrank K (steinbergMonodromyFrobSubmodule3 q) = 3 := by
    rw [← (steinbergMonodromyFrobEquiv3 q).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  refine ⟨(steinbergMonodromyFrobEquiv3 q).bijective,
    Module.Finite.equiv (steinbergMonodromyFrobEquiv3 q), h3, ?_⟩
  rw [(finrank_steinbergOrbitQuot3 K).2.2.1, h3]
/-- Determinant formula $\det(\Phi) = q^3 \alpha^3$ and non-banal eigenvalue separation. -/
theorem steinbergFrob_det_and_nonbanal_sep {R : Type*} [CommRing R] (q : Rˣ) (α : Rˣ) (β γ : R)
    (hnb : IsUnit ((q : R) - 1)) : (steinbergFrobFromCoords3 (q : R) ![(α : R), β, γ]).det = (q :
    R) ^ 3 * (α : R) ^ 3 ∧ IsUnit ((steinbergFrobFromCoords3 (q : R) ![(α : R), β, γ]).det) ∧
    IsUnit (steinbergFrobFromCoords3 (q : R) ![(α : R), β, γ] 0 0 - steinbergFrobFromCoords3 (q :
    R) ![(α : R), β, γ] 1 1) ∧ IsUnit (steinbergFrobFromCoords3 (q : R) ![(α : R), β, γ] 1 1 -
    steinbergFrobFromCoords3 (q : R) ![(α : R), β, γ] 2 2) := by
  have hdet : (steinbergFrobFromCoords3 (q : R) ![(α : R), β, γ]).det =
      (q : R) ^ 3 * (α : R) ^ 3 := by
    rw [Matrix.det_fin_three]
    dsimp [steinbergFrobFromCoords3]
    ring
  refine ⟨hdet, hdet ▸ (q.isUnit.pow 3).mul (α.isUnit.pow 3), ?_, ?_⟩
  · dsimp [steinbergFrobFromCoords3]
    rw [show (q : R) ^ 2 * (α : R) - (q : R) * (α : R) =
      (q : R) * ((q : R) - 1) * (α : R) by ring]
    exact (q.isUnit.mul hnb).mul α.isUnit
  · dsimp [steinbergFrobFromCoords3]
    rw [show (q : R) * (α : R) - (α : R) = ((q : R) - 1) * (α : R) by ring]
    exact hnb.mul α.isUnit
/-- Row-major coordinate index $(i, j) \mapsto 3 i + j$ into nine variables. -/
def steinbergEntryIdx3 (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by omega⟩
/-- Generic $3 \times 3$ matrix of polynomial indeterminates $X_{3i+j}$. -/
noncomputable def steinbergGenMatrix3 (A : Type*) [CommRing A] : Matrix (Fin 3) (Fin 3)
    (MvPolynomial (Fin 9) A) :=
  Matrix.of fun i j ↦ MvPolynomial.X (steinbergEntryIdx3 i j)
/-- Bijectivity of `steinbergEntryIdx3` and entry evaluation of `steinbergGenMatrix3`. -/
theorem steinbergGenMatrix3_inj_and_apply (A : Type*) [CommRing A] (i j : Fin 3) :
    Function.Bijective (Function.uncurry steinbergEntryIdx3) ∧ steinbergGenMatrix3 A i j =
    MvPolynomial.X (steinbergEntryIdx3 i j) := by
  refine ⟨⟨?_, fun k ↦ ⟨(⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩),
    Fin.ext (show 3 * (k.val / 3) + k.val % 3 = k.val by omega)⟩⟩, rfl⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hv : 3 * i₁.val + j₁.val = 3 * i₂.val + j₂.val := congrArg Fin.val h
  rw [show i₁ = i₂ from Fin.ext (by omega), show j₁ = j₂ from Fin.ext (by omega)]
/-- Ideal in `MvPolynomial (Fin 9) A` cut out by $\Phi N_{\mathrm{St}} - q N_{\mathrm{St}} \Phi$. -/
noncomputable def steinbergFrobFiberIdeal3 {A : Type*} [CommRing A] (q : A) : Ideal (MvPolynomial
    (Fin 9) A) :=
  Ideal.span (Set.range fun p : Fin 3 × Fin 3 ↦
    (steinbergGenMatrix3 A * steinbergStdNilp3 (MvPolynomial (Fin 9) A) -
      (MvPolynomial.C q : MvPolynomial (Fin 9) A) •
        (steinbergStdNilp3 (MvPolynomial (Fin 9) A) * steinbergGenMatrix3 A)) p.1 p.2)
/-- Closed-subscheme coordinate algebra representing the adapted Steinberg Frobenius fiber. -/
def SteinbergFrobFiberRing3 {A : Type*} [CommRing A] (q : A) : Type _ :=
  MvPolynomial (Fin 9) A ⧸ steinbergFrobFiberIdeal3 q
/-- Scoped `CommRing` structure on `SteinbergFrobFiberRing3 q`. -/
noncomputable scoped instance instCommRingSteinbergFrobFiberRing3 {A : Type*} [CommRing A] (q : A)
    : CommRing (SteinbergFrobFiberRing3 q) := Ideal.Quotient.commRing (steinbergFrobFiberIdeal3 q)
/-- Scoped `Algebra A` structure on `SteinbergFrobFiberRing3 q`. -/
noncomputable scoped instance instAlgebraSteinbergFrobFiberRing3 {A : Type*} [CommRing A] (q : A) :
    Algebra A (SteinbergFrobFiberRing3 q) := Ideal.Quotient.algebra A
/-- Universal adapted Frobenius matrix over `SteinbergFrobFiberRing3 q`. -/
noncomputable def steinbergUnivFrobMatrix3 {A : Type*} [CommRing A] (q : A) : Matrix (Fin 3) (Fin
    3) (SteinbergFrobFiberRing3 q) :=
  (steinbergGenMatrix3 A).map (Ideal.Quotient.mk (steinbergFrobFiberIdeal3 q))
private theorem slg_map_steinbergStdNilp3 {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    (steinbergStdNilp3 R).map f = steinbergStdNilp3 S :=
  slg_matrix3_ext (map_zero f) (map_one f) (map_zero f) (map_zero f) (map_zero f) (map_one f)
    (map_zero f) (map_zero f) (map_zero f)
private theorem slg_matrix_map_mul {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (M N :
    Matrix (Fin 3) (Fin 3) R) : (M * N).map f = M.map f * N.map f :=
  Matrix.ext fun _ _ ↦ by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
/-- Generator membership in `steinbergFrobFiberIdeal3 q` and the universal monodromy identity. -/
theorem steinbergUnivFrobMatrix3_monodromy {A : Type*} [CommRing A] (q : A) : (∀ i j : Fin 3,
    (steinbergGenMatrix3 A * steinbergStdNilp3 (MvPolynomial (Fin 9) A) - (MvPolynomial.C q :
    MvPolynomial (Fin 9) A) • (steinbergStdNilp3 (MvPolynomial (Fin 9) A) * steinbergGenMatrix3 A))
    i j ∈ steinbergFrobFiberIdeal3 q) ∧ steinbergUnivFrobMatrix3 q * steinbergStdNilp3
    (SteinbergFrobFiberRing3 q) = algebraMap A (SteinbergFrobFiberRing3 q) q • (steinbergStdNilp3
    (SteinbergFrobFiberRing3 q) * steinbergUnivFrobMatrix3 q) := by
  have hmem : ∀ i j : Fin 3, _ ∈ steinbergFrobFiberIdeal3 q :=
    fun i j ↦ Ideal.subset_span (Set.mem_range.mpr ⟨(i, j), rfl⟩)
  refine ⟨hmem, sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)⟩
  let mkQ : MvPolynomial (Fin 9) A →+* SteinbergFrobFiberRing3 q := Ideal.Quotient.mk
    (steinbergFrobFiberIdeal3 q)
  have hLHS : steinbergUnivFrobMatrix3 q * steinbergStdNilp3 (SteinbergFrobFiberRing3 q) =
      (steinbergGenMatrix3 A * steinbergStdNilp3 (MvPolynomial (Fin 9) A)).map mkQ := by
    rw [slg_matrix_map_mul, slg_map_steinbergStdNilp3]
    rfl
  have hRHS : steinbergStdNilp3 (SteinbergFrobFiberRing3 q) * steinbergUnivFrobMatrix3 q =
      (steinbergStdNilp3 (MvPolynomial (Fin 9) A) * steinbergGenMatrix3 A).map mkQ := by
    rw [slg_matrix_map_mul, slg_map_steinbergStdNilp3]
    rfl
  rw [hLHS, hRHS, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
    smul_eq_mul]
  change mkQ _ - mkQ (MvPolynomial.C q) * mkQ _ = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i j)
/-- Universal $A$-algebra representability bijection for `SteinbergFrobFiberRing3 q`. -/
noncomputable def steinbergFrobFiberHomEquiv3 {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (q : A) : (SteinbergFrobFiberRing3 q →ₐ[A] B) ≃ {Φ : Matrix (Fin 3) (Fin 3) B // Φ *
    steinbergStdNilp3 B = algebraMap A B q • (steinbergStdNilp3 B * Φ)} where
  toFun φ := ⟨(steinbergUnivFrobMatrix3 q).map φ.toRingHom, Matrix.ext fun i j ↦ by
    have hij := congrArg φ (congrFun (congrFun (steinbergUnivFrobMatrix3_monodromy q).2 i) j)
    have hN : ∀ r s : Fin 3, φ (steinbergStdNilp3 (SteinbergFrobFiberRing3 q) r s) =
      steinbergStdNilp3 B r s
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩
      | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => map_zero φ
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ => map_one φ
      | ⟨_ + 3, hr⟩, _ | _, ⟨_ + 3, hr⟩ => absurd hr (by omega)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum,
      map_mul, AlgHom.commutes, hN] at hij ⊢
    exact hij⟩
  invFun Φ := Ideal.Quotient.liftₐ (steinbergFrobFiberIdeal3 q)
    (MvPolynomial.aeval (R := A)
      fun k : Fin 9 ↦ Φ.1 ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩)
    (fun f hf ↦ show f ∈ RingHom.ker (MvPolynomial.aeval (R := A)
        fun k : Fin 9 ↦ Φ.1 ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩).toRingHom from
      Ideal.span_le.mpr (by
      rintro g ⟨⟨i, j⟩, rfl⟩
      let ev : MvPolynomial (Fin 9) A →ₐ[A] B :=
        MvPolynomial.aeval fun k : Fin 9 ↦ Φ.1 ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩
      have htup : ∀ r s : Fin 3, ev (steinbergGenMatrix3 A r s) = Φ.1 r s := fun r s ↦ by
        change ev (MvPolynomial.X (steinbergEntryIdx3 r s)) = Φ.1 r s
        have hr : (⟨(steinbergEntryIdx3 r s).val / 3, by omega⟩ : Fin 3) = r :=
          Fin.ext (show (3 * r.val + s.val) / 3 = r.val by omega)
        have hs : (⟨(steinbergEntryIdx3 r s).val % 3, by omega⟩ : Fin 3) = s :=
          Fin.ext (show (3 * r.val + s.val) % 3 = s.val by omega)
        rw [MvPolynomial.aeval_X, hr, hs]
      have hN : ∀ r s : Fin 3, ev (steinbergStdNilp3 (MvPolynomial (Fin 9) A) r s) =
        steinbergStdNilp3 B r s
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩
        | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => map_zero ev
        | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ => map_one ev
        | ⟨_ + 3, hr⟩, _ | _, ⟨_ + 3, hr⟩ => absurd hr (by omega)
      change ev ((steinbergGenMatrix3 A * steinbergStdNilp3 (MvPolynomial (Fin 9) A) -
        (MvPolynomial.C q : MvPolynomial (Fin 9) A) •
          (steinbergStdNilp3 (MvPolynomial (Fin 9) A) * steinbergGenMatrix3 A)) i j) = 0
      have hC : ev (MvPolynomial.C q) = algebraMap A B q := MvPolynomial.aeval_C _ q
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, map_sub,
        map_mul, map_sum, hC, htup, hN]
      exact sub_eq_zero.mpr (congrFun (congrFun Φ.2 i) j)) hf)
  left_inv φ := Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun k ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := (steinbergGenMatrix3_inj_and_apply A 0 0).1.2 k
    have hi : (⟨(steinbergEntryIdx3 i j).val / 3, by omega⟩ : Fin 3) = i :=
      Fin.ext (show (3 * i.val + j.val) / 3 = i.val by omega)
    have hj : (⟨(steinbergEntryIdx3 i j).val % 3, by omega⟩ : Fin 3) = j :=
      Fin.ext (show (3 * i.val + j.val) % 3 = j.val by omega)
    change MvPolynomial.aeval _ (MvPolynomial.X (steinbergEntryIdx3 i j)) = φ (Ideal.Quotient.mk _
      (MvPolynomial.X (steinbergEntryIdx3 i j)))
    rw [MvPolynomial.aeval_X, hi, hj]
    rfl)
  right_inv Φ := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    have hi : (⟨(steinbergEntryIdx3 i j).val / 3, by omega⟩ : Fin 3) = i :=
      Fin.ext (show (3 * i.val + j.val) / 3 = i.val by omega)
    have hj : (⟨(steinbergEntryIdx3 i j).val % 3, by omega⟩ : Fin 3) = j :=
      Fin.ext (show (3 * i.val + j.val) % 3 = j.val by omega)
    exact (MvPolynomial.aeval_X (R := A)
      (fun k : Fin 9 ↦ Φ.1 ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩)
      (steinbergEntryIdx3 i j)).trans (congrArg₂ Φ.1 hi hj)
/-- Explicit $A$-algebra isomorphism between `SteinbergFrobFiberRing3 q` and `MvPolynomial (Fin 3)
A`. -/
noncomputable def steinbergFrobFiberPolyEquiv3 {A : Type*} [CommRing A] (q : A) :
    SteinbergFrobFiberRing3 q ≃ₐ[A] MvPolynomial (Fin 3) A := by
  let polyMat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) A) := steinbergFrobFromCoords3
    (algebraMap A (MvPolynomial (Fin 3) A) q) MvPolynomial.X
  have hpolyMat := mem_steinbergMonodromyFrobSubmodule3_iff.mp (steinbergMonodromyFrobEquiv3
    (algebraMap A (MvPolynomial (Fin 3) A) q) MvPolynomial.X).2
  let toPoly := (steinbergFrobFiberHomEquiv3 q).symm ⟨polyMat, hpolyMat⟩
  let U := steinbergUnivFrobMatrix3 q
  let fromPoly : MvPolynomial (Fin 3) A →ₐ[A] SteinbergFrobFiberRing3 q := MvPolynomial.aeval ![U 2
    2, U 1 2, U 0 2]
  have htoPoly_U : U.map toPoly.toRingHom = polyMat :=
    congrArg Subtype.val ((steinbergFrobFiberHomEquiv3 q).apply_symm_apply ⟨polyMat, hpolyMat⟩)
  refine AlgEquiv.ofAlgHom toPoly fromPoly (MvPolynomial.algHom_ext fun
    | ⟨0, _⟩ => (congrArg toPoly (MvPolynomial.aeval_X ![U 2 2, U 1 2, U 0 2] 0)).trans
        (congrFun (congrFun htoPoly_U 2) 2)
    | ⟨1, _⟩ => (congrArg toPoly (MvPolynomial.aeval_X ![U 2 2, U 1 2, U 0 2] 1)).trans
        (congrFun (congrFun htoPoly_U 1) 2)
    | ⟨2, _⟩ => (congrArg toPoly (MvPolynomial.aeval_X ![U 2 2, U 1 2, U 0 2] 2)).trans
        (congrFun (congrFun htoPoly_U 0) 2)
    | ⟨_ + 3, hk⟩ => absurd hk (by omega)) ?_
  apply (steinbergFrobFiberHomEquiv3 q).injective
  apply Subtype.ext
  change U.map (fromPoly.comp toPoly).toRingHom =
    U.map (AlgHom.id A (SteinbergFrobFiberRing3 q)).toRingHom
  have hcomp : U.map (fromPoly.comp toPoly).toRingHom =
      (U.map toPoly.toRingHom).map fromPoly.toRingHom := Matrix.ext fun _ _ ↦ rfl
  have hid : U.map (AlgHom.id A (SteinbergFrobFiberRing3 q)).toRingHom = U :=
    Matrix.ext fun _ _ ↦ rfl
  rw [hcomp, htoPoly_U, hid]
  have hU_coords := (steinbergMonodromyFrob_iff_eq_coords (algebraMap A (SteinbergFrobFiberRing3
    q) q) U).mp (steinbergUnivFrobMatrix3_monodromy q).2
  let qP : MvPolynomial (Fin 3) A := algebraMap A (MvPolynomial (Fin 3) A) q
  refine (Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => (map_mul fromPoly (qP ^ 2) (MvPolynomial.X 0)).trans (congrArg₂ (· * ·)
        ((map_pow fromPoly qP 2).trans (congrArg (· ^ 2) (fromPoly.commutes q)))
        (MvPolynomial.aeval_X ![U 2 2, U 1 2, U 0 2] 0))
    | ⟨0, _⟩, ⟨1, _⟩ => (map_mul fromPoly qP (MvPolynomial.X 1)).trans
        (congrArg₂ (· * ·) (fromPoly.commutes q) (MvPolynomial.aeval_X ![U 2 2, U 1 2, U 0 2] 1))
    | ⟨0, _⟩, ⟨2, _⟩ => MvPolynomial.aeval_X ![U 2 2, U 1 2, U 0 2] 2
    | ⟨1, _⟩, ⟨1, _⟩ => (map_mul fromPoly qP (MvPolynomial.X 0)).trans
        (congrArg₂ (· * ·) (fromPoly.commutes q) (MvPolynomial.aeval_X ![U 2 2, U 1 2, U 0 2] 0))
    | ⟨1, _⟩, ⟨2, _⟩ => MvPolynomial.aeval_X ![U 2 2, U 1 2, U 0 2] 1
    | ⟨2, _⟩, ⟨2, _⟩ => MvPolynomial.aeval_X ![U 2 2, U 1 2, U 0 2] 0
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => map_zero fromPoly
    | ⟨_ + 3, h⟩, _ | _, ⟨_ + 3, h⟩ => absurd h (by omega)).trans hU_coords.symm
/-- Representability bijectivity, $A$-flatness, and universal domain integrality of
`SteinbergFrobFiberRing3 q`. -/
theorem steinbergFrobFiberRing3_flat_reduced_domain {A : Type*} [CommRing A] (q : A) :
    Function.Bijective (steinbergFrobFiberHomEquiv3 (B := A) q) ∧ Function.Bijective
    (steinbergFrobFiberPolyEquiv3 q) ∧ Module.Flat A (SteinbergFrobFiberRing3 q) ∧ (∀ (B : Type*)
    [CommRing B] [IsDomain B] [Algebra A B], IsDomain (SteinbergFrobFiberRing3 (algebraMap A B q)))
    :=
  ⟨(steinbergFrobFiberHomEquiv3 (B := A) q).bijective, (steinbergFrobFiberPolyEquiv3 q).bijective,
    Module.Flat.of_linearEquiv (steinbergFrobFiberPolyEquiv3 q).toLinearEquiv,
    fun B _ _ _ ↦ (steinbergFrobFiberPolyEquiv3 (algebraMap A B q)).toMulEquiv.isDomain_iff.mpr
      inferInstance⟩
/-- Over any reduced commutative ring $A$, `SteinbergFrobFiberRing3 q` is reduced. -/
theorem steinbergFrobFiberRing3_isReduced {A : Type*} [CommRing A] [IsReduced A] (q : A) :
    IsReduced (SteinbergFrobFiberRing3 q) :=
  isReduced_of_injective (steinbergFrobFiberPolyEquiv3 q).toRingHom
    (steinbergFrobFiberPolyEquiv3 q).injective
/-! ### 4. CHT Proposition 2.4.12 Square-Zero Lifting and `MvPowerSeries (Fin 9)` Smoothness -/
/-- Pure-data framed rank-three Steinberg local lifting datum $(q_v, g, \Phi)$. -/
structure SteinbergFramedLift3 (R : Type*) [CommRing R] where
  /-- Tame local residue cardinality unit $q_v \in R^\times$. -/
  qUnit : Rˣ
  /-- Basis-change frame $g \in \mathrm{GL}_3(R)$ conjugating $N_{\mathrm{St}}$. -/
  frameGL : Matrix.GeneralLinearGroup (Fin 3) R
  /-- Framed geometric Frobenius lift $\Phi \in \mathrm{GL}_3(R)$. -/
  frobGL : Matrix.GeneralLinearGroup (Fin 3) R
/-- Conjugated rank-three Steinberg monodromy matrix $N = g N_{\mathrm{St}} g^{-1} \in M_3(R)$. -/
def steinbergConjMonodromy3 {R : Type*} [CommRing R] (L : SteinbergFramedLift3 R) :
    Matrix (Fin 3) (Fin 3) R := L.frameGL.val * steinbergStdNilp3 R * L.frameGL.inv
/-- Conjugated Steinberg monodromy satisfies $N^3 = 0$, $\mathrm{tr}(N) = 0$, and $N^2 \neq 0$. -/
theorem steinbergConjMonodromy3_cube_and_trace {R : Type*} [CommRing R] (L : SteinbergFramedLift3
    R) : (steinbergConjMonodromy3 L) ^ 3 = 0 ∧ Matrix.trace (steinbergConjMonodromy3 L) = 0 ∧
    (Nontrivial R → (steinbergConjMonodromy3 L) ^ 2 ≠ 0) := by
  set g : Matrix (Fin 3) (Fin 3) R := L.frameGL.val
  set gi : Matrix (Fin 3) (Fin 3) R := L.frameGL.inv
  have hgig : gi * g = 1 := L.frameGL.inv_val
  have hsq : (steinbergConjMonodromy3 L) ^ 2 = g * (steinbergStdNilp3 R) ^ 2 * gi := by
    calc (g * steinbergStdNilp3 R * gi) ^ 2
        = g * steinbergStdNilp3 R * (gi * g) * steinbergStdNilp3 R * gi := by rw [sq]
                                                                              noncomm_ring
      _ = g * (steinbergStdNilp3 R) ^ 2 * gi := by rw [hgig, Matrix.mul_one, sq]
                                                   noncomm_ring
  refine ⟨?_, ?_, fun _ h0 ↦ (steinbergStdNilp3_index_three R).2.1 ?_⟩
  · calc (steinbergConjMonodromy3 L) ^ 3
        = g * (steinbergStdNilp3 R) ^ 2 * (gi * g) * steinbergStdNilp3 R * gi := by
          rw [pow_succ, hsq, steinbergConjMonodromy3]
          noncomm_ring
      _ = g * (steinbergStdNilp3 R) ^ 3 * gi := by rw [hgig, Matrix.mul_one, pow_succ]
                                                   noncomm_ring
      _ = 0 := by rw [(steinbergStdNilp3_cube_and_trace R).1, Matrix.mul_zero, Matrix.zero_mul]
  · rw [steinbergConjMonodromy3, Matrix.trace_mul_comm (g * steinbergStdNilp3 R) gi,
      ← Matrix.mul_assoc, hgig, Matrix.one_mul, (steinbergStdNilp3_cube_and_trace R).2.1]
  · calc (steinbergStdNilp3 R) ^ 2
        = (gi * g) * (steinbergStdNilp3 R) ^ 2 * (gi * g) := by rw [hgig, Matrix.one_mul,
                                                                  Matrix.mul_one]
      _ = gi * (g * (steinbergStdNilp3 R) ^ 2 * gi) * g := by noncomm_ring
      _ = 0 := by rw [← hsq, h0, Matrix.mul_zero, Matrix.zero_mul]
/-- Tame Weil–Deligne Steinberg monodromy predicate $\Phi N = q_v N \Phi$ on `L`. -/
def IsSteinbergMonodromyLift3 {R : Type*} [CommRing R] (L : SteinbergFramedLift3 R) : Prop :=
  L.frobGL.val * steinbergConjMonodromy3 L =
    (L.qUnit : R) • (steinbergConjMonodromy3 L * L.frobGL.val)
/-- Base-change of `SteinbergFramedLift3 A` along a ring homomorphism $\pi : A \to+* B$. -/
def mapSteinbergFramedLift3 {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) (L :
    SteinbergFramedLift3 A) : SteinbergFramedLift3 B where
  qUnit := Units.map π.toMonoidHom L.qUnit
  frameGL := Matrix.GeneralLinearGroup.map π L.frameGL
  frobGL := Matrix.GeneralLinearGroup.map π L.frobGL
/-- Base-change along any ring homomorphism preserves `IsSteinbergMonodromyLift3`. -/
theorem isSteinbergMonodromyLift3_map {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) {L :
    SteinbergFramedLift3 A} (hL : IsSteinbergMonodromyLift3 L) : IsSteinbergMonodromyLift3
    (mapSteinbergFramedLift3 π L) := by
  unfold IsSteinbergMonodromyLift3 steinbergConjMonodromy3 at hL ⊢
  unfold mapSteinbergFramedLift3
  have hN : ∀ r s : Fin 3, π (steinbergStdNilp3 A r s) = steinbergStdNilp3 B r s :=
    fun r s ↦ congrFun (congrFun (slg_map_steinbergStdNilp3 π) r) s
  ext i j
  have hij := congrArg π (congrFun (congrFun hL i) j)
  change (L.frobGL.val.map π * (L.frameGL.val.map π * steinbergStdNilp3 B * L.frameGL.inv.map π)) i
    j = (π (L.qUnit : A) • ((L.frameGL.val.map π * steinbergStdNilp3 B * L.frameGL.inv.map π) *
    L.frobGL.val.map π)) i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum, map_mul,
    hN] at hij ⊢
  exact hij
/-- Explicit upper-triangular inverse matrix of `steinbergFrobFromCoords3 (q : R) ![α, β, γ]`. -/
def steinbergUpperFrobInvMatrix3 {R : Type*} [CommRing R] (q α : Rˣ) (β γ : R) : Matrix (Fin 3)
    (Fin 3) R :=
  Matrix.of
    ![![(q.inv ^ 2) * α.inv, -(q.inv ^ 2 * α.inv * β * α.inv),
        q.inv ^ 2 * α.inv * (q.val * β * (q.inv * α.inv) * β - γ) * α.inv],
      ![0, q.inv * α.inv, -(q.inv * α.inv * β * α.inv)], ![0, 0, α.inv]]
/-- Two-sided inverse identities between `steinbergFrobFromCoords3` and
`steinbergUpperFrobInvMatrix3`. -/
theorem steinbergFrobFromCoords3_mul_inv {R : Type*} [CommRing R] (q α : Rˣ) (β γ : R) :
    steinbergFrobFromCoords3 (q : R) ![(α : R), β, γ] * steinbergUpperFrobInvMatrix3 q α β γ = 1 ∧
    steinbergUpperFrobInvMatrix3 q α β γ * steinbergFrobFromCoords3 (q : R) ![(α : R), β, γ] = 1 :=
    by
  let qi : R := ↑q⁻¹
  let αi : R := ↑α⁻¹
  have hq : (q : R) * qi = 1 := Units.mul_inv q
  have hα : (α : R) * αi = 1 := Units.mul_inv α
  rw [slg_one_entries]
  constructor
  · refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [Matrix.mul_apply, Fin.sum_univ_three]
    all_goals dsimp [steinbergFrobFromCoords3, steinbergUpperFrobInvMatrix3]
    · linear_combination ((α : R) * αi + (q : R) * qi * (α : R) * αi) * hq + hα
    · linear_combination (αi * β - (α : R) * αi ^ 2 * β - (q : R) * qi * (α : R) * αi ^ 2 * β) * hq
        - (αi * β) * hα
    · linear_combination (-(αi ^ 2 * β ^ 2) - (α : R) * αi ^ 2 * γ + (α : R) * αi ^ 3 * β ^ 2 - (q
        : R) * qi * (α : R) * αi ^ 2 * γ + (q : R) * qi * (α : R) * αi ^ 3 * β ^ 2 + (q : R) ^ 2 *
        qi ^ 2 * (α : R) * αi ^ 3 * β ^ 2) * hq + (-(αi * γ) + αi ^ 2 * β ^ 2) * hα
    · ring
    · linear_combination ((α : R) * αi) * hq + hα
    · linear_combination -((α : R) * αi ^ 2 * β) * hq - (αi * β) * hα
    · ring
    · ring
    · linear_combination hα
  · refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [Matrix.mul_apply, Fin.sum_univ_three]
    all_goals dsimp [steinbergFrobFromCoords3, steinbergUpperFrobInvMatrix3]
    · linear_combination ((α : R) * αi + (q : R) * qi * (α : R) * αi) * hq + hα
    · linear_combination (qi * αi * β - qi * (α : R) * αi ^ 2 * β) * hq - (qi * αi * β) * hα
    · linear_combination (qi ^ 2 * (α : R) * αi ^ 3 * β ^ 2) * hq + (-(qi ^ 2 * αi * γ) + qi ^ 2 *
        αi ^ 2 * β ^ 2) * hα
    · ring
    · linear_combination ((α : R) * αi) * hq + hα
    · linear_combination -(qi * αi * β) * hα
    · ring
    · ring
    · linear_combination hα
/-- Adapted Borel Frobenius unit $\Phi_q(\alpha, \beta, \gamma) \in \mathrm{GL}_3(R)$. -/
def steinbergUpperFrobGL3 {R : Type*} [CommRing R] (q α : Rˣ) (β γ : R) : Matrix.GeneralLinearGroup
    (Fin 3) R where
  val := steinbergFrobFromCoords3 (q : R) ![(α : R), β, γ]
  inv := steinbergUpperFrobInvMatrix3 q α β γ
  val_inv := (steinbergFrobFromCoords3_mul_inv q α β γ).1
  inv_val := (steinbergFrobFromCoords3_mul_inv q α β γ).2
/-- Constructor assembling $(q, g, g \Phi_q(\alpha, \beta, \gamma) g^{-1})$. -/
def steinbergBuildFramedLift3 {R : Type*} [CommRing R] (q α : Rˣ) (β γ : R) (g :
    Matrix.GeneralLinearGroup (Fin 3) R) : SteinbergFramedLift3 R where
  qUnit := q
  frameGL := g
  frobGL := g * steinbergUpperFrobGL3 q α β γ * ⟨g.inv, g.val, g.inv_val, g.val_inv⟩
/-- Every `steinbergBuildFramedLift3` datum satisfies `IsSteinbergMonodromyLift3`. -/
theorem isSteinbergMonodromyLift3_build {R : Type*} [CommRing R] (q α : Rˣ) (β γ : R) (g :
    Matrix.GeneralLinearGroup (Fin 3) R) : IsSteinbergMonodromyLift3 (steinbergBuildFramedLift3 q α
    β γ g) ∧ (steinbergUpperFrobGL3 q α β γ).val = steinbergFrobFromCoords3 (q : R) ![(α : R), β,
    γ] := by
  refine ⟨?_, rfl⟩
  unfold IsSteinbergMonodromyLift3 steinbergBuildFramedLift3 steinbergConjMonodromy3
  let G : Matrix (Fin 3) (Fin 3) R := g.val
  let Gi : Matrix (Fin 3) (Fin 3) R := g.inv
  let Ψ : Matrix (Fin 3) (Fin 3) R := (steinbergUpperFrobGL3 q α β γ).val
  have hΨ : Ψ * steinbergStdNilp3 R = (q : R) • (steinbergStdNilp3 R * Ψ) :=
    mem_steinbergMonodromyFrobSubmodule3_iff.mp (steinbergMonodromyFrobEquiv3 (q : R) ![(α : R), β,
    γ]).2
  have hmid : ∀ X Y : Matrix (Fin 3) (Fin 3) R, (G * X * Gi) * (G * Y * Gi) = G * (X * Y) * Gi :=
    fun X Y ↦ by
      calc (G * X * Gi) * (G * Y * Gi) = G * X * (Gi * G) * Y * Gi := by noncomm_ring
        _ = G * (X * Y) * Gi := by rw [show Gi * G = 1 from g.inv_val, Matrix.mul_one]
                                   noncomm_ring
  change (G * Ψ * Gi) * (G * steinbergStdNilp3 R * Gi) = (q : R) • ((G * steinbergStdNilp3 R * Gi)
    * (G * Ψ * Gi))
  rw [hmid Ψ (steinbergStdNilp3 R), hmid (steinbergStdNilp3 R) Ψ, hΨ, Matrix.mul_smul,
    Matrix.smul_mul]
private theorem slg_sqZero_mul_eq_zero {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B} (hker
    : RingHom.ker π ^ 2 = ⊥) {x y : A} (hx : π x = 0) (hy : π y = 0) : x * y = 0 := by
  have hmem : x * y ∈ RingHom.ker π ^ 2 := sq (RingHom.ker π) ▸ Ideal.mul_mem_mul hx hy
  rw [hker, Ideal.mem_bot] at hmem
  exact hmem
private theorem slg_sqZero_lift_unit {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B} (hsurj :
    Function.Surjective π) (hker : RingHom.ker π ^ 2 = ⊥) (u : Bˣ) : ∃ uA : Aˣ, Units.map
    π.toMonoidHom uA = u := by
  obtain ⟨x, hx⟩ := hsurj u.val
  obtain ⟨y, hy⟩ := hsurj u.inv
  let e : A := x * y - 1
  have he : π e = 0 := by
    simpa only [e, map_sub, map_mul, map_one, hx, hy, u.val_inv] using sub_self (1 : B)
  have hxy : x * (y * (1 - e)) = 1 := by
    dsimp [e]
    linear_combination -(slg_sqZero_mul_eq_zero hker he he)
  exact ⟨⟨x, y * (1 - e), hxy, mul_comm x _ ▸ hxy⟩, Units.ext hx⟩
private theorem slg_sqZero_lift_gl3 {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B} (hsurj :
    Function.Surjective π) (hker : RingHom.ker π ^ 2 = ⊥) (g : Matrix.GeneralLinearGroup (Fin 3) B)
    : ∃ gA : Matrix.GeneralLinearGroup (Fin 3) A, Matrix.GeneralLinearGroup.map π gA = g := by
  let U₀ : Matrix (Fin 3) (Fin 3) A := Matrix.of fun i j ↦ Function.surjInv hsurj (g.val i j)
  let V₀ : Matrix (Fin 3) (Fin 3) A := Matrix.of fun i j ↦ Function.surjInv hsurj (g.inv i j)
  have hU₀ : U₀.map π = g.val := Matrix.ext fun i j ↦ Function.surjInv_eq hsurj (g.val i j)
  have hV₀ : V₀.map π = g.inv := Matrix.ext fun i j ↦ Function.surjInv_eq hsurj (g.inv i j)
  have h1_map : (1 : Matrix (Fin 3) (Fin 3) A).map π = 1 := by
    rw [slg_one_entries, slg_one_entries]
    exact slg_matrix3_ext (map_one π) (map_zero π) (map_zero π) (map_zero π) (map_one π) (map_zero
      π) (map_zero π) (map_zero π) (map_one π)
  have hsq0 : ∀ X Y : Matrix (Fin 3) (Fin 3) A,
      (X.map π) * (Y.map π) = 1 → (X * Y - 1) * (X * Y - 1) = 0 := fun X Y hXY ↦ by
    have hD : (X * Y - 1).map π = 0 := Matrix.ext fun r s ↦ by
      have hm := congrFun (congrFun (slg_matrix_map_mul π X Y) r) s
      have h1 := congrFun (congrFun h1_map r) s
      rw [Matrix.map_apply, Matrix.sub_apply, map_sub]
      change (X * Y).map π r s - (1 : Matrix (Fin 3) (Fin 3) A).map π r s = 0
      rw [hm, hXY, h1, sub_self]
    exact Matrix.ext fun i j ↦ by
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ slg_sqZero_mul_eq_zero hker
        (congrFun (congrFun hD i) k) (congrFun (congrFun hD k) j)
  have hEE := hsq0 U₀ V₀ (hU₀.symm ▸ hV₀.symm ▸ g.val_inv)
  have hFF := hsq0 V₀ U₀ (hV₀.symm ▸ hU₀.symm ▸ g.inv_val)
  let E := U₀ * V₀ - 1
  refine ⟨⟨U₀, V₀ * (1 - E), ?_, ?_⟩, Units.ext hU₀⟩
  · rw [show U₀ * (V₀ * (1 - E)) = 1 - (U₀ * V₀ - 1) * (U₀ * V₀ - 1) by
      dsimp [E]
      noncomm_ring, hEE, sub_zero]
  · rw [show (V₀ * (1 - E)) * U₀ = 1 - (V₀ * U₀ - 1) * (V₀ * U₀ - 1) by
      dsimp [E]
      noncomm_ring, hFF, sub_zero]
/-- **Clozel–Harris–Taylor Proposition 2.4.12 (square-zero formal smoothness with prescribed $q_v$
lift)**. -/
theorem sqZero_lift_steinbergFramedLift3_of_qUnit {A B : Type*} [CommRing A] [CommRing B] {π : A
    →+* B} (hsurj : Function.Surjective π) (hker : RingHom.ker π ^ 2 = ⊥) (L : SteinbergFramedLift3
    B) (hL : IsSteinbergMonodromyLift3 L) (qA : Aˣ) (hqA : Units.map π.toMonoidHom qA = L.qUnit) :
    ∃ LA : SteinbergFramedLift3 A, LA.qUnit = qA ∧ IsSteinbergMonodromyLift3 LA ∧
    mapSteinbergFramedLift3 π LA = L := by
  let gB : Matrix (Fin 3) (Fin 3) B := L.frameGL.val
  let giB : Matrix (Fin 3) (Fin 3) B := L.frameGL.inv
  let ΨB_gl : Matrix.GeneralLinearGroup (Fin 3) B := ⟨L.frameGL.inv, L.frameGL.val,
    L.frameGL.inv_val, L.frameGL.val_inv⟩ * L.frobGL * L.frameGL
  let ΨB : Matrix (Fin 3) (Fin 3) B := ΨB_gl.val
  have hΨB_eq : ΨB = giB * L.frobGL.val * gB := rfl
  have hΨB_mono : ΨB * steinbergStdNilp3 B = (L.qUnit : B) • (steinbergStdNilp3 B * ΨB) := by
    have h2 : giB * gB = 1 := L.frameGL.inv_val
    have hconj : L.frobGL.val * (gB * steinbergStdNilp3 B * giB) = (L.qUnit : B) • ((gB *
      steinbergStdNilp3 B * giB) * L.frobGL.val) := hL
    calc ΨB * steinbergStdNilp3 B
        = giB * L.frobGL.val * gB * steinbergStdNilp3 B * (giB * gB) := by
          rw [hΨB_eq, h2, Matrix.mul_one]
      _ = giB * (L.frobGL.val * (gB * steinbergStdNilp3 B * giB)) * gB := by noncomm_ring
      _ = (L.qUnit : B) • (steinbergStdNilp3 B * ΨB) := by
          rw [hconj, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          calc giB * (gB * steinbergStdNilp3 B * giB * L.frobGL.val) * gB
              = (giB * gB) * steinbergStdNilp3 B * (giB * L.frobGL.val * gB) := by noncomm_ring
            _ = steinbergStdNilp3 B * ΨB := by rw [h2, Matrix.one_mul, ← hΨB_eq]
  have hΨB_coords := (steinbergMonodromyFrob_iff_eq_coords (L.qUnit : B) ΨB).mp hΨB_mono
  have hαB_unit : IsUnit (ΨB 2 2) := by
    have hinv_row : (ΨB * ΨB_gl.inv) 2 2 = 1 := ΨB_gl.val_inv ▸ Matrix.one_apply_eq 2
    have h20 : ΨB 2 0 = 0 := congrFun (congrFun hΨB_coords 2) 0
    have h21 : ΨB 2 1 = 0 := congrFun (congrFun hΨB_coords 2) 1
    rw [Matrix.mul_apply, Fin.sum_univ_three, h20, h21, zero_mul, zero_mul, zero_add,
      zero_add] at hinv_row
    exact ⟨⟨ΨB 2 2, ΨB_gl.inv 2 2, hinv_row, mul_comm (ΨB 2 2) _ ▸ hinv_row⟩, rfl⟩
  obtain ⟨αA, hαA⟩ := slg_sqZero_lift_unit hsurj hker hαB_unit.unit
  obtain ⟨βA, hβA⟩ := hsurj (ΨB 1 2)
  obtain ⟨γA, hγA⟩ := hsurj (ΨB 0 2)
  obtain ⟨gA, hgA⟩ := slg_sqZero_lift_gl3 hsurj hker L.frameGL
  let LA := steinbergBuildFramedLift3 qA αA βA γA gA
  refine ⟨LA, rfl, (isSteinbergMonodromyLift3_build qA αA βA γA gA).1, ?_⟩
  have hΨ_val : (steinbergUpperFrobGL3 qA αA βA γA).val.map π = ΨB := by
    rw [hΨB_coords]
    have hq_val : π (qA : A) = (L.qUnit : B) := congrArg Units.val hqA
    have hα_val : π (αA : A) = ΨB 2 2 := congrArg Units.val hαA
    refine slg_matrix3_ext ?_ ?_ hγA (map_zero π) ?_ hβA (map_zero π) (map_zero π) hα_val
    · change π ((qA : A) ^ 2 * (αA : A)) = (L.qUnit : B) ^ 2 * ΨB 2 2
      rw [map_mul, map_pow, hq_val, hα_val]
    · change π ((qA : A) * βA) = (L.qUnit : B) * ΨB 1 2
      rw [map_mul, hq_val, hβA]
    · change π ((qA : A) * (αA : A)) = (L.qUnit : B) * ΨB 2 2
      rw [map_mul, hq_val, hα_val]
  have hfrob_eq : Matrix.GeneralLinearGroup.map π LA.frobGL = L.frobGL := Units.ext <| by
    change (gA.val * (steinbergUpperFrobGL3 qA αA βA γA).val * gA.inv).map π = L.frobGL.val
    have hg_val : gA.val.map π = gB := congrArg Units.val hgA
    have hg_inv : gA.inv.map π = giB := congrArg Units.inv hgA
    rw [slg_matrix_map_mul, slg_matrix_map_mul, hg_val, hΨ_val, hg_inv, hΨB_eq]
    calc gB * (giB * L.frobGL.val * gB) * giB
        = (gB * giB) * L.frobGL.val * (gB * giB) := by noncomm_ring
      _ = L.frobGL.val := by rw [L.frameGL.val_inv, Matrix.one_mul, Matrix.mul_one]
  cases L with
  | mk qB gB_u ΦB_u =>
    change SteinbergFramedLift3.mk (Units.map π.toMonoidHom qA) (Matrix.GeneralLinearGroup.map π
      gA) (Matrix.GeneralLinearGroup.map π LA.frobGL) = SteinbergFramedLift3.mk qB gB_u ΦB_u
    rw [hqA, hgA, hfrob_eq]
/-- **Unconditional square-zero lifting of framed Steinberg monodromy representations**. -/
theorem sqZero_lift_steinbergFramedLift3 {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B}
    (hsurj : Function.Surjective π) (hker : RingHom.ker π ^ 2 = ⊥) (L : SteinbergFramedLift3 B) (hL
    : IsSteinbergMonodromyLift3 L) : ∃ LA : SteinbergFramedLift3 A, IsSteinbergMonodromyLift3 LA ∧
    mapSteinbergFramedLift3 π LA = L := by
  obtain ⟨qA, hqA⟩ := slg_sqZero_lift_unit hsurj hker L.qUnit
  obtain ⟨LA, _, hLA, hmap⟩ := sqZero_lift_steinbergFramedLift3_of_qUnit hsurj hker L hL qA hqA
  exact ⟨LA, hLA, hmap⟩
/-- Generic $9$-dimensional Steinberg tangent space equivalence onto $M_3(R)$. -/
def steinbergTangentMatrixEquiv3 {R : Type*} [CommRing R] (q : R) : ((Matrix (Fin 3) (Fin 3) R ⧸
    (steinbergCentralizer3 R).toSubmodule) × steinbergMonodromyFrobSubmodule3 q) ≃ₗ[R] Matrix (Fin
    3) (Fin 3) R :=
  ((steinbergOrbitQuotEquiv3 R).prodCongr (steinbergMonodromyFrobEquiv3 q).symm).trans
    { toFun := fun p ↦ Matrix.of fun i j ↦
        if i.val = 0 then p.1 ⟨j.val, by omega⟩
        else if i.val = 1 then p.1 ⟨3 + j.val, by omega⟩ else p.2 j
      map_add' := fun p₁ p₂ ↦ Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.of_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        split_ifs
        all_goals rfl
      map_smul' := fun r p ↦ Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, Matrix.of_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          RingHom.id_apply]
        split_ifs
        all_goals rfl
      invFun := fun M ↦
        (fun k ↦ if hk : k.val < 3 then M 0 ⟨k.val, hk⟩ else M 1 ⟨k.val - 3, by omega⟩,
         fun j ↦ M 2 j)
      left_inv := fun p ↦ Prod.ext
        (funext fun ⟨k, hk⟩ ↦ by rcases k with _ | _ | _ | _ | _ | _ | k
                                 all_goals try rfl
                                 omega) rfl
      right_inv := fun M ↦ Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
        rcases i with _ | _ | _ | i
        all_goals rcases j with _ | _ | _ | j
        all_goals try rfl
        all_goals omega }
/-- Over any field $K$, the generic Steinberg local tangent space has exact `finrank = 9`. -/
theorem finrank_steinbergTangentSpace3 (K : Type*) [Field K] (q : K) : Function.Bijective
    (steinbergTangentMatrixEquiv3 q) ∧ FiniteDimensional K ((Matrix (Fin 3) (Fin 3) K ⧸
    (steinbergCentralizer3 K).toSubmodule) × steinbergMonodromyFrobSubmodule3 q) ∧ Module.finrank K
    ((Matrix (Fin 3) (Fin 3) K ⧸ (steinbergCentralizer3 K).toSubmodule) ×
    steinbergMonodromyFrobSubmodule3 q) = 9 := by
  refine ⟨(steinbergTangentMatrixEquiv3 q).bijective,
    Module.Finite.equiv (steinbergTangentMatrixEquiv3 q).symm, ?_⟩
  rw [(steinbergTangentMatrixEquiv3 q).finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    CommSemiring.finrank_self]
/-- Canonical $R$-algebra evaluation homomorphism `MvPowerSeries (Fin 9) R →ₐ[R] S` at a nilpotent
nine-tuple $b$. -/
noncomputable def steinbergPowerSeriesEval9 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {b : Fin 9 → S} (hb : ∀ i : Fin 9, IsNilpotent (b i)) : MvPowerSeries (Fin 9) R →ₐ[R] S :=
  ({ toRingHom := MvPowerSeries.constantCoeff
     commutes' := fun r ↦ by
       change MvPowerSeries.constantCoeff (algebraMap R (MvPowerSeries (Fin 9) S) r) = algebraMap R
         S r
       rw [IsScalarTower.algebraMap_apply R S (MvPowerSeries (Fin 9) S),
         MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self,
         RingHom.id_apply] } :
      MvPowerSeries (Fin 9) S →ₐ[R] S).comp
    (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_nilpotent
      (a := fun i : Fin 9 ↦ (MvPowerSeries.C (b i) : MvPowerSeries (Fin 9) S))
      (fun i ↦ MvPowerSeries.constantCoeff_C (b i) ▸ hb i)))
/-- `steinbergPowerSeriesEval9 hb` evaluates `MvPowerSeries.X i` to `b i`. -/
@[scoped simp] theorem steinbergPowerSeriesEval9_X {R S : Type*} [CommRing R] [CommRing S] [Algebra
    R S] {b : Fin 9 → S} (hb : ∀ i : Fin 9, IsNilpotent (b i)) (i : Fin 9) :
    steinbergPowerSeriesEval9 hb (MvPowerSeries.X i : MvPowerSeries (Fin 9) R) = b i := by
  unfold steinbergPowerSeriesEval9
  rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X
    (MvPowerSeries.hasSubst_of_constantCoeff_nilpotent
      (a := fun k : Fin 9 ↦ (MvPowerSeries.C (b k) : MvPowerSeries (Fin 9) S))
      (fun k ↦ MvPowerSeries.constantCoeff_C (b k) ▸ hb k))]
  exact MvPowerSeries.constantCoeff_C (b i)
/-- **Square-zero formal smoothness of `MvPowerSeries (Fin 9) R`**. -/
theorem sqZero_lift_steinbergPowerSeries9 {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (π : A →ₐ[R] B) (hsurj : Function.Surjective π) (hker : RingHom.ker
    (π : A →+* B) ^ 2 = ⊥) {b : Fin 9 → B} (hb : ∀ i : Fin 9, IsNilpotent (b i)) : ∃ (a : Fin 9 →
    A) (ha : ∀ i : Fin 9, IsNilpotent (a i)), (∀ i : Fin 9, π (a i) = b i) ∧ π.comp
    (steinbergPowerSeriesEval9 ha) = steinbergPowerSeriesEval9 hb := by
  let a : Fin 9 → A := fun i ↦ Function.surjInv hsurj (b i)
  have hπa : ∀ i : Fin 9, π (a i) = b i := fun i ↦ Function.surjInv_eq hsurj (b i)
  have ha : ∀ i : Fin 9, IsNilpotent (a i) := fun i ↦ by
    obtain ⟨m, hm⟩ := hb i
    have hker_m : (π : A →+* B) ((a i) ^ m) = 0 := by
      change π ((a i) ^ m) = 0
      rw [map_pow, hπa i, hm]
    exact ⟨2 * m, by rw [pow_mul', sq]
                     exact slg_sqZero_mul_eq_zero hker hker_m hker_m⟩
  refine ⟨a, ha, hπa, AlgHom.ext fun f ↦ ?_⟩
  let aSer : Fin 9 → MvPowerSeries (Fin 9) A := fun i ↦ MvPowerSeries.C (a i)
  let bSer : Fin 9 → MvPowerSeries (Fin 9) B := fun i ↦ MvPowerSeries.C (b i)
  have haSubst := MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (a := aSer) fun i ↦
    MvPowerSeries.constantCoeff_C (a i) ▸ ha i
  have hbSubst := MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (a := bSer) fun i ↦
    MvPowerSeries.constantCoeff_C (b i) ▸ hb i
  rw [AlgHom.comp_apply]
  unfold steinbergPowerSeriesEval9
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.coe_substAlgHom]
  change π (MvPowerSeries.constantCoeff (MvPowerSeries.subst aSer f)) = MvPowerSeries.constantCoeff
    (MvPowerSeries.subst bSer f)
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply (MvPowerSeries.subst aSer f), ←
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply (MvPowerSeries.subst bSer f),
    MvPowerSeries.coeff_subst haSubst f 0, MvPowerSeries.coeff_subst hbSubst f 0]
  have hπ_coe {x : A} : π x = π.toRingHom.toAddMonoidHom x := rfl
  rw [hπ_coe, AddMonoidHom.map_finsum _ (MvPowerSeries.coeff_subst_finite haSubst f 0)]
  refine finsum_congr fun d ↦ ?_
  change π (MvPowerSeries.coeff d f • MvPowerSeries.constantCoeff (d.prod fun s e ↦ aSer s ^ e)) =
    MvPowerSeries.coeff d f • MvPowerSeries.constantCoeff (d.prod fun s e ↦ bSer s ^ e)
  rw [map_smul, map_finsuppProd, map_finsuppProd, map_finsuppProd]
  exact congrArg _ (Finset.prod_congr rfl fun s _ ↦ by
    simp only [aSer, bSer, map_pow, MvPowerSeries.constantCoeff_C, hπa s])
/-! ### 5. Multi-Prime Ground Producers and Hypothesis-Sharpness Counterexamples -/
/-- Closed ground Steinberg local place at $(\ell, q_v) = (5, 2)$. -/
def steinbergPlace52 : SteinbergLocalPlace := ⟨0, 0, 0⟩
/-- Closed ground Steinberg local place at $(\ell, q_v) = (7, 3)$. -/
def steinbergPlace73 : SteinbergLocalPlace := ⟨1, 1, 0⟩
/-- Closed ground Steinberg local place at $(\ell, q_v) = (11, 4)$ ($f_v = 2$ over $p_0 = 2$). -/
def steinbergPlace114 : SteinbergLocalPlace := ⟨3, 0, 1⟩
/-- Evaluation of `steinbergPlace52`, `steinbergPlace73`, and `steinbergPlace114`. -/
theorem steinbergGroundPlaces_values :
    (steinbergEll steinbergPlace52, steinbergResidueCard steinbergPlace52) = (5, 2) ∧
      (steinbergEll steinbergPlace73, steinbergResidueCard steinbergPlace73) = (7, 3) ∧
      (steinbergEll steinbergPlace114, steinbergResidueCard steinbergPlace114) = (11, 4) :=
  ⟨rfl, rfl, Prod.ext rfl (by change (0 + 2) ^ (1 + 1) = 4
                              norm_num)⟩
/-- Closed ground framed Steinberg lift over $\mathbb{Q}$ at $q_v = 2$. -/
def steinbergLift52Q : SteinbergFramedLift3 ℚ :=
  steinbergBuildFramedLift3 ⟨2, 1 / 2, by norm_num, by norm_num⟩
    ⟨1, 1, by norm_num, by norm_num⟩ 1 0 (steinbergLowerBruhatGL3 1 0 0)
/-- Closed ground framed Steinberg lift over $\mathbb{Q}$ at $q_v = 3$. -/
def steinbergLift73Q : SteinbergFramedLift3 ℚ :=
  steinbergBuildFramedLift3 ⟨3, 1 / 3, by norm_num, by norm_num⟩
    ⟨2, 1 / 2, by norm_num, by norm_num⟩ 1 3 (steinbergLowerBruhatGL3 0 1 0)
/-- Closed ground framed Steinberg lift over $\mathbb{Q}$ at $q_v = 4$. -/
def steinbergLift114Q : SteinbergFramedLift3 ℚ :=
  steinbergBuildFramedLift3 ⟨4, 1 / 4, by norm_num, by norm_num⟩
    ⟨1, 1, by norm_num, by norm_num⟩ 2 1 1
/-- Closed residual framed Steinberg lift over $\mathbb{Z}/5\mathbb{Z}$ at $q_v = 2$. -/
def steinbergLift52ZMod5 : SteinbergFramedLift3 (ZMod 5) :=
  steinbergBuildFramedLift3
    ⟨2, 3, by rw [show (2 : ZMod 5) * 3 = ((5 : ℕ) : ZMod 5) + 1 by norm_num, ZMod.natCast_self,
                zero_add],
      by rw [show (3 : ZMod 5) * 2 = ((5 : ℕ) : ZMod 5) + 1 by norm_num, ZMod.natCast_self,
           zero_add]⟩ 1 1 2 (steinbergLowerBruhatGL3 1 0 0)
/-- Closed residual framed Steinberg lift over $\mathbb{Z}/7\mathbb{Z}$ at $q_v = 3$. -/
def steinbergLift73ZMod7 : SteinbergFramedLift3 (ZMod 7) :=
  steinbergBuildFramedLift3
    ⟨3, 5, by rw [show (3 : ZMod 7) * 5 = 2 * ((7 : ℕ) : ZMod 7) + 1 by norm_num,
                ZMod.natCast_self, mul_zero, zero_add],
      by rw [show (5 : ZMod 7) * 3 = 2 * ((7 : ℕ) : ZMod 7) + 1 by norm_num,
           ZMod.natCast_self, mul_zero, zero_add]⟩ 1 2 1 (steinbergLowerBruhatGL3 0 1 0)
/-- Ground verification for `steinbergLift52Q`, `steinbergLift73Q`, and `steinbergLift114Q`. -/
theorem isSteinbergMonodromyLift3_groundQ : IsSteinbergMonodromyLift3 steinbergLift52Q ∧
    IsSteinbergMonodromyLift3 steinbergLift73Q ∧ IsSteinbergMonodromyLift3 steinbergLift114Q ∧
    steinbergLift52Q.frameGL = steinbergLowerBruhatGL3 1 0 0 :=
  ⟨(isSteinbergMonodromyLift3_build _ _ 1 0 _).1, (isSteinbergMonodromyLift3_build _ _ 1 3 _).1,
    (isSteinbergMonodromyLift3_build _ _ 2 1 _).1, rfl⟩
/-- Ground verification and non-banality for `steinbergLift52ZMod5` and `steinbergLift73ZMod7`. -/
theorem isSteinbergMonodromyLift3_groundZMod : IsSteinbergMonodromyLift3 steinbergLift52ZMod5 ∧
    IsSteinbergMonodromyLift3 steinbergLift73ZMod7 ∧ IsUnit ((steinbergLift52ZMod5.qUnit : ZMod 5)
    - 1) ∧ IsUnit ((steinbergLift73ZMod7.qUnit : ZMod 7) - 1) := by
  refine ⟨(isSteinbergMonodromyLift3_build _ 1 1 2 _).1,
    (isSteinbergMonodromyLift3_build _ 1 2 1 _).1, ?_, ?_⟩
  · change IsUnit ((2 : ZMod 5) - 1)
    rw [show (2 : ZMod 5) - 1 = 1 by norm_num]
    exact isUnit_one
  · change IsUnit ((3 : ZMod 7) - 1)
    rw [show (3 : ZMod 7) - 1 = 2 by norm_num]
    have h24 : (2 : ZMod 7) * 4 = 1 := by
      rw [show (2 : ZMod 7) * 4 = ((7 : ℕ) : ZMod 7) + 1 by norm_num, ZMod.natCast_self, zero_add]
    exact ⟨⟨2, 4, h24, mul_comm (2 : ZMod 7) 4 ▸ h24⟩, rfl⟩
/-- Subregular rank-$1$ nilpotent Jordan matrix $N_{\mathrm{sub}} = E_{0,2}$ in $M_3(R)$. -/
def steinbergSubregNilp3 (R : Type*) [Semiring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]
/-- Centralizer $R$-subalgebra $\mathfrak{z}_{M_3(R)}(E_{0,2})$ of $E_{0,2}$. -/
def steinbergSubregCentralizer3 (R : Type*) [CommRing R] : Subalgebra R (Matrix (Fin 3) (Fin 3) R)
    where
  carrier := {C | C * steinbergSubregNilp3 R = steinbergSubregNilp3 R * C}
  mul_mem' {A B} hA hB := show (A * B) * _ = _ * (A * B) by
    rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  one_mem' := (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  add_mem' {A B} hA hB := show (A + B) * _ = _ * (A + B) by
    rw [Matrix.add_mul, Matrix.mul_add, hA, hB]
  zero_mem' := (Matrix.zero_mul _).trans (Matrix.mul_zero _).symm
  algebraMap_mem' r := Algebra.commutes r (steinbergSubregNilp3 R)
private def slgSubregCentralizerEquiv3 (R : Type*) [CommRing R] : (Fin 5 → R) ≃ₗ[R]
    steinbergSubregCentralizer3 R where
  toFun v := ⟨Matrix.of ![![v 0, v 1, v 2], ![0, v 3, v 4], ![0, 0, v 0]], by
    change Matrix.of _ * steinbergSubregNilp3 R = steinbergSubregNilp3 R * Matrix.of _
    refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    all_goals dsimp [steinbergSubregNilp3]
    all_goals ring⟩
  map_add' _ _ := Subtype.ext <|
    slg_matrix3_ext rfl rfl rfl (add_zero 0).symm rfl rfl (add_zero 0).symm (add_zero 0).symm rfl
  map_smul' r _ := Subtype.ext <|
    slg_matrix3_ext rfl rfl rfl (mul_zero r).symm rfl rfl (mul_zero r).symm (mul_zero r).symm rfl
  invFun C k :=
    if k.val = 0 then C.1 0 0 else if k.val = 1 then C.1 0 1 else if k.val = 2 then C.1 0 2
    else if k.val = 3 then C.1 1 1 else C.1 1 2
  left_inv v := funext fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl | ⟨_ + 5, h⟩ => absurd h (by omega)
  right_inv C := Subtype.ext <| by
    have hmul : Matrix.of ![![0, 0, C.1 0 0], ![0, 0, C.1 1 0], ![0, 0, C.1 2 0]] =
        Matrix.of ![![C.1 2 0, C.1 2 1, C.1 2 2], ![0, 0, 0], ![0, 0, 0]] := by
      refine (?_ : _ = C.1 * steinbergSubregNilp3 R).trans (C.2.trans ?_)
      all_goals refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals rw [Matrix.mul_apply, Fin.sum_univ_three]
      all_goals dsimp [steinbergSubregNilp3]
      all_goals ring
    exact slg_matrix3_ext rfl rfl rfl (congrFun (congrFun hmul 1) 2).symm rfl rfl (congrFun
      (congrFun hmul 0) 0) (congrFun (congrFun hmul 0) 1) (congrFun (congrFun hmul 0) 2)
/-- **Sharpness 1 (subregular centralizer jump)**: replacing $N_{\mathrm{St}}$ by subregular
$E_{0,2}$ jumps the centralizer dimension from $3$ to $5$ and drops the orbit dimension to $4$. -/
theorem sharpness_slg_subregular_centralizer_jump (K : Type*) [Field K] :
    FiniteDimensional K (steinbergSubregCentralizer3 K) ∧
      FiniteDimensional K
        (Matrix (Fin 3) (Fin 3) K ⧸ (steinbergSubregCentralizer3 K).toSubmodule) ∧
      (steinbergSubregNilp3 K) ^ 2 = 0 ∧
      (Module.finrank K (steinbergSubregCentralizer3 K),
        Module.finrank K
          (Matrix (Fin 3) (Fin 3) K ⧸ (steinbergSubregCentralizer3 K).toSubmodule)) = (5, 4) := by
  have h5 : Module.finrank K (steinbergSubregCentralizer3 K) = 5 := by
    rw [← (slgSubregCentralizerEquiv3 K).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hsq : (steinbergSubregNilp3 K) ^ 2 = 0 := by
    rw [sq]
    refine slg_matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [Matrix.mul_apply, Fin.sum_univ_three]
    all_goals dsimp [steinbergSubregNilp3]
    all_goals ring
  have hsum := Submodule.finrank_quotient_add_finrank (steinbergSubregCentralizer3 K).toSubmodule
  rw [Subalgebra.finrank_toSubmodule, h5, Module.finrank_matrix, Fintype.card_fin,
    CommSemiring.finrank_self] at hsum
  exact ⟨inferInstance, inferInstance, hsq, Prod.ext h5 (by omega)⟩
/-- **Sharpness 2 (zero monodromy destroys Bruhat flag uniqueness and eigenvalue progression)**. -/
theorem sharpness_slg_zero_monodromy_flag_nonunique (K : Type*) [Field K] :
    steinbergStrictLowerFromCoords3 (1 : K) 0 0 ≠ 0 ∧ IsSteinbergUpperTri3 ((1 -
    steinbergStrictLowerFromCoords3 (1 : K) 0 0 + (steinbergStrictLowerFromCoords3 (1 : K) 0 0) ^
    2) * (0 : Matrix (Fin 3) (Fin 3) K) * (1 + steinbergStrictLowerFromCoords3 (1 : K) 0 0)) ∧
    Matrix.diagonal ![(1 : ZMod 5), 2, 3] * (0 : Matrix (Fin 3) (Fin 3) (ZMod 5)) = (1 : ZMod 5) •
    ((0 : Matrix (Fin 3) (Fin 3) (ZMod 5)) * Matrix.diagonal ![(1 : ZMod 5), 2, 3]) ∧
    Matrix.diagonal ![(1 : ZMod 5), 2, 3] 0 0 ≠ (1 : ZMod 5) ^ 2 * Matrix.diagonal ![(1 : ZMod 5),
    2, 3] 2 2 := by
  refine ⟨fun h ↦ one_ne_zero (congrFun (congrFun h 1) 0),
    by rw [Matrix.mul_zero, Matrix.zero_mul]
       exact fun _ _ _ ↦ rfl,
    by rw [Matrix.mul_zero, Matrix.zero_mul, smul_zero], ?_⟩
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  intro h
  have hv := congrArg ZMod.val
    (show ((1 : ℕ) : ZMod 5) = ((3 : ℕ) : ZMod 5) by dsimp at h
                                                     simpa using h)
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  omega
/-- Infinitesimal scalar matrix $\varepsilon I_3$ over $\mathbb{Q}[\varepsilon]/(\varepsilon^2)$. -/
def steinbergArtinCubeScalar3 : Matrix (Fin 3) (Fin 3) (TrivSqZeroExt ℚ ℚ) :=
  Matrix.scalar (Fin 3) (TrivSqZeroExt.inr (1 : ℚ))
/-- **Sharpness 3 (unreduced Artinian cube locus)**: $(\varepsilon I_3)^2 = (\varepsilon I_3)^3 =
0$ yet $\varepsilon I_3 \neq 0$ and $\mathrm{tr}(\varepsilon I_3) \neq 0$. -/
theorem sharpness_slg_artinian_cube_unreduced : steinbergArtinCubeScalar3 ≠ 0 ∧
    steinbergArtinCubeScalar3 ^ 2 = 0 ∧ steinbergArtinCubeScalar3 ^ 3 = 0 ∧ Matrix.trace
    steinbergArtinCubeScalar3 ≠ 0 := by
  have hsq : steinbergArtinCubeScalar3 ^ 2 = 0 := by
    unfold steinbergArtinCubeScalar3
    rw [sq, ← map_mul, TrivSqZeroExt.inr_mul_inr ℚ (1 : ℚ) (1 : ℚ), map_zero]
  refine ⟨fun h0 ↦ ?_, hsq, by rw [pow_succ, hsq, zero_mul], fun htr ↦ ?_⟩
  · have h00 := congrArg TrivSqZeroExt.snd (congrFun (congrFun h0 0) 0)
    change (1 : ℚ) = 0 at h00
    norm_num at h00
  · have hsnd := congrArg TrivSqZeroExt.snd htr
    rw [steinbergArtinCubeScalar3, Matrix.trace, Fin.sum_univ_three] at hsnd
    change TrivSqZeroExt.snd (TrivSqZeroExt.inr (1 : ℚ) + TrivSqZeroExt.inr (1 : ℚ) +
      TrivSqZeroExt.inr (1 : ℚ)) = 0 at hsnd
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr] at hsnd
    norm_num at hsnd
/-- Lower-corner invertible perturbation $\Phi_{\mathrm{low}} = I_3 + E_{2,0} \in M_3(R)$. -/
def steinbergLowerPerturbFrob3 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  1 + steinbergStrictLowerFromCoords3 0 0 1
/-- Unimodularity, invertibility, and corner entry $1$ of `steinbergLowerPerturbFrob3 R`. -/
theorem steinbergLowerPerturbFrob3_det_unit (R : Type*) [CommRing R] :
    (steinbergLowerPerturbFrob3 R).det = 1 ∧ IsUnit (steinbergLowerPerturbFrob3 R) ∧
      steinbergLowerPerturbFrob3 R 2 0 = 1 := by
  have hmul := steinbergStrictLower3_unipotent_inv (isSteinbergStrictLower3_fromCoords (0 : R) 0 1)
  refine ⟨?_, ⟨⟨steinbergLowerPerturbFrob3 R,
    1 - steinbergStrictLowerFromCoords3 0 0 1 + (steinbergStrictLowerFromCoords3 0 0 1) ^ 2,
    hmul.2.1, hmul.2.2⟩, rfl⟩, ?_⟩
  · rw [steinbergLowerPerturbFrob3, slg_one_entries, Matrix.det_fin_three]
    dsimp [steinbergStrictLowerFromCoords3]
    ring
  · rw [steinbergLowerPerturbFrob3, slg_one_entries]
    exact zero_add 1
/-- **Sharpness 4 (lower-triangular Frobenius entry breaks Weil–Deligne monodromy)**. -/
theorem sharpness_slg_lower_frob_breaks_monodromy (R : Type*) [CommRing R] [Nontrivial R] : IsUnit
    (steinbergLowerPerturbFrob3 R) ∧ ∀ q : R, steinbergLowerPerturbFrob3 R * steinbergStdNilp3 R ≠
    q • (steinbergStdNilp3 R * steinbergLowerPerturbFrob3 R) := by
  refine ⟨(steinbergLowerPerturbFrob3_det_unit R).2.1, fun q h ↦ ?_⟩
  have h21 := congrFun (congrFun h 2) 1
  rw [slg_mul_steinbergStdNilp3, slg_steinbergStdNilp3_mul] at h21
  exact one_ne_zero ((steinbergLowerPerturbFrob3_det_unit R).2.2 ▸ (h21.trans (mul_zero q)))
/-- **Sharpness 5 (banal congruence $q_v \equiv 1 \bmod \ell$ collapses eigenvalue separation)**. -/
theorem sharpness_slg_banal_eigenvalue_collision : ¬ IsUnit ((6 : ZMod 5) - 1) ∧ ∀ Φ : Matrix (Fin
    3) (Fin 3) (ZMod 5), Φ * steinbergStdNilp3 (ZMod 5) = (6 : ZMod 5) • (steinbergStdNilp3 (ZMod
    5) * Φ) → Φ ∈ steinbergCentralizer3 (ZMod 5) ∧ Φ 0 0 = Φ 1 1 ∧ Φ 1 1 = Φ 2 2 := by
  have h6 : (6 : ZMod 5) = 1 := by
    rw [show (6 : ZMod 5) = ((5 : ℕ) : ZMod 5) + 1 by norm_num, ZMod.natCast_self, zero_add]
  refine ⟨?_, fun Φ hΦ ↦ ?_⟩
  · rw [h6, sub_self]
    have : Nontrivial (ZMod 5) := ⟨⟨0, 1, fun h01 ↦ by
      have hv := congrArg ZMod.val (show ((0 : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) by simpa using h01)
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      omega⟩⟩
    exact not_isUnit_zero
  · rw [h6] at hΦ
    have hdiag := steinbergMonodromyFrob_upperTri_and_diag hΦ
    rw [one_smul] at hΦ
    exact ⟨hΦ, by rw [hdiag.2.1, hdiag.2.2.1, one_pow, one_mul],
      by rw [hdiag.2.2.1, one_mul]⟩

end NumberTheory.GaloisDeformation.SteinbergLiftGl3
