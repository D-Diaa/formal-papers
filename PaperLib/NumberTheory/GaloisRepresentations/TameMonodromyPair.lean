module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Grothendieck Tame Monodromy and Weil-Deligne Representations

Concrete matrix formalization of truncated nilpotent logarithms and exponentials over
characteristic-zero fields, Grothendieck's tame monodromy correspondence (Tate, 1979,
Theorem 4.2.1), spectral and trace properties, and algebraic and complex local Euler factors.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.TameMonodromyPair

open scoped Matrix

section NilpotentMatrixCalculus

private noncomputable def evalSeries {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    (n : ℕ) (x : A) (f : PowerSeries K) : A :=
  ∑ k ∈ Finset.range n, PowerSeries.coeff k f • x ^ k
private theorem pow_zero_of_ge {A : Type*} [MonoidWithZero A] {x : A} {n k : ℕ}
    (hx : x ^ n = 0) (hk : n ≤ k) : x ^ k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hx, zero_mul]
private theorem aeval_eq_evalSeries {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {n : ℕ} {x : A} (hx : x ^ n = 0) (p : Polynomial K) :
    Polynomial.aeval x p = evalSeries n x (p : PowerSeries K) := by
  have hdeg : p.natDegree < max n (p.natDegree + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self p.natDegree) (le_max_right n (p.natDegree + 1))
  rw [Polynomial.aeval_eq_sum_range' hdeg x,
    ← Finset.sum_range_add_sum_Ico _ (le_max_left n (p.natDegree + 1))]
  have htail : ∑ i ∈ Finset.Ico n (max n (p.natDegree + 1)), p.coeff i • x ^ i = 0 :=
    Finset.sum_eq_zero (fun i hi ↦ by rw [pow_zero_of_ge hx (Finset.mem_Ico.mp hi).1, smul_zero])
  rw [htail, add_zero, evalSeries]
  exact Finset.sum_congr rfl (fun k _ ↦ by rw [Polynomial.coeff_coe])
private theorem evalSeries_trunc {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    (n : ℕ) (x : A) (f : PowerSeries K) :
    evalSeries n x (PowerSeries.trunc n f : PowerSeries K) = evalSeries n x f :=
  Finset.sum_congr rfl (fun k hk ↦ by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left (Finset.mem_range.mp hk)])
private theorem aeval_trunc_eq_evalSeries {K : Type*} [Field K] {A : Type*} [Ring A]
    [Algebra K A] {n : ℕ} {x : A} (hx : x ^ n = 0) (f : PowerSeries K) :
    Polynomial.aeval x (PowerSeries.trunc n f) = evalSeries n x f := by
  rw [aeval_eq_evalSeries hx, evalSeries_trunc]
private noncomputable def evalSeriesAlgHom (K : Type*) [Field K] {A : Type*} [Ring A]
    [Algebra K A] {n : ℕ} {x : A} (hx : x ^ n = 0) : PowerSeries K →ₐ[K] A where
  toFun := evalSeries n x
  map_one' := by rw [← Polynomial.coe_one, ← aeval_eq_evalSeries hx, map_one]
  map_mul' f g := by
    rw [← aeval_trunc_eq_evalSeries hx f, ← aeval_trunc_eq_evalSeries hx g, ← map_mul,
      aeval_eq_evalSeries hx]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    rw [Polynomial.coe_mul,
      ← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g (Finset.mem_range.mp hk)]
  map_zero' := Finset.sum_eq_zero (fun _ _ ↦ by rw [map_zero, zero_smul])
  map_add' f g := by
    unfold evalSeries
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by rw [map_add, add_smul])
  commutes' r := by
    rw [PowerSeries.algebraMap_apply, ← Polynomial.coe_C, ← aeval_eq_evalSeries hx,
      Polynomial.aeval_C]
    simp
private theorem evalSeries_X {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {n : ℕ} {x : A} (hx : x ^ n = 0) : evalSeries n x (PowerSeries.X : PowerSeries K) = x := by
  rw [← Polynomial.coe_X, ← aeval_eq_evalSeries hx, Polynomial.aeval_X]
private theorem evalSeries_X_pow_mul {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {n : ℕ} {x : A} (hx : x ^ n = 0) (p : PowerSeries K) :
    evalSeries n x ((PowerSeries.X : PowerSeries K) ^ n * p) = 0 := by
  rw [← aeval_trunc_eq_evalSeries hx, PowerSeries.trunc_X_pow_self_mul, map_zero]
private theorem evalSeries_nilpotent {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {n : ℕ} {x : A} (hx : x ^ n = 0) {g : PowerSeries K}
    (hg : PowerSeries.constantCoeff g = 0) : (evalSeries n x g) ^ n = 0 := by
  obtain ⟨q, rfl⟩ := PowerSeries.X_dvd_iff.mpr hg
  change (evalSeriesAlgHom K hx ((PowerSeries.X : PowerSeries K) * q)) ^ n = 0
  rw [← map_pow, mul_pow]
  exact evalSeries_X_pow_mul hx (q ^ n)
private theorem evalSeries_subst {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {n : ℕ} {x : A} (hx : x ^ n = 0) {g : PowerSeries K}
    (hg : PowerSeries.constantCoeff g = 0) (f : PowerSeries K) :
    evalSeries n x (f.subst g : PowerSeries K) = evalSeries n (evalSeries n x g) f := by
  have hgs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hy : (evalSeries n x g) ^ n = 0 := evalSeries_nilpotent hx hg
  have hsplit := PowerSeries.eq_X_pow_mul_shift_add_trunc n f
  set tail : PowerSeries K := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) f
  set tailSub : PowerSeries K := tail.subst g
  set truncSub : PowerSeries K := (f.trunc n : PowerSeries K).subst g
  have hsub : (f.subst g : PowerSeries K) = g ^ n * tailSub + truncSub := by
    have hmap : (f.subst g : PowerSeries K) =
        (((PowerSeries.X : PowerSeries K) ^ n * tail + (f.trunc n : PowerSeries K)).subst g :
          PowerSeries K) := congrArg (fun p : PowerSeries K ↦ (p.subst g : PowerSeries K)) hsplit
    rw [PowerSeries.subst_add hgs, PowerSeries.subst_mul hgs, PowerSeries.subst_pow hgs,
      PowerSeries.subst_X hgs] at hmap
    exact hmap
  have hvanish : evalSeries n x (g ^ n * tailSub) = 0 := by
    change evalSeriesAlgHom K hx (g ^ n * tailSub) = 0
    rw [map_mul, map_pow]
    change (evalSeries n x g) ^ n * evalSeries n x tailSub = 0
    rw [hy, zero_mul]
  have hpoly : evalSeries n x truncSub = Polynomial.aeval (evalSeries n x g) (f.trunc n) := by
    dsimp [truncSub]
    rw [PowerSeries.subst_coe hgs]
    change ((evalSeriesAlgHom K hx).comp (Polynomial.aeval g)) (f.trunc n) =
      Polynomial.aeval (evalSeries n x g) (f.trunc n)
    refine AlgHom.congr_fun (Polynomial.algHom_ext ?_) (f.trunc n)
    rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X]
    rfl
  rw [hsub, show evalSeries n x (g ^ n * tailSub + truncSub) =
      evalSeries n x (g ^ n * tailSub) + evalSeries n x truncSub from
      map_add (evalSeriesAlgHom K hx) _ _,
    hvanish, zero_add, hpoly, aeval_trunc_eq_evalSeries hy f]

private theorem subst_log_pow {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    ((PowerSeries.log K).subst (((1 : PowerSeries K) + PowerSeries.X) ^ m - 1) : PowerSeries K) =
      (m : K) • PowerSeries.log K := by
  cases m with
  | zero =>
    rw [pow_zero, sub_self, Nat.cast_zero, zero_smul]
    exact PowerSeries.subst_zero_of_constantCoeff_zero PowerSeries.constantCoeff_log
  | succ k =>
    have : HasUniqueDiv K := .of_module_rat K
    set X1 : PowerSeries K := (1 : PowerSeries K) + PowerSeries.X
    set g : PowerSeries K := X1 ^ (k + 1) - 1
    have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g, X1]
    have hgs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
    have hunit : IsUnit X1 := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [X1])
    refine PowerSeries.derivative.ext ?_ ?_
    · apply hunit.mul_right_cancel
      set dlogSub : PowerSeries K := (PowerSeries.derivative (R := K) (PowerSeries.log K)).subst g
      have hinv : dlogSub * X1 ^ (k + 1) = 1 := by
        have hrel : (((PowerSeries.derivative (R := K) (PowerSeries.log K) * X1).subst g) :
            PowerSeries K) = ((1 : PowerSeries K).subst g : PowerSeries K) :=
          congrArg (fun p : PowerSeries K ↦ (p.subst g : PowerSeries K))
            (PowerSeries.derivative_log_mul_one_add_X (A := K))
        rw [PowerSeries.subst_mul hgs, PowerSeries.subst_add hgs, PowerSeries.subst_X hgs] at hrel
        have hcoe : ((1 : Polynomial K) : PowerSeries K) = 1 := Polynomial.coe_one
        have hone : ((1 : PowerSeries K).subst g : PowerSeries K) = 1 := by
          rw [← hcoe, PowerSeries.subst_coe hgs, map_one]
          exact hcoe.symm
        have hadd : (1 : PowerSeries K) + g = X1 ^ (k + 1) := by simp [g]
        rw [hone, hadd] at hrel
        exact hrel
      have hdg : PowerSeries.derivative (R := K) g = ((k + 1 : ℕ) : PowerSeries K) * X1 ^ k := by
        dsimp [g, X1]
        rw [map_sub, PowerSeries.derivative_pow, PowerSeries.derivative_one, sub_zero, map_add,
          PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add, mul_one,
          add_tsub_cancel_right]
      have hsmulD := (PowerSeries.derivative (R := K)).map_smul (↑(k + 1) : K) (PowerSeries.log K)
      have hcast : ((k + 1 : ℕ) : PowerSeries K) * 1 = (↑(k + 1) : K) • (1 : PowerSeries K) := by
        rw [mul_one, ← nsmul_one, ← Nat.cast_smul_eq_nsmul K]
      rw [PowerSeries.derivative_subst hgs, hdg, hsmulD]
      change dlogSub * (((k + 1 : ℕ) : PowerSeries K) * X1 ^ k) * X1 =
        ((↑(k + 1) : K) • PowerSeries.derivative (R := K) (PowerSeries.log K)) * X1
      calc dlogSub * (((k + 1 : ℕ) : PowerSeries K) * X1 ^ k) * X1
          = ((k + 1 : ℕ) : PowerSeries K) * (dlogSub * (X1 ^ k * X1)) := by ring
        _ = ((k + 1 : ℕ) : PowerSeries K) * 1 := by rw [← pow_succ, hinv]
        _ = (↑(k + 1) : K) • (PowerSeries.derivative (R := K) (PowerSeries.log K) * X1) := by
              rw [hcast]
              dsimp [X1]
              rw [PowerSeries.derivative_log_mul_one_add_X]
        _ = ((↑(k + 1) : K) • PowerSeries.derivative (R := K) (PowerSeries.log K)) * X1 :=
              (smul_mul_assoc _ _ _).symm
    · rw [PowerSeries.constantCoeff_eq,
        PowerSeries.constantCoeff_subst_eq_zero hg0 _ PowerSeries.constantCoeff_log,
        PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_log, mul_zero]

/-- Truncated formal matrix logarithm around the identity matrix of size `n`. -/
noncomputable def nilpotentMatrixLog {K : Type*} [Field K] (n : ℕ)
    (u : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  ∑ k ∈ Finset.Ico 1 n, (-1 : K) ^ (k - 1) • ((k : K)⁻¹ • (u - 1) ^ k)

/-- Truncated formal matrix exponential of size `n`. -/
noncomputable def nilpotentMatrixExp {K : Type*} [Field K] (n : ℕ)
    (N : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  ∑ k ∈ Finset.range n, (Nat.factorial k : K)⁻¹ • N ^ k

private theorem nilpotentMatrixLog_eq_evalSeries {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (u : Matrix (Fin n) (Fin n) K) :
    nilpotentMatrixLog n u = evalSeries n (u - 1) (PowerSeries.log K) := by
  cases n with
  | zero => simp [nilpotentMatrixLog, evalSeries]
  | succ m =>
    unfold nilpotentMatrixLog evalSeries
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), PowerSeries.coeff_log, ite_eq_left rfl,
      zero_smul, zero_add]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hkpos : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [PowerSeries.coeff_log, ite_eq_right (Nat.one_le_iff_ne_zero.mp hkpos), smul_smul]
    congr 1
    have hpow : (-1 : K) ^ (k + 1) = (-1 : K) ^ (k - 1) := by
      rw [show k + 1 = k - 1 + 2 by omega, pow_add]
      norm_num
    simp [div_eq_mul_inv, hpow]
private theorem nilpotentMatrixExp_eq_evalSeries {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (N : Matrix (Fin n) (Fin n) K) :
    nilpotentMatrixExp n N = evalSeries n N (PowerSeries.exp K) :=
  Finset.sum_congr rfl (fun k _ ↦ by simp [PowerSeries.coeff_exp, one_div])
private theorem nilpotentMatrixExp_sub_one_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) :
    nilpotentMatrixExp n N - 1 = evalSeries n N (PowerSeries.exp K - (1 : PowerSeries K)) := by
  rw [nilpotentMatrixExp_eq_evalSeries]
  change evalSeriesAlgHom K hN (PowerSeries.exp K) - 1 =
    evalSeriesAlgHom K hN (PowerSeries.exp K - (1 : PowerSeries K))
  rw [← map_one (evalSeriesAlgHom K hN), ← map_sub]

/-- Polynomial evaluation representation of the truncated nilpotent matrix logarithm. -/
theorem nilpotentMatrixLog_eq_aeval {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {u : Matrix (Fin n) (Fin n) K} (hu : (u - 1) ^ n = 0) :
    nilpotentMatrixLog n u =
      Polynomial.aeval (u - 1) (PowerSeries.trunc n (PowerSeries.log K)) := by
  rw [nilpotentMatrixLog_eq_evalSeries, aeval_trunc_eq_evalSeries hu]

/-- Polynomial evaluation representation of the truncated nilpotent matrix exponential. -/
theorem nilpotentMatrixExp_eq_aeval {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) :
    nilpotentMatrixExp n N = Polynomial.aeval N (PowerSeries.trunc n (PowerSeries.exp K)) := by
  rw [nilpotentMatrixExp_eq_evalSeries, aeval_trunc_eq_evalSeries hN]

/-- Evaluation of the truncated matrix logarithm at the identity matrix vanishes. -/
@[scoped simp]
theorem nilpotentMatrixLog_one {K : Type*} [Field K] (n : ℕ) :
    nilpotentMatrixLog n (1 : Matrix (Fin n) (Fin n) K) = 0 :=
  Finset.sum_eq_zero (fun k hk ↦ by
    rw [sub_self, zero_pow (Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hk).1),
      smul_zero, smul_zero])

/-- Evaluation of the truncated matrix exponential at zero equals `1` when `1 ≤ n`. -/
@[scoped simp]
theorem nilpotentMatrixExp_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    nilpotentMatrixExp n (0 : Matrix (Fin n) (Fin n) K) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold nilpotentMatrixExp
  rw [Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range m,
      (Nat.factorial (k + 1) : K)⁻¹ • (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) ^ (k + 1) = 0 :=
    Finset.sum_eq_zero (fun k _ ↦ by rw [zero_pow (Nat.succ_ne_zero k), smul_zero])
  rw [htail, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]

/-- If `u - 1` is `n`-nilpotent, then `nilpotentMatrixLog n u` is `n`-nilpotent. -/
theorem pow_nilpotentMatrixLog_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {u : Matrix (Fin n) (Fin n) K} (hu : (u - 1) ^ n = 0) :
    (nilpotentMatrixLog n u) ^ n = 0 := by
  rw [nilpotentMatrixLog_eq_evalSeries]
  exact evalSeries_nilpotent hu PowerSeries.constantCoeff_log

/-- If `N` is `n`-nilpotent, then `nilpotentMatrixExp n N - 1` is `n`-nilpotent. -/
theorem nilpotentMatrixExp_sub_one_pow_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) :
    (nilpotentMatrixExp n N - 1) ^ n = 0 := by
  rw [nilpotentMatrixExp_sub_one_eq hN]
  refine evalSeries_nilpotent hN ?_
  rw [map_sub, PowerSeries.constantCoeff_exp, map_one, sub_self]

private theorem conj_pow_nonsing_inv {K : Type*} [Field K] {n : ℕ}
    {P A : Matrix (Fin n) (Fin n) K} (hP : IsUnit P.det) (k : ℕ) :
    P * A ^ k * P⁻¹ = (P * A * P⁻¹) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, Matrix.mul_nonsing_inv _ hP]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    symm
    calc (P * A ^ m * P⁻¹) * (P * A * P⁻¹)
        = P * A ^ m * (P⁻¹ * P) * A * P⁻¹ := by simp only [mul_assoc]
      _ = P * (A ^ m * A) * P⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hP, mul_one]
            simp only [mul_assoc]

/-- Conjugation equivariance of the truncated matrix logarithm under invertible matrices. -/
theorem conj_nilpotentMatrixLog {K : Type*} [Field K] {n : ℕ}
    {P u : Matrix (Fin n) (Fin n) K} (hP : IsUnit P.det) :
    P * nilpotentMatrixLog n u * P⁻¹ = nilpotentMatrixLog n (P * u * P⁻¹) := by
  unfold nilpotentMatrixLog
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    conj_pow_nonsing_inv hP k, mul_sub, sub_mul, mul_one, Matrix.mul_nonsing_inv _ hP]

/-- Conjugation equivariance of the truncated matrix exponential under invertible matrices. -/
theorem conj_nilpotentMatrixExp {K : Type*} [Field K] {n : ℕ}
    {P N : Matrix (Fin n) (Fin n) K} (hP : IsUnit P.det) :
    P * nilpotentMatrixExp n N * P⁻¹ = nilpotentMatrixExp n (P * N * P⁻¹) := by
  unfold nilpotentMatrixExp
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, conj_pow_nonsing_inv hP k]

/-- Power-scaling law `log(u ^ m) = m • log(u)` for unipotent matrices. -/
theorem nilpotentMatrixLog_pow {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {u : Matrix (Fin n) (Fin n) K} (hu : (u - 1) ^ n = 0) (m : ℕ) :
    nilpotentMatrixLog n (u ^ m) = (m : K) • nilpotentMatrixLog n u := by
  set x : Matrix (Fin n) (Fin n) K := u - 1
  set gm : PowerSeries K := ((1 : PowerSeries K) + PowerSeries.X) ^ m - 1
  have hgm0 : PowerSeries.constantCoeff gm = 0 := by simp [gm]
  have hum : u ^ m - 1 = evalSeries n x gm := by
    have hmap : evalSeriesAlgHom K hu gm = (1 + x) ^ m - 1 := by
      simp only [gm, map_sub, map_pow, map_add, map_one]
      change (1 + evalSeries n x (PowerSeries.X : PowerSeries K)) ^ m - 1 = (1 + x) ^ m - 1
      rw [evalSeries_X hu]
    rw [show u = 1 + x by simp [x], ← hmap]
    rfl
  rw [nilpotentMatrixLog_eq_evalSeries, hum, ← evalSeries_subst hu hgm0 (PowerSeries.log K),
    subst_log_pow m, nilpotentMatrixLog_eq_evalSeries]
  exact map_smul (evalSeriesAlgHom K hu) (m : K) (PowerSeries.log K)

/-- Natural-number scalar-power law `exp(m • N) = exp(N) ^ m` for nilpotent matrices. -/
theorem nilpotentMatrixExp_natCast_smul {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) (m : ℕ) :
    nilpotentMatrixExp n ((m : K) • N) = (nilpotentMatrixExp n N) ^ m := by
  have hpow : evalSeries n N ((PowerSeries.exp K) ^ m) = (nilpotentMatrixExp n N) ^ m := by
    rw [nilpotentMatrixExp_eq_evalSeries]
    exact map_pow (evalSeriesAlgHom K hN) (PowerSeries.exp K) m
  rw [← hpow, PowerSeries.exp_pow_eq_rescale_exp m, nilpotentMatrixExp_eq_evalSeries]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [PowerSeries.coeff_rescale, smul_pow, smul_smul, mul_comm ((m : K) ^ k)]

/-- Exponential-of-logarithm inverse identity on unipotent matrices. -/
theorem nilpotentMatrixExp_nilpotentMatrixLog {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {u : Matrix (Fin n) (Fin n) K} (hu : (u - 1) ^ n = 0) :
    nilpotentMatrixExp n (nilpotentMatrixLog n u) = u := by
  rw [nilpotentMatrixLog_eq_evalSeries, nilpotentMatrixExp_eq_evalSeries,
    ← evalSeries_subst hu PowerSeries.constantCoeff_log (PowerSeries.exp K),
    PowerSeries.subst_exp_log K]
  change evalSeriesAlgHom K hu ((1 : PowerSeries K) + PowerSeries.X) = u
  rw [map_add, map_one]
  change 1 + evalSeries n (u - 1) (PowerSeries.X : PowerSeries K) = u
  rw [evalSeries_X hu, add_sub_cancel]

/-- Logarithm-of-exponential inverse identity on nilpotent matrices. -/
theorem nilpotentMatrixLog_nilpotentMatrixExp {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) :
    nilpotentMatrixLog n (nilpotentMatrixExp n N) = N := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.exp K - (1 : PowerSeries K)) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_exp, map_one, sub_self]
  rw [nilpotentMatrixLog_eq_evalSeries, nilpotentMatrixExp_sub_one_eq hN,
    ← evalSeries_subst hN hconst (PowerSeries.log K), PowerSeries.subst_log_exp_sub_one K,
    evalSeries_X hN]

end NilpotentMatrixCalculus

section MonodromyCorrespondence

/-- Concrete matrix tuple representing a tame local Galois action. -/
@[scoped ext]
structure TameMonodromyInput (K : Type*) [Field K] (n : ℕ) where
  /-- Residue cardinality of the nonarchimedean local base field. -/
  primeNorm : ℕ
  /-- Prime characteristic of the coefficient residue field on the Galois side. -/
  ellPrime : ℕ
  /-- Arithmetic Frobenius lift acting on the representation space. -/
  frobMatrix : Matrix (Fin n) (Fin n) K
  /-- Generator of tame inertia acting unipotently on the representation space. -/
  tameUnipotent : Matrix (Fin n) (Fin n) K
  /-- Idempotent projector onto the inertia-fixed subspace. -/
  inertiaProj : Matrix (Fin n) (Fin n) K

/-- Concrete matrix tuple representing a Weil-Deligne representation with invariant projector. -/
@[scoped ext]
structure WeilDelignePair (K : Type*) [Field K] (n : ℕ) where
  /-- Residue cardinality of the nonarchimedean local base field. -/
  primeNorm : ℕ
  /-- Auxiliary prime distinct from the residue characteristic. -/
  ellPrime : ℕ
  /-- Invertible Frobenius operator acting on the representation space. -/
  frobSemisimple : Matrix (Fin n) (Fin n) K
  /-- Nilpotent monodromy operator acting on the representation space. -/
  monodromyOp : Matrix (Fin n) (Fin n) K
  /-- Idempotent projector onto the monodromy-invariant subspace. -/
  invariantProj : Matrix (Fin n) (Fin n) K

/-- Arithmetic admissibility of the residue norm `q ≥ 2` and coprime prime `ℓ`. -/
def TameArithmeticAdmissible (q ℓ : ℕ) : Prop := 2 ≤ q ∧ Nat.Prime ℓ ∧ Nat.Coprime ℓ q

/-- Simp characterization of arithmetic parameter admissibility. -/
@[scoped simp]
theorem tameArithmeticAdmissible_iff (q ℓ : ℕ) :
    TameArithmeticAdmissible q ℓ ↔ 2 ≤ q ∧ Nat.Prime ℓ ∧ Nat.Coprime ℓ q := Iff.rfl

/-- Matrix invertibility, unipotency, and tame Frobenius-inertia relation. -/
def IsTameCompatible {K : Type*} [Field K] {n : ℕ} (I : TameMonodromyInput K n) : Prop :=
  IsUnit I.frobMatrix.det ∧ (I.tameUnipotent - 1) ^ n = 0 ∧
    I.frobMatrix⁻¹ * I.tameUnipotent * I.frobMatrix = I.tameUnipotent ^ I.primeNorm

/-- Simp characterization of tame Frobenius-inertia compatibility. -/
@[scoped simp]
theorem isTameCompatible_iff {K : Type*} [Field K] {n : ℕ} (I : TameMonodromyInput K n) :
    IsTameCompatible I ↔ IsUnit I.frobMatrix.det ∧ (I.tameUnipotent - 1) ^ n = 0 ∧
      I.frobMatrix⁻¹ * I.tameUnipotent * I.frobMatrix = I.tameUnipotent ^ I.primeNorm := Iff.rfl

/-- Idempotence, unipotent invariance, and Frobenius commutation for an inertia projector. -/
def IsInertiaProjector {K : Type*} [Field K] {n : ℕ} (u P Φ : Matrix (Fin n) (Fin n) K) : Prop :=
  P ^ 2 = P ∧ u * P = P ∧ Φ * P = P * Φ

/-- Simp characterization of an inertia-fixed projector. -/
@[scoped simp]
theorem isInertiaProjector_iff {K : Type*} [Field K] {n : ℕ} (u P Φ : Matrix (Fin n) (Fin n) K) :
    IsInertiaProjector u P Φ ↔ P ^ 2 = P ∧ u * P = P ∧ Φ * P = P * Φ := Iff.rfl

/-- Full admissibility predicate for a tame monodromy input tuple. -/
def IsTameAdmissible {K : Type*} [Field K] {n : ℕ} (I : TameMonodromyInput K n) : Prop :=
  2 ≤ n ∧ TameArithmeticAdmissible I.primeNorm I.ellPrime ∧
    IsTameCompatible I ∧ IsInertiaProjector I.tameUnipotent I.inertiaProj I.frobMatrix

/-- Simp characterization of tame monodromy admissibility. -/
@[scoped simp]
theorem isTameAdmissible_iff {K : Type*} [Field K] {n : ℕ} (I : TameMonodromyInput K n) :
    IsTameAdmissible I ↔ 2 ≤ n ∧ TameArithmeticAdmissible I.primeNorm I.ellPrime ∧
      IsTameCompatible I ∧ IsInertiaProjector I.tameUnipotent I.inertiaProj I.frobMatrix := Iff.rfl

/-- Matrix invertibility, nilpotency, and Weil-Deligne Frobenius-monodromy commutation law. -/
def IsMonodromyCompatible {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) : Prop :=
  IsUnit W.frobSemisimple.det ∧ W.monodromyOp ^ n = 0 ∧
    W.frobSemisimple * W.monodromyOp * W.frobSemisimple⁻¹ = (W.primeNorm : K)⁻¹ • W.monodromyOp

/-- Simp characterization of Weil-Deligne Frobenius-monodromy compatibility. -/
@[scoped simp]
theorem isMonodromyCompatible_iff {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) :
    IsMonodromyCompatible W ↔ IsUnit W.frobSemisimple.det ∧ W.monodromyOp ^ n = 0 ∧
      W.frobSemisimple * W.monodromyOp * W.frobSemisimple⁻¹ =
        (W.primeNorm : K)⁻¹ • W.monodromyOp := Iff.rfl

/-- Idempotence, monodromy annihilation, and Frobenius commutation for an invariant projector. -/
def IsMonodromyProjector {K : Type*} [Field K] {n : ℕ}
    (N P Φ : Matrix (Fin n) (Fin n) K) : Prop := P ^ 2 = P ∧ N * P = 0 ∧ Φ * P = P * Φ

/-- Simp characterization of a monodromy-invariant projector. -/
@[scoped simp]
theorem isMonodromyProjector_iff {K : Type*} [Field K] {n : ℕ}
    (N P Φ : Matrix (Fin n) (Fin n) K) :
    IsMonodromyProjector N P Φ ↔ P ^ 2 = P ∧ N * P = 0 ∧ Φ * P = P * Φ := Iff.rfl

/-- Full admissibility predicate for a Weil-Deligne matrix pair. -/
def IsWeilDeligneAdmissible {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) : Prop :=
  2 ≤ n ∧ TameArithmeticAdmissible W.primeNorm W.ellPrime ∧
    IsMonodromyCompatible W ∧ IsMonodromyProjector W.monodromyOp W.invariantProj W.frobSemisimple

/-- Simp characterization of Weil-Deligne pair admissibility. -/
@[scoped simp]
theorem isWeilDeligneAdmissible_iff {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) :
    IsWeilDeligneAdmissible W ↔ 2 ≤ n ∧ TameArithmeticAdmissible W.primeNorm W.ellPrime ∧
      IsMonodromyCompatible W ∧
      IsMonodromyProjector W.monodromyOp W.invariantProj W.frobSemisimple := Iff.rfl

/-- Equivalent forward conjugation form `Φ * u ^ q * Φ⁻¹ = u` of the tame inertia relation. -/
theorem frob_conj_tameUnipotent_pow {K : Type*} [Field K] {n : ℕ}
    {I : TameMonodromyInput K n} (hI : IsTameAdmissible I) :
    I.frobMatrix * (I.tameUnipotent ^ I.primeNorm) * I.frobMatrix⁻¹ = I.tameUnipotent := by
  rcases hI with ⟨_, _, ⟨hdet, _, htame⟩, _⟩
  rw [← htame]
  calc I.frobMatrix * (I.frobMatrix⁻¹ * I.tameUnipotent * I.frobMatrix) * I.frobMatrix⁻¹
      = (I.frobMatrix * I.frobMatrix⁻¹) * I.tameUnipotent *
          (I.frobMatrix * I.frobMatrix⁻¹) := by simp only [mul_assoc]
    _ = I.tameUnipotent := by rw [Matrix.mul_nonsing_inv _ hdet, one_mul, mul_one]

/-- Grothendieck's monodromy functor sending a tame monodromy input to its Weil-Deligne pair. -/
noncomputable def toWeilDelignePair {K : Type*} [Field K] {n : ℕ}
    (I : TameMonodromyInput K n) : WeilDelignePair K n :=
  { primeNorm := I.primeNorm, ellPrime := I.ellPrime, frobSemisimple := I.frobMatrix,
    monodromyOp := nilpotentMatrixLog n I.tameUnipotent, invariantProj := I.inertiaProj }

/-- Inverse reconstruction functor sending a Weil-Deligne pair to its tame monodromy input. -/
noncomputable def toTameMonodromyInput {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) : TameMonodromyInput K n :=
  { primeNorm := W.primeNorm, ellPrime := W.ellPrime, frobMatrix := W.frobSemisimple,
    tameUnipotent := nilpotentMatrixExp n W.monodromyOp, inertiaProj := W.invariantProj }

/-- Simp projection for the monodromy operator of `toWeilDelignePair`. -/
@[scoped simp]
theorem toWeilDelignePair_monodromyOp {K : Type*} [Field K] {n : ℕ}
    (I : TameMonodromyInput K n) :
    (toWeilDelignePair I).monodromyOp = nilpotentMatrixLog n I.tameUnipotent := rfl

/-- Simp projection for the tame unipotent operator of `toTameMonodromyInput`. -/
@[scoped simp]
theorem toTameMonodromyInput_unipotent {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) :
    (toTameMonodromyInput W).tameUnipotent = nilpotentMatrixExp n W.monodromyOp := rfl

private theorem sub_one_pow_mul_proj_zero {K : Type*} [Field K] {n : ℕ}
    {u P : Matrix (Fin n) (Fin n) K} (huP : u * P = P) {k : ℕ} (hk : 1 ≤ k) :
    (u - 1) ^ k * P = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ, mul_assoc, sub_mul, one_mul, huP, sub_self, mul_zero]

private theorem pow_mul_proj_zero {K : Type*} [Field K] {n : ℕ}
    {N P : Matrix (Fin n) (Fin n) K} (hNP : N * P = 0) {k : ℕ} (hk : 1 ≤ k) :
    N ^ k * P = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ, mul_assoc, hNP, mul_zero]

/-- Tate's Theorem 4.2.1 (forward direction): Grothendieck's monodromy functor maps every
admissible tame monodromy input to an admissible Weil-Deligne pair. -/
theorem isWeilDeligneAdmissible_toWeilDeligne {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {I : TameMonodromyInput K n} (hI : IsTameAdmissible I) :
    IsWeilDeligneAdmissible (toWeilDelignePair I) := by
  have hconj := frob_conj_tameUnipotent_pow hI
  rcases hI with ⟨hn, harith, ⟨hdet, hu, _⟩, ⟨hPsq, huP, hΦP⟩⟩
  have hqpos : 0 < I.primeNorm := lt_of_lt_of_le (by norm_num) harith.1
  have hqne : (I.primeNorm : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hqpos)
  refine ⟨hn, harith, ⟨hdet, pow_nilpotentMatrixLog_eq_zero hu, ?_⟩, ⟨hPsq, ?_, hΦP⟩⟩
  · have hscale : (I.primeNorm : K) •
        (I.frobMatrix * nilpotentMatrixLog n I.tameUnipotent * I.frobMatrix⁻¹) =
        nilpotentMatrixLog n I.tameUnipotent := by
      rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← nilpotentMatrixLog_pow hu,
        conj_nilpotentMatrixLog hdet, hconj]
    change I.frobMatrix * nilpotentMatrixLog n I.tameUnipotent * I.frobMatrix⁻¹ =
      (I.primeNorm : K)⁻¹ • nilpotentMatrixLog n I.tameUnipotent
    rw [← inv_smul_smul₀ hqne (I.frobMatrix * nilpotentMatrixLog n I.tameUnipotent *
      I.frobMatrix⁻¹), hscale]
  · change nilpotentMatrixLog n I.tameUnipotent * I.inertiaProj = 0
    unfold nilpotentMatrixLog
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero (fun k hk ↦ ?_)
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      sub_one_pow_mul_proj_zero huP (Finset.mem_Ico.mp hk).1, smul_zero, smul_zero]

/-- Tate's Theorem 4.2.1 (inverse direction): the exponential reconstruction functor maps every
admissible Weil-Deligne pair to an admissible tame monodromy input. -/
theorem isTameAdmissible_toTameMonodromyInput {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W) :
    IsTameAdmissible (toTameMonodromyInput W) := by
  rcases hW with ⟨hn, harith, ⟨hdet, hN, hWD⟩, ⟨hPsq, hNP, hΦP⟩⟩
  have hqpos : 0 < W.primeNorm := lt_of_lt_of_le (by norm_num) harith.1
  have hqne : (W.primeNorm : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hqpos)
  have hdetInv : IsUnit W.frobSemisimple⁻¹.det := Matrix.isUnit_nonsing_inv_det_iff.mpr hdet
  refine ⟨hn, harith, ⟨hdet, nilpotentMatrixExp_sub_one_pow_zero hN, ?_⟩, ⟨hPsq, ?_, hΦP⟩⟩
  · have hNeq : W.monodromyOp =
        (W.primeNorm : K)⁻¹ • (W.frobSemisimple⁻¹ * W.monodromyOp * W.frobSemisimple) := by
      calc W.monodromyOp = (W.frobSemisimple⁻¹ * W.frobSemisimple) * W.monodromyOp *
              (W.frobSemisimple⁻¹ * W.frobSemisimple) := by
            rw [Matrix.nonsing_inv_mul _ hdet, one_mul, mul_one]
        _ = W.frobSemisimple⁻¹ * (W.frobSemisimple * W.monodromyOp * W.frobSemisimple⁻¹) *
              W.frobSemisimple := by simp only [mul_assoc]
        _ = (W.primeNorm : K)⁻¹ • (W.frobSemisimple⁻¹ * W.monodromyOp * W.frobSemisimple) := by
              rw [hWD, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hinvConj : W.frobSemisimple⁻¹ * W.monodromyOp * W.frobSemisimple =
        (W.primeNorm : K) • W.monodromyOp := by
      rw [← smul_inv_smul₀ hqne (W.frobSemisimple⁻¹ * W.monodromyOp * W.frobSemisimple), ← hNeq]
    have hexpConj := conj_nilpotentMatrixExp (N := W.monodromyOp) hdetInv
    rw [Matrix.nonsing_inv_nonsing_inv W.frobSemisimple hdet] at hexpConj
    change W.frobSemisimple⁻¹ * nilpotentMatrixExp n W.monodromyOp * W.frobSemisimple =
      (nilpotentMatrixExp n W.monodromyOp) ^ W.primeNorm
    rw [hexpConj, hinvConj, nilpotentMatrixExp_natCast_smul hN W.primeNorm]
  · change nilpotentMatrixExp n W.monodromyOp * W.invariantProj = W.invariantProj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by norm_num : 1 ≤ 2) hn)
    unfold nilpotentMatrixExp
    rw [Finset.sum_range_succ', add_mul]
    have htail : (∑ k ∈ Finset.range m,
        (Nat.factorial (k + 1) : K)⁻¹ • W.monodromyOp ^ (k + 1)) * W.invariantProj = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero (fun k _ ↦ ?_)
      rw [Algebra.smul_mul_assoc, pow_mul_proj_zero hNP (Nat.succ_pos k), smul_zero]
    rw [htail, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, one_mul]

/-- Left-inverse round-trip identity on unipotent tame monodromy inputs. -/
theorem toTameMonodromyInput_toWeilDeligne {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {I : TameMonodromyInput K n} (hu : (I.tameUnipotent - 1) ^ n = 0) :
    toTameMonodromyInput (toWeilDelignePair I) = I :=
  TameMonodromyInput.ext rfl rfl rfl (nilpotentMatrixExp_nilpotentMatrixLog hu) rfl

/-- Right-inverse round-trip identity on nilpotent Weil-Deligne pairs. -/
theorem toWeilDelignePair_toTameMonodromy {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDelignePair K n} (hN : W.monodromyOp ^ n = 0) :
    toWeilDelignePair (toTameMonodromyInput W) = W :=
  WeilDelignePair.ext rfl rfl rfl (nilpotentMatrixLog_nilpotentMatrixExp hN) rfl

/-- Complete equivalence characterization of admissible tame monodromy inputs. -/
theorem isTameAdmissible_iff_weilDeligne {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (I : TameMonodromyInput K n) :
    IsTameAdmissible I ↔ IsWeilDeligneAdmissible (toWeilDelignePair I) ∧
      toTameMonodromyInput (toWeilDelignePair I) = I := by
  constructor
  · exact fun hI ↦ ⟨isWeilDeligneAdmissible_toWeilDeligne hI,
      toTameMonodromyInput_toWeilDeligne hI.2.2.1.2.1⟩
  · rintro ⟨hW, hret⟩
    rw [← hret]
    exact isTameAdmissible_toTameMonodromyInput hW

end MonodromyCorrespondence

section SpectralTwistDuality

/-- Non-inverted commutation form `Φ * N = q⁻¹ • (N * Φ)` for an admissible Weil-Deligne pair. -/
theorem frobSemisimple_mul_monodromyOp {K : Type*} [Field K] {n : ℕ}
    {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W) :
    W.frobSemisimple * W.monodromyOp =
      (W.primeNorm : K)⁻¹ • (W.monodromyOp * W.frobSemisimple) := by
  rcases hW with ⟨_, _, ⟨hdet, _, hWD⟩, _⟩
  calc W.frobSemisimple * W.monodromyOp
      = (W.frobSemisimple * W.monodromyOp * W.frobSemisimple⁻¹) * W.frobSemisimple := by
        symm
        rw [mul_assoc, Matrix.nonsing_inv_mul _ hdet, mul_one]
    _ = (W.primeNorm : K)⁻¹ • (W.monodromyOp * W.frobSemisimple) := by
        rw [hWD, Algebra.smul_mul_assoc]

/-- Iterated power conjugation law `Φ * N ^ k * Φ⁻¹ = q⁻ᵏ • N ^ k` for a Weil-Deligne pair. -/
theorem frobSemisimple_conj_monodromyOp_pow {K : Type*} [Field K] {n : ℕ}
    {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W) (k : ℕ) :
    W.frobSemisimple * W.monodromyOp ^ k * W.frobSemisimple⁻¹ =
      ((W.primeNorm : K)⁻¹ ^ k) • W.monodromyOp ^ k := by
  rw [conj_pow_nonsing_inv hW.2.2.1.1 k, hW.2.2.1.2.2, smul_pow]

/-- Trace vanishing of all positive powers of `monodromyOp` from `2 ≤ q` in characteristic zero. -/
theorem trace_monodromyOp_pow_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W) {k : ℕ} (hk : 1 ≤ k) :
    (W.monodromyOp ^ k).trace = 0 := by
  have hconj := frobSemisimple_conj_monodromyOp_pow hW k
  rcases hW with ⟨_, ⟨hq2, _, _⟩, ⟨hdet, _, _⟩, _⟩
  have htrL : (W.frobSemisimple * W.monodromyOp ^ k * W.frobSemisimple⁻¹).trace =
      (W.monodromyOp ^ k).trace := by
    rw [Matrix.trace_mul_comm (W.frobSemisimple * W.monodromyOp ^ k) W.frobSemisimple⁻¹,
      ← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
  have htrR : (W.frobSemisimple * W.monodromyOp ^ k * W.frobSemisimple⁻¹).trace =
      ((W.primeNorm : K)⁻¹ ^ k) * (W.monodromyOp ^ k).trace := by
    rw [hconj, Matrix.trace_smul, smul_eq_mul]
  have hqk_gt : 1 < W.primeNorm ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact lt_of_lt_of_le (by norm_num : 1 < 2)
      (le_trans (by simpa using hq2 : 2 ≤ W.primeNorm ^ 1)
        (Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) hq2) (Nat.succ_pos m)))
  have hqpow_ne : ((W.primeNorm : K) ^ k) ≠ 1 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_ne_one.mpr (ne_of_gt hqk_gt)
  have hinv_ne : ((W.primeNorm : K)⁻¹ ^ k) ≠ 1 := by
    rw [inv_pow]
    exact fun h1 ↦ hqpow_ne (inv_eq_one.mp h1)
  have hzero : ((1 : K) - (W.primeNorm : K)⁻¹ ^ k) * (W.monodromyOp ^ k).trace = 0 := by
    rw [sub_mul, one_mul, ← htrR, htrL, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hinv_ne))

/-- The trace of the monodromy operator of an admissible Weil-Deligne pair vanishes. -/
theorem trace_monodromyOp_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W) :
    W.monodromyOp.trace = 0 := by
  simpa using trace_monodromyOp_pow_eq_zero hW (le_refl 1)

/-- Eigenvector shifting under monodromy: `Φ v = μ v → Φ (N v) = (q⁻¹ * μ) (N v)`. -/
theorem frobSemisimple_mulVec_monodromyOp {K : Type*} [Field K] {n : ℕ}
    {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W) {v : Fin n → K} {μ : K}
    (hv : W.frobSemisimple.mulVec v = μ • v) :
    W.frobSemisimple.mulVec (W.monodromyOp.mulVec v) =
      ((W.primeNorm : K)⁻¹ * μ) • (W.monodromyOp.mulVec v) := by
  rw [Matrix.mulVec_mulVec, frobSemisimple_mul_monodromyOp hW, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, smul_smul]

/-- Operator intertwining law shifting generalized Frobenius eigenspaces from `μ` to `q⁻¹ * μ`. -/
theorem genEigenspace_shift_monodromyOp {K : Type*} [Field K] {n : ℕ}
    {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W) (μ : K) (m : ℕ) :
    ((W.frobSemisimple - ((W.primeNorm : K)⁻¹ * μ) • 1) ^ m) * W.monodromyOp =
      ((W.primeNorm : K)⁻¹ ^ m) • (W.monodromyOp * ((W.frobSemisimple - μ • 1) ^ m)) := by
  have hstep1 : (W.frobSemisimple - ((W.primeNorm : K)⁻¹ * μ) • 1) * W.monodromyOp =
      (W.primeNorm : K)⁻¹ • (W.monodromyOp * (W.frobSemisimple - μ • 1)) := by
    rw [sub_mul, frobSemisimple_mul_monodromyOp hW, Algebra.smul_mul_assoc, one_mul,
      mul_sub, Algebra.mul_smul_comm, mul_one, smul_sub, smul_smul]
  induction m with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul, mul_one, one_smul]
  | succ k ih =>
    rw [pow_succ, mul_assoc, hstep1, Algebra.mul_smul_comm, ← mul_assoc, ih,
      Algebra.smul_mul_assoc, smul_smul, ← pow_succ', mul_assoc, ← pow_succ]

/-- Generalized eigenspace vector shifting: `N` maps `ker((Φ - μ) ^ m)` into
`ker((Φ - q⁻¹ μ) ^ m)`. -/
theorem genEigenspace_mulVec_monodromyOp {K : Type*} [Field K] {n : ℕ}
    {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W) {v : Fin n → K} {μ : K} {m : ℕ}
    (hv : ((W.frobSemisimple - μ • 1) ^ m).mulVec v = 0) :
    ((W.frobSemisimple - ((W.primeNorm : K)⁻¹ * μ) • 1) ^ m).mulVec
      (W.monodromyOp.mulVec v) = 0 := by
  rw [Matrix.mulVec_mulVec, genEigenspace_shift_monodromyOp hW μ m, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]

/-- Change-of-basis conjugation of a Weil-Deligne pair by a matrix `P`. -/
noncomputable def conjWeilDeligne {K : Type*} [Field K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (W : WeilDelignePair K n) : WeilDelignePair K n :=
  { primeNorm := W.primeNorm, ellPrime := W.ellPrime,
    frobSemisimple := P * W.frobSemisimple * P⁻¹,
    monodromyOp := P * W.monodromyOp * P⁻¹,
    invariantProj := P * W.invariantProj * P⁻¹ }

private theorem conj_mul_nonsing_inv {K : Type*} [Field K] {n : ℕ}
    {P A B : Matrix (Fin n) (Fin n) K} (hP : IsUnit P.det) :
    (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := by
  calc (P * A * P⁻¹) * (P * B * P⁻¹)
      = P * A * (P⁻¹ * P) * B * P⁻¹ := by simp only [mul_assoc]
    _ = P * (A * B) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hP, mul_one]
          simp only [mul_assoc]
private theorem nonsing_inv_conj {K : Type*} [Field K] {n : ℕ}
    {P A : Matrix (Fin n) (Fin n) K} (hP : IsUnit P.det) (hA : IsUnit A.det) :
    (P * A * P⁻¹)⁻¹ = P * A⁻¹ * P⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [conj_mul_nonsing_inv hP, Matrix.mul_nonsing_inv _ hA, mul_one, Matrix.mul_nonsing_inv _ hP]

/-- Admissibility of Weil-Deligne pairs is preserved under invertible change of basis. -/
theorem isWeilDeligneAdmissible_conj {K : Type*} [Field K] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) K} (hP : IsUnit P.det) {W : WeilDelignePair K n}
    (hW : IsWeilDeligneAdmissible W) : IsWeilDeligneAdmissible (conjWeilDeligne P W) := by
  rcases hW with ⟨hn, harith, ⟨hdet, hN, hWD⟩, ⟨hPsq, hNP, hΦP⟩⟩
  have hPinv : IsUnit P⁻¹.det := Matrix.isUnit_nonsing_inv_det_iff.mpr hP
  dsimp [IsWeilDeligneAdmissible, IsMonodromyCompatible, IsMonodromyProjector, conjWeilDeligne]
  refine ⟨hn, harith, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hP.mul hdet).mul hPinv
  · rw [← conj_pow_nonsing_inv hP n, hN, mul_zero, zero_mul]
  · rw [nonsing_inv_conj hP hdet, conj_mul_nonsing_inv hP, conj_mul_nonsing_inv hP, hWD,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  · rw [← conj_pow_nonsing_inv hP 2, hPsq]
  · rw [conj_mul_nonsing_inv hP, hNP, mul_zero, zero_mul]
  · rw [conj_mul_nonsing_inv hP, conj_mul_nonsing_inv hP, hΦP]

/-- Unramified scalar character twist of a Weil-Deligne pair scaling Frobenius by `c`. -/
def twistWeilDeligne {K : Type*} [Field K] {n : ℕ} (c : K)
    (W : WeilDelignePair K n) : WeilDelignePair K n :=
  { primeNorm := W.primeNorm, ellPrime := W.ellPrime, frobSemisimple := c • W.frobSemisimple,
    monodromyOp := W.monodromyOp, invariantProj := W.invariantProj }

private theorem nonsing_inv_smul_eq {K : Type*} [Field K] {n : ℕ}
    {c : K} (hc : c ≠ 0) {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A.det) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul]
  exact Matrix.mul_nonsing_inv A hA

/-- Unramified twists by nonzero scalars preserve admissibility of Weil-Deligne pairs. -/
theorem isWeilDeligneAdmissible_twist {K : Type*} [Field K] {n : ℕ}
    {c : K} (hc : c ≠ 0) {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W) :
    IsWeilDeligneAdmissible (twistWeilDeligne c W) := by
  rcases hW with ⟨hn, harith, ⟨hdet, hN, hWD⟩, ⟨hPsq, hNP, hΦP⟩⟩
  dsimp [IsWeilDeligneAdmissible, IsMonodromyCompatible, IsMonodromyProjector, twistWeilDeligne]
  refine ⟨hn, harith, ⟨?_, hN, ?_⟩, ⟨hPsq, hNP, ?_⟩⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact (IsUnit.mk0 c hc).pow n |>.mul hdet
  · rw [nonsing_inv_smul_eq hc hdet, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc, one_smul, hWD]
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hΦP]

/-- Contragredient Weil-Deligne pair acting via `(Φ⁻¹)ᵀ` and `-Nᵀ` with dual projector `Q`. -/
noncomputable def contragredientPair {K : Type*} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) K) (W : WeilDelignePair K n) : WeilDelignePair K n :=
  { primeNorm := W.primeNorm, ellPrime := W.ellPrime, frobSemisimple := W.frobSemisimple⁻¹ᵀ,
    monodromyOp := -W.monodromyOpᵀ, invariantProj := Q }

/-- The contragredient operators `(Φ⁻¹)ᵀ` and `-Nᵀ` satisfy `IsMonodromyCompatible`. -/
theorem isMonodromyCompatible_dual {K : Type*} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) K) {W : WeilDelignePair K n}
    (hW : IsWeilDeligneAdmissible W) : IsMonodromyCompatible (contragredientPair Q W) := by
  rcases hW with ⟨_, _, ⟨hdet, hN, hWD⟩, _⟩
  dsimp [IsMonodromyCompatible, contragredientPair]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det_iff.mpr hdet
  · rw [show (-W.monodromyOpᵀ) = (-1 : K) • W.monodromyOpᵀ by simp, smul_pow,
      ← Matrix.transpose_pow, hN, Matrix.transpose_zero, smul_zero]
  · have hdualInv : (W.frobSemisimple⁻¹ᵀ)⁻¹ = W.frobSemisimpleᵀ := by
      rw [← Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv W.frobSemisimple hdet]
    rw [hdualInv, mul_neg, neg_mul, smul_neg]
    congr 1
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← mul_assoc, hWD, Matrix.transpose_smul]

/-- Admissibility of the contragredient Weil-Deligne pair given an admissible dual projector `Q`. -/
theorem isWeilDeligneAdmissible_dual {K : Type*} [Field K] {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) K} {W : WeilDelignePair K n} (hW : IsWeilDeligneAdmissible W)
    (hQ : IsMonodromyProjector (-W.monodromyOpᵀ) Q W.frobSemisimple⁻¹ᵀ) :
    IsWeilDeligneAdmissible (contragredientPair Q W) :=
  ⟨hW.1, hW.2.1, isMonodromyCompatible_dual Q hW, hQ⟩

end SpectralTwistDuality

section LocalEulerFactors

/-- Inverse local Euler polynomial `det(1 - X · (Φ · P))` of a Weil-Deligne pair over `K`. -/
noncomputable def localInvEulerPoly {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) : Polynomial K :=
  ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
    (Polynomial.X : Polynomial K) •
      (W.frobSemisimple * W.invariantProj).map (Polynomial.C (R := K))).det

/-- Evaluation of `localInvEulerPoly W` at `z : K` equals `det(1 - z • (Φ * P))`. -/
theorem eval_localInvEulerPoly {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) (z : K) :
    (localInvEulerPoly W).eval z = (1 - z • (W.frobSemisimple * W.invariantProj)).det := by
  unfold localInvEulerPoly
  set M : Matrix (Fin n) (Fin n) (Polynomial K) :=
    (1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
      (Polynomial.X : Polynomial K) •
        (W.frobSemisimple * W.invariantProj).map (Polynomial.C (R := K))
  have hdet : M.det.eval z = (M.map fun p ↦ p.eval z).det := (Polynomial.evalRingHom z).map_det M
  rw [hdet]
  congr 1
  ext i j
  dsimp [M]
  suffices (W.frobSemisimple * W.invariantProj) i j * z =
      z * (W.frobSemisimple * W.invariantProj) i j by
    rcases eq_or_ne i j with rfl | hij
    · simp [this]
    · simp [Matrix.one_apply_ne hij, this]
  exact mul_comm _ z

/-- The inverse local Euler polynomial has constant evaluation `eval 0 = 1`. -/
@[scoped simp]
theorem eval_zero_localInvEulerPoly {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) : (localInvEulerPoly W).eval 0 = 1 := by
  rw [eval_localInvEulerPoly, zero_smul, sub_zero, Matrix.det_one]

/-- Degree bound: `localInvEulerPoly W` has degree at most the representation rank `n`. -/
theorem natDegree_localInvEulerPoly_le {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) : (localInvEulerPoly W).natDegree ≤ n := by
  unfold localInvEulerPoly
  set B : Matrix (Fin n) (Fin n) (Polynomial K) :=
    (1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
      (Polynomial.X : Polynomial K) •
        (W.frobSemisimple * W.invariantProj).map (Polynomial.C (R := K))
  have hentry : ∀ i j : Fin n, (B i j).natDegree ≤ 1 := by
    intro i j
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [Matrix.one_apply_ne hij]
    · rw [Matrix.smul_apply, smul_eq_mul]
      refine le_trans (Polynomial.natDegree_mul_le (p := Polynomial.X)
        (q := Polynomial.C ((W.frobSemisimple * W.invariantProj) i j))) ?_
      rw [Polynomial.natDegree_C, add_zero]
      exact Polynomial.natDegree_X_le
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun σ _ ↦ ?_)
  have hprod : (∏ i : Fin n, B (σ i) i).natDegree ≤ n := by
    calc (∏ i : Fin n, B (σ i) i).natDegree
        ≤ ∑ i : Fin n, (B (σ i) i).natDegree :=
          Polynomial.natDegree_prod_le Finset.univ (fun i ↦ B (σ i) i)
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ ↦ hentry (σ i) i)
      _ = n := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rw [hσ, one_smul]
    exact hprod
  · rw [hσ, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
    exact hprod

/-- Unramified specialization: when `invariantProj = 1`, `localInvEulerPoly` equals
`det(1 - X · Φ)`. -/
theorem localInvEulerPoly_unramified {K : Type*} [Field K] {n : ℕ}
    (W : WeilDelignePair K n) (hunram : W.invariantProj = 1) :
    localInvEulerPoly W =
      ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • W.frobSemisimple.map (Polynomial.C (R := K))).det := by
  unfold localInvEulerPoly
  rw [hunram, mul_one]

/-- Similarity invariance: `localInvEulerPoly` is invariant under invertible basis conjugation. -/
theorem localInvEulerPoly_conj {K : Type*} [Field K] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) K} (hP : IsUnit P.det) (W : WeilDelignePair K n) :
    localInvEulerPoly (conjWeilDeligne P W) = localInvEulerPoly W := by
  unfold localInvEulerPoly conjWeilDeligne
  dsimp only
  rw [conj_mul_nonsing_inv hP]
  set Q : Matrix (Fin n) (Fin n) (Polynomial K) := P.map (Polynomial.C (R := K))
  set Qinv : Matrix (Fin n) (Fin n) (Polynomial K) := P⁻¹.map (Polynomial.C (R := K))
  have hQQinv : Q * Qinv = 1 := by
    dsimp [Q, Qinv]
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hP]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Matrix.one_apply_ne hij]
  have hdetQ : Q.det * Qinv.det = 1 := by rw [← Matrix.det_mul, hQQinv, Matrix.det_one]
  set M0 : Matrix (Fin n) (Fin n) (Polynomial K) :=
    (W.frobSemisimple * W.invariantProj).map (Polynomial.C (R := K))
  have hconjPoly :
      (1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
          (Polynomial.X : Polynomial K) •
            (P * (W.frobSemisimple * W.invariantProj) * P⁻¹).map (Polynomial.C (R := K)) =
        Q * ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) - (Polynomial.X : Polynomial K) • M0) *
          Qinv := by
    rw [mul_sub, sub_mul, mul_one, hQQinv, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    congr 2
    dsimp [Q, Qinv, M0]
    rw [← Matrix.map_mul, ← Matrix.map_mul]
  rw [hconjPoly, Matrix.det_mul, Matrix.det_mul]
  calc Q.det * ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • M0).det * Qinv.det
      = (Q.det * Qinv.det) * ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
          (Polynomial.X : Polynomial K) • M0).det := by ring
    _ = ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
          (Polynomial.X : Polynomial K) • M0).det := by rw [hdetQ, one_mul]

/-- Complex analytic inverse local Euler factor `det(1 - q^{-s} (Φ · P))`. -/
noncomputable def localComplexInvEuler {n : ℕ} (W : WeilDelignePair ℂ n) (s : ℂ) : ℂ :=
  (1 - ((W.primeNorm : ℂ) ^ (-s)) • (W.frobSemisimple * W.invariantProj)).det

/-- Complex analytic local Euler factor `L_w(W, s) = (det(1 - q^{-s} (Φ · P)))⁻¹`. -/
noncomputable def localComplexEuler {n : ℕ} (W : WeilDelignePair ℂ n) (s : ℂ) : ℂ :=
  (localComplexInvEuler W s)⁻¹

/-- Evaluation identity relating `localComplexInvEuler` and `localInvEulerPoly` at `q^{-s}`. -/
theorem localComplexInvEuler_eq_eval {n : ℕ} (W : WeilDelignePair ℂ n) (s : ℂ) :
    localComplexInvEuler W s = (localInvEulerPoly W).eval ((W.primeNorm : ℂ) ^ (-s)) :=
  (eval_localInvEulerPoly W ((W.primeNorm : ℂ) ^ (-s))).symm

/-- Nonvanishing of `localComplexInvEuler W s` in the half-plane `log B / log q < Re(s)`. -/
theorem localComplexInvEuler_ne_zero {n : ℕ} {W : WeilDelignePair ℂ n} {s : ℂ} {B : ℝ}
    (hq : 2 ≤ W.primeNorm) (hB : 0 < B)
    (hop : ∀ v : Fin n → ℂ, ‖(W.frobSemisimple * W.invariantProj).mulVec v‖ ≤ B * ‖v‖)
    (hs : Real.log B / Real.log (W.primeNorm : ℝ) < s.re) :
    localComplexInvEuler W s ≠ 0 := by
  set q : ℕ := W.primeNorm
  set z : ℂ := (q : ℂ) ^ (-s)
  set A : Matrix (Fin n) (Fin n) ℂ := W.frobSemisimple * W.invariantProj
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (lt_of_lt_of_le (by norm_num) hq)
  have hlogB : Real.log B < s.re * Real.log (q : ℝ) := (div_lt_iff₀ (Real.log_pos hq1)).mp hs
  have hexp_lt : Real.log (q : ℝ) * (-s.re) < Real.log B⁻¹ := by
    rw [Real.log_inv]
    linarith
  have hznorm : ‖z‖ < B⁻¹ := by
    dsimp [z]
    rw [Complex.norm_natCast_cpow_of_pos hq0 (-s), Complex.neg_re,
      Real.rpow_def_of_pos (lt_trans zero_lt_one hq1)]
    exact lt_of_lt_of_eq (Real.exp_lt_exp.mpr hexp_lt) (Real.exp_log (inv_pos.mpr hB))
  have hcontr : ‖z‖ * B < 1 :=
    lt_of_lt_of_eq (mul_lt_mul_of_pos_right hznorm hB) (inv_mul_cancel₀ (ne_of_gt hB))
  intro hdet0
  obtain ⟨v, hvne, hmul0⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 - z • A)).mpr hdet0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul0
  have hveq : v = z • A.mulVec v := sub_eq_zero.mp hmul0
  have hlt : ‖v‖ < ‖v‖ := by
    calc ‖v‖ = ‖z‖ * ‖A.mulVec v‖ := by rw [← norm_smul, ← hveq]
      _ ≤ (‖z‖ * B) * ‖v‖ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hop v) (norm_nonneg z)
      _ < 1 * ‖v‖ := mul_lt_mul_of_pos_right hcontr (norm_pos_iff.mpr hvne)
      _ = ‖v‖ := one_mul ‖v‖
  exact lt_irrefl ‖v‖ hlt

/-- Above the operator-norm abscissa, `localComplexEuler W s` is nonzero and inverts
`localComplexInvEuler W s`. -/
theorem localComplexEuler_mul_invEuler {n : ℕ} {W : WeilDelignePair ℂ n} {s : ℂ} {B : ℝ}
    (hq : 2 ≤ W.primeNorm) (hB : 0 < B)
    (hop : ∀ v : Fin n → ℂ, ‖(W.frobSemisimple * W.invariantProj).mulVec v‖ ≤ B * ‖v‖)
    (hs : Real.log B / Real.log (W.primeNorm : ℝ) < s.re) :
    localComplexEuler W s * localComplexInvEuler W s = 1 ∧ localComplexEuler W s ≠ 0 := by
  have hne := localComplexInvEuler_ne_zero hq hB hop hs
  exact ⟨inv_mul_cancel₀ hne, inv_ne_zero hne⟩

/-- Parametric rank-two Steinberg Weil-Deligne pair over `ℂ` with eigenvalues `(α, q α)`. -/
noncomputable def steinbergComplexPair (q ℓ : ℕ) (α : ℂ) : WeilDelignePair ℂ 2 :=
  { primeNorm := q, ellPrime := ℓ, frobSemisimple := Matrix.of ![![α, 0], ![0, (q : ℂ) * α]],
    monodromyOp := Matrix.of ![![0, 1], ![0, 0]],
    invariantProj := Matrix.of ![![1, 0], ![0, 0]] }

private theorem matrix_ext_pair {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (haa : A 0 0 = B 0 0) (hab : A 0 1 = B 0 1)
    (hba : A 1 0 = B 1 0) (hbb : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals assumption
private theorem simp_matrix_pair {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (haa : A 0 0 = B 0 0 := by simp [steinbergComplexPair, sq, Matrix.mul_apply, Fin.sum_univ_two])
    (hab : A 0 1 = B 0 1 := by simp [steinbergComplexPair, sq, Matrix.mul_apply, Fin.sum_univ_two])
    (hba : A 1 0 = B 1 0 := by simp [steinbergComplexPair, sq, Matrix.mul_apply, Fin.sum_univ_two])
    (hbb : A 1 1 = B 1 1 := by
      simp [steinbergComplexPair, sq, Matrix.mul_apply, Fin.sum_univ_two]) :
    A = B := matrix_ext_pair haa hab hba hbb

/-- Every complex Steinberg pair with admissible `(q, ℓ)` and `α ≠ 0` is Weil-Deligne admissible. -/
theorem isWeilDeligneAdmissible_steinberg {q ℓ : ℕ} {α : ℂ}
    (harith : TameArithmeticAdmissible q ℓ) (hα : α ≠ 0) :
    IsWeilDeligneAdmissible (steinbergComplexPair q ℓ α) := by
  have hqpos : 0 < q := lt_of_lt_of_le (by norm_num) harith.1
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hqpos)
  have hqα : (q : ℂ) * α ≠ 0 := mul_ne_zero hqne hα
  refine ⟨le_refl 2, harith, ⟨?_, simp_matrix_pair, ?_⟩,
    ⟨simp_matrix_pair, simp_matrix_pair, simp_matrix_pair⟩⟩
  · change IsUnit (Matrix.of ![![α, 0], ![0, (q : ℂ) * α]]).det
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact IsUnit.mk0 _ (mul_ne_zero hα hqα)
  · have hinv : (Matrix.of ![![α, 0], ![0, (q : ℂ) * α]])⁻¹ =
        Matrix.of ![![α⁻¹, 0], ![0, ((q : ℂ) * α)⁻¹]] :=
      Matrix.inv_eq_right_inv (simp_matrix_pair
        (haa := by simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hα])
        (hbb := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
          field_simp [hα, hqne]))
    change Matrix.of ![![α, 0], ![0, (q : ℂ) * α]] * Matrix.of ![![0, 1], ![0, 0]] *
        (Matrix.of ![![α, 0], ![0, (q : ℂ) * α]])⁻¹ = (q : ℂ)⁻¹ • Matrix.of ![![0, 1], ![0, 0]]
    rw [hinv]
    refine simp_matrix_pair (hab := ?_)
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hα, hqne]

/-- On a rank-two Steinberg block, `monodromyOp ≠ 0` reduces `localInvEulerPoly` to `1 - α X`. -/
theorem localInvEulerPoly_steinberg (q ℓ : ℕ) (α : ℂ) :
    localInvEulerPoly (steinbergComplexPair q ℓ α) = 1 - Polynomial.C α * Polynomial.X := by
  unfold localInvEulerPoly steinbergComplexPair
  dsimp only
  have hprod : Matrix.of ![![α, 0], ![0, (q : ℂ) * α]] * Matrix.of ![![(1 : ℂ), 0], ![0, 0]] =
      Matrix.of ![![α, 0], ![0, 0]] := simp_matrix_pair
  rw [hprod, Matrix.det_fin_two]
  have h01 : (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  simp [h01, h10]

/-- Complex inverse local Euler factor of the rank-two Steinberg block: `1 - α q^{-s}`. -/
theorem localComplexInvEuler_steinberg (q ℓ : ℕ) (α s : ℂ) :
    localComplexInvEuler (steinbergComplexPair q ℓ α) s = 1 - α * (q : ℂ) ^ (-s) := by
  rw [localComplexInvEuler_eq_eval, localInvEulerPoly_steinberg]
  dsimp [steinbergComplexPair]
  simp

/-- Exact Steinberg local Euler factor `(1 - α q^{-s})⁻¹` on the rank-two Steinberg block. -/
theorem localComplexEuler_steinberg (q ℓ : ℕ) (α s : ℂ) :
    localComplexEuler (steinbergComplexPair q ℓ α) s = (1 - α * (q : ℂ) ^ (-s))⁻¹ := by
  rw [localComplexEuler, localComplexInvEuler_steinberg]

/-- Operator-norm bound `‖(Φ · P) v‖ ≤ ‖α‖ · ‖v‖` on the rank-two Steinberg block, supplying the
spectral hypothesis for `localComplexInvEuler_ne_zero` and `localComplexEuler_mul_invEuler`. -/
theorem norm_steinberg_mulVec_le (q ℓ : ℕ) (α : ℂ) (v : Fin 2 → ℂ) :
    ‖((steinbergComplexPair q ℓ α).frobSemisimple *
      (steinbergComplexPair q ℓ α).invariantProj).mulVec v‖ ≤ ‖α‖ * ‖v‖ := by
  have hprod : (steinbergComplexPair q ℓ α).frobSemisimple *
      (steinbergComplexPair q ℓ α).invariantProj = Matrix.of ![![α, 0], ![0, 0]] :=
    simp_matrix_pair
  rw [hprod, pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg α) (norm_nonneg v))]
  intro i
  fin_cases i
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Matrix.cons_mulVec,
      Matrix.cons_dotProduct, zero_mul, Matrix.dotProduct_of_isEmpty, add_zero,
      Matrix.empty_mulVec, Matrix.cons_val_zero, Complex.norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v 0) (norm_nonneg α)
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, Matrix.cons_mulVec,
      Matrix.cons_dotProduct, zero_mul, Matrix.dotProduct_of_isEmpty, add_zero,
      Matrix.empty_mulVec, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero]
    exact mul_nonneg (norm_nonneg α) (norm_nonneg v)

end LocalEulerFactors

section GroundProducers

/-- First closed rank-two tame monodromy producer: Steinberg unipotent block at `q = 3, ℓ = 5`. -/
def steinbergTameTwo : TameMonodromyInput ℚ 2 :=
  { primeNorm := 3, ellPrime := 5, frobMatrix := Matrix.of ![![(1 : ℚ), 0], ![0, 3]],
    tameUnipotent := Matrix.of ![![(1 : ℚ), 1], ![0, 1]],
    inertiaProj := Matrix.of ![![(1 : ℚ), 0], ![0, 0]] }

/-- Second closed rank-two tame monodromy producer: twisted Steinberg block at `q = 7, ℓ = 11`. -/
def twistedTameTwo : TameMonodromyInput ℚ 2 :=
  { primeNorm := 7, ellPrime := 11, frobMatrix := Matrix.of ![![(14 : ℚ), 0], ![0, 2]],
    tameUnipotent := Matrix.of ![![(1 : ℚ), 0], ![2, 1]],
    inertiaProj := Matrix.of ![![(0 : ℚ), 0], ![0, 1]] }

/-- First closed rank-two Weil-Deligne producer: Steinberg nilpotent pair at `q = 3, ℓ = 5`. -/
def steinbergPairTwo : WeilDelignePair ℚ 2 :=
  { primeNorm := 3, ellPrime := 5, frobSemisimple := Matrix.of ![![(1 : ℚ), 0], ![0, 3]],
    monodromyOp := Matrix.of ![![(0 : ℚ), 1], ![0, 0]],
    invariantProj := Matrix.of ![![(1 : ℚ), 0], ![0, 0]] }

/-- Second closed rank-two Weil-Deligne producer: twisted Steinberg pair at `q = 7, ℓ = 11`. -/
def twistedPairTwo : WeilDelignePair ℚ 2 :=
  { primeNorm := 7, ellPrime := 11, frobSemisimple := Matrix.of ![![(14 : ℚ), 0], ![0, 2]],
    monodromyOp := Matrix.of ![![(0 : ℚ), 0], ![2, 0]],
    invariantProj := Matrix.of ![![(0 : ℚ), 0], ![0, 1]] }

/-- First closed rank-three tame monodromy producer: mixed block at `q = 5, ℓ = 7`. -/
def mixedTameThree : TameMonodromyInput ℚ 3 :=
  { primeNorm := 5, ellPrime := 7,
    frobMatrix := Matrix.of ![![(2 : ℚ), 0, 0], ![0, 10, 0], ![0, 0, 3]],
    tameUnipotent := Matrix.of ![![(1 : ℚ), 1, 0], ![0, 1, 0], ![0, 0, 1]],
    inertiaProj := Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 1]] }

/-- Second closed rank-three tame monodromy producer: regular principal block at `q = 3, ℓ = 11`. -/
def principalTameThree : TameMonodromyInput ℚ 3 :=
  { primeNorm := 3, ellPrime := 11,
    frobMatrix := Matrix.of ![![(1 : ℚ), 0, 0], ![0, 3, 0], ![0, 0, 9]],
    tameUnipotent := Matrix.of ![![(1 : ℚ), 2, 2], ![0, 1, 2], ![0, 0, 1]],
    inertiaProj := Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 0]] }

/-- First closed rank-three Weil-Deligne producer: mixed Steinberg-unramified at `q = 5, ℓ = 7`. -/
def mixedPairThree : WeilDelignePair ℚ 3 :=
  { primeNorm := 5, ellPrime := 7,
    frobSemisimple := Matrix.of ![![(2 : ℚ), 0, 0], ![0, 10, 0], ![0, 0, 3]],
    monodromyOp := Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 0], ![0, 0, 0]],
    invariantProj := Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 1]] }

/-- Second closed rank-three Weil-Deligne producer: two-step nilpotent block at `q = 3, ℓ = 11`. -/
def principalPairThree : WeilDelignePair ℚ 3 :=
  { primeNorm := 3, ellPrime := 11,
    frobSemisimple := Matrix.of ![![(1 : ℚ), 0, 0], ![0, 3, 0], ![0, 0, 9]],
    monodromyOp := Matrix.of ![![(0 : ℚ), 2, 0], ![0, 0, 2], ![0, 0, 0]],
    invariantProj := Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 0]] }

/-- Closed complex Steinberg Weil-Deligne ground producer at `q = 3, ℓ = 5, α = 2`. -/
noncomputable def steinbergComplexGround : WeilDelignePair ℂ 2 := steinbergComplexPair 3 5 2

/-- Degenerate `q = 1` Weil-Deligne tuple witnessing sharpness of the strict bound `2 ≤ q`. -/
def unitNormPair : WeilDelignePair ℚ 2 :=
  { primeNorm := 1, ellPrime := 5, frobSemisimple := Matrix.of ![![(2 : ℚ), 0], ![0, 2]],
    monodromyOp := Matrix.of ![![(0 : ℚ), 1], ![0, 0]],
    invariantProj := Matrix.of ![![(1 : ℚ), 0], ![0, 0]] }

/-- Non-nilpotent rank-three diagonal matrix witnessing sharpness of `N ^ n = 0`. -/
def nonNilpotentSample : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![(2 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 0]]

private theorem rat_matrix_pair {A B : Matrix (Fin 2) (Fin 2) ℚ}
    (h : ∀ i j : Fin 2, A i j = B i j := by
      intro i j
      fin_cases i
      all_goals fin_cases j
      all_goals norm_num [steinbergPairTwo, steinbergTameTwo, twistedPairTwo, twistedTameTwo,
        unitNormPair, sq, Matrix.mul_apply, Fin.sum_univ_two]) : A = B := Matrix.ext h
private theorem rat_matrix_triple {A B : Matrix (Fin 3) (Fin 3) ℚ}
    (h : ∀ i j : Fin 3, A i j = B i j := by
      intro i j
      fin_cases i
      all_goals fin_cases j
      all_goals norm_num [mixedPairThree, mixedTameThree, principalPairThree, principalTameThree,
        nonNilpotentSample, sq, Matrix.mul_apply, Fin.sum_univ_three]) : A = B := Matrix.ext h

/-- Ground theorem certifying Weil-Deligne admissibility, non-zero monodromy, and non-scalar
Frobenius for `steinbergPairTwo`. -/
theorem isWeilDeligneAdmissible_steinbergTwo :
    IsWeilDeligneAdmissible steinbergPairTwo ∧
      steinbergPairTwo.monodromyOp ≠ 0 ∧
      ∀ c : ℚ, steinbergPairTwo.frobSemisimple ≠ c • 1 := by
  have hinv : steinbergPairTwo.frobSemisimple⁻¹ = Matrix.of ![![(1 : ℚ), 0], ![0, 1 / 3]] :=
    Matrix.inv_eq_right_inv rat_matrix_pair
  refine ⟨⟨le_refl 2, ⟨by decide, by decide, by decide⟩, ⟨?_, rat_matrix_pair, ?_⟩,
    ⟨rat_matrix_pair, rat_matrix_pair, rat_matrix_pair⟩⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    norm_num [steinbergPairTwo]
  · rw [hinv]
    exact rat_matrix_pair
  · exact fun h0 ↦ absurd (congrFun (congrFun h0 0) 1) (by norm_num [steinbergPairTwo])
  · intro c hsc
    have h00 := congrFun (congrFun hsc 0) 0
    have h11 := congrFun (congrFun hsc 1) 1
    norm_num [steinbergPairTwo] at h00 h11
    linarith

/-- Ground correspondence and admissibility for `steinbergTameTwo` and `steinbergPairTwo`. -/
theorem toTame_steinbergPairTwo_admissible :
    toTameMonodromyInput steinbergPairTwo = steinbergTameTwo ∧
      toWeilDelignePair steinbergTameTwo = steinbergPairTwo ∧
      IsTameAdmissible steinbergTameTwo := by
  have heq : toTameMonodromyInput steinbergPairTwo = steinbergTameTwo := by
    refine TameMonodromyInput.ext rfl rfl rfl ?_ rfl
    change nilpotentMatrixExp 2 steinbergPairTwo.monodromyOp = steinbergTameTwo.tameUnipotent
    unfold nilpotentMatrixExp
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    exact rat_matrix_pair
  have hWD := isWeilDeligneAdmissible_steinbergTwo.1
  have hTame : IsTameAdmissible steinbergTameTwo := by
    rw [← heq]
    exact isTameAdmissible_toTameMonodromyInput hWD
  refine ⟨heq, ?_, hTame⟩
  rw [← heq]
  exact toWeilDelignePair_toTameMonodromy hWD.2.2.1.2.1

/-- Closed ground certification of arithmetic parameter admissibility `(q, ℓ) = (3, 5)`. -/
theorem tameArithmeticAdmissible_steinbergTwo :
    TameArithmeticAdmissible steinbergTameTwo.primeNorm steinbergTameTwo.ellPrime :=
  toTame_steinbergPairTwo_admissible.2.2.2.1

/-- Closed ground certification of `IsTameCompatible` on `steinbergTameTwo`. -/
theorem isTameCompatible_steinbergTwo : IsTameCompatible steinbergTameTwo :=
  toTame_steinbergPairTwo_admissible.2.2.2.2.1

/-- Closed ground certification of `IsInertiaProjector` on `steinbergTameTwo`. -/
theorem isInertiaProjector_steinbergTwo :
    IsInertiaProjector steinbergTameTwo.tameUnipotent steinbergTameTwo.inertiaProj
      steinbergTameTwo.frobMatrix :=
  toTame_steinbergPairTwo_admissible.2.2.2.2.2

/-- Ground theorem certifying admissibility and tame correspondence for `twistedPairTwo` and
`twistedTameTwo`. -/
theorem isWeilDeligneAdmissible_twistedTwo :
    IsWeilDeligneAdmissible twistedPairTwo ∧
      toTameMonodromyInput twistedPairTwo = twistedTameTwo ∧
      IsTameAdmissible twistedTameTwo := by
  have hinv : twistedPairTwo.frobSemisimple⁻¹ = Matrix.of ![![(1 / 14 : ℚ), 0], ![0, 1 / 2]] :=
    Matrix.inv_eq_right_inv rat_matrix_pair
  have hWD : IsWeilDeligneAdmissible twistedPairTwo := by
    refine ⟨le_refl 2, ⟨by decide, by decide, by decide⟩, ⟨?_, rat_matrix_pair, ?_⟩,
      ⟨rat_matrix_pair, rat_matrix_pair, rat_matrix_pair⟩⟩
    · rw [Matrix.det_fin_two]
      norm_num [twistedPairTwo]
    · rw [hinv]
      exact rat_matrix_pair
  have heq : toTameMonodromyInput twistedPairTwo = twistedTameTwo := by
    refine TameMonodromyInput.ext rfl rfl rfl ?_ rfl
    change nilpotentMatrixExp 2 twistedPairTwo.monodromyOp = twistedTameTwo.tameUnipotent
    unfold nilpotentMatrixExp
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    exact rat_matrix_pair
  refine ⟨hWD, heq, ?_⟩
  rw [← heq]
  exact isTameAdmissible_toTameMonodromyInput hWD

/-- Strict field-by-field distinctness of the rank-two ground producers. -/
theorem rankTwo_producers_distinct :
    steinbergTameTwo.primeNorm ≠ twistedTameTwo.primeNorm ∧
      steinbergTameTwo.frobMatrix ≠ twistedTameTwo.frobMatrix ∧
      steinbergPairTwo.monodromyOp ≠ twistedPairTwo.monodromyOp ∧
      steinbergPairTwo.invariantProj ≠ twistedPairTwo.invariantProj :=
  ⟨by decide,
    fun h ↦ absurd (congrFun (congrFun h 0) 0) (by norm_num [steinbergTameTwo, twistedTameTwo]),
    fun h ↦ absurd (congrFun (congrFun h 0) 1) (by norm_num [steinbergPairTwo, twistedPairTwo]),
    fun h ↦ absurd (congrFun (congrFun h 0) 0) (by norm_num [steinbergPairTwo, twistedPairTwo])⟩

/-- Ground theorem certifying admissibility, non-zero monodromy, and tame correspondence for
`mixedPairThree` and `mixedTameThree`. -/
theorem isWeilDeligneAdmissible_mixedThree :
    IsWeilDeligneAdmissible mixedPairThree ∧
      mixedPairThree.monodromyOp ≠ 0 ∧
      toTameMonodromyInput mixedPairThree = mixedTameThree ∧
      IsTameAdmissible mixedTameThree := by
  have hsq : mixedPairThree.monodromyOp ^ 2 = 0 := rat_matrix_triple
  have hinv : mixedPairThree.frobSemisimple⁻¹ =
      Matrix.of ![![(1 / 2 : ℚ), 0, 0], ![0, 1 / 10, 0], ![0, 0, 1 / 3]] :=
    Matrix.inv_eq_right_inv rat_matrix_triple
  have hWD : IsWeilDeligneAdmissible mixedPairThree := by
    refine ⟨by decide, ⟨by decide, by decide, by decide⟩, ⟨?_, ?_, ?_⟩,
      ⟨rat_matrix_triple, rat_matrix_triple, rat_matrix_triple⟩⟩
    · rw [Matrix.det_fin_three]
      norm_num [mixedPairThree]
    · rw [pow_succ, hsq, zero_mul]
    · rw [hinv]
      exact rat_matrix_triple
  have hne : mixedPairThree.monodromyOp ≠ 0 :=
    fun h0 ↦ absurd (congrFun (congrFun h0 0) 1) (by norm_num [mixedPairThree])
  have heq : toTameMonodromyInput mixedPairThree = mixedTameThree := by
    refine TameMonodromyInput.ext rfl rfl rfl ?_ rfl
    change nilpotentMatrixExp 3 mixedPairThree.monodromyOp = mixedTameThree.tameUnipotent
    unfold nilpotentMatrixExp
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hsq, smul_zero,
      add_zero]
    exact rat_matrix_triple
  refine ⟨hWD, hne, heq, ?_⟩
  rw [← heq]
  exact isTameAdmissible_toTameMonodromyInput hWD

/-- Ground theorem certifying admissibility, two-step nilpotency (`N ^ 2 ≠ 0`), and tame
correspondence for `principalPairThree` and `principalTameThree`. -/
theorem isWeilDeligneAdmissible_principalThree :
    IsWeilDeligneAdmissible principalPairThree ∧
      principalPairThree.monodromyOp ^ 2 ≠ 0 ∧
      toTameMonodromyInput principalPairThree = principalTameThree ∧
      IsTameAdmissible principalTameThree := by
  have hsq_eq : principalPairThree.monodromyOp ^ 2 =
      Matrix.of ![![(0 : ℚ), 0, 4], ![0, 0, 0], ![0, 0, 0]] := rat_matrix_triple
  have hcube : principalPairThree.monodromyOp ^ 3 = 0 := by
    rw [pow_succ, hsq_eq]
    exact rat_matrix_triple
  have hinv : principalPairThree.frobSemisimple⁻¹ =
      Matrix.of ![![(1 : ℚ), 0, 0], ![0, 1 / 3, 0], ![0, 0, 1 / 9]] :=
    Matrix.inv_eq_right_inv rat_matrix_triple
  have hWD : IsWeilDeligneAdmissible principalPairThree := by
    refine ⟨by decide, ⟨by decide, by decide, by decide⟩, ⟨?_, hcube, ?_⟩,
      ⟨rat_matrix_triple, rat_matrix_triple, rat_matrix_triple⟩⟩
    · rw [Matrix.det_fin_three]
      norm_num [principalPairThree]
    · rw [hinv]
      exact rat_matrix_triple
  have hsq_ne : principalPairThree.monodromyOp ^ 2 ≠ 0 := by
    rw [hsq_eq]
    exact fun h0 ↦ absurd (congrFun (congrFun h0 0) 2) (by norm_num)
  have heq : toTameMonodromyInput principalPairThree = principalTameThree := by
    refine TameMonodromyInput.ext rfl rfl rfl ?_ rfl
    change nilpotentMatrixExp 3 principalPairThree.monodromyOp = principalTameThree.tameUnipotent
    unfold nilpotentMatrixExp
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hsq_eq]
    exact rat_matrix_triple
  refine ⟨hWD, hsq_ne, heq, ?_⟩
  rw [← heq]
  exact isTameAdmissible_toTameMonodromyInput hWD

/-- Strict field-by-field distinctness of the rank-three ground producers. -/
theorem rankThree_producers_distinct :
    mixedTameThree.primeNorm ≠ principalTameThree.primeNorm ∧
      mixedTameThree.tameUnipotent ≠ principalTameThree.tameUnipotent ∧
      mixedPairThree.monodromyOp ≠ principalPairThree.monodromyOp ∧
      mixedPairThree.invariantProj ≠ principalPairThree.invariantProj :=
  ⟨by decide,
    fun h ↦ absurd (congrFun (congrFun h 0) 2) (by norm_num [mixedTameThree, principalTameThree]),
    fun h ↦ absurd (congrFun (congrFun h 0) 1) (by norm_num [mixedPairThree, principalPairThree]),
    fun h ↦ absurd (congrFun (congrFun h 2) 2) (by norm_num [mixedPairThree, principalPairThree])⟩

/-- Explicit inverse Euler polynomial evaluations on the rational ground producers. -/
theorem localInvEulerPoly_ground_evals :
    (localInvEulerPoly steinbergPairTwo).eval 1 = 0 ∧
      (localInvEulerPoly mixedPairThree).eval 1 = 2 ∧
      (localInvEulerPoly principalPairThree).eval 1 = 0 := by
  rw [eval_localInvEulerPoly, eval_localInvEulerPoly, eval_localInvEulerPoly]
  refine ⟨?_, ?_, ?_⟩
  · have hsub : (1 : Matrix (Fin 2) (Fin 2) ℚ) -
        (1 : ℚ) • (steinbergPairTwo.frobSemisimple * steinbergPairTwo.invariantProj) =
        Matrix.of ![![(0 : ℚ), 0], ![0, 1]] := rat_matrix_pair
    rw [hsub, Matrix.det_fin_two]
    norm_num
  · have hsub : (1 : Matrix (Fin 3) (Fin 3) ℚ) -
        (1 : ℚ) • (mixedPairThree.frobSemisimple * mixedPairThree.invariantProj) =
        Matrix.of ![![(-1 : ℚ), 0, 0], ![0, 1, 0], ![0, 0, -2]] := rat_matrix_triple
    rw [hsub, Matrix.det_fin_three]
    norm_num
  · have hsub : (1 : Matrix (Fin 3) (Fin 3) ℚ) -
        (1 : ℚ) • (principalPairThree.frobSemisimple * principalPairThree.invariantProj) =
        Matrix.of ![![(0 : ℚ), 0, 0], ![0, 1, 0], ![0, 0, 1]] := rat_matrix_triple
    rw [hsub, Matrix.det_fin_three]
    norm_num

/-- Closed complex ground evaluation of `localComplexInvEuler` and `localComplexEuler` on
`steinbergComplexGround` at `s = 2`. -/
theorem localComplexEuler_ground_eval :
    IsWeilDeligneAdmissible steinbergComplexGround ∧
      localComplexInvEuler steinbergComplexGround 2 = 7 / 9 ∧
      localComplexEuler steinbergComplexGround 2 = 9 / 7 := by
  have hWD : IsWeilDeligneAdmissible steinbergComplexGround :=
    isWeilDeligneAdmissible_steinberg ⟨by decide, by decide, by decide⟩ (by norm_num)
  have hcpow : ((3 : ℕ) : ℂ) ^ (-(2 : ℂ)) = (1 / 9 : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    norm_num
  have hinvE : localComplexInvEuler steinbergComplexGround 2 = 7 / 9 := by
    dsimp [steinbergComplexGround]
    rw [localComplexInvEuler_steinberg, hcpow]
    norm_num
  refine ⟨hWD, hinvE, ?_⟩
  rw [localComplexEuler, hinvE]
  norm_num

/-- Sharpness of `2 ≤ q`: at `q = 1`, `unitNormPair` satisfies all matrix and projector axioms
with scalar Frobenius `Φ = 2 · I` commuting with non-zero `N`, yet fails admissibility. -/
theorem sharpness_unitNorm_counterexample :
    IsMonodromyCompatible unitNormPair ∧
      IsMonodromyProjector unitNormPair.monodromyOp unitNormPair.invariantProj
        unitNormPair.frobSemisimple ∧
      unitNormPair.frobSemisimple = (2 : ℚ) • 1 ∧
      ¬ IsWeilDeligneAdmissible unitNormPair := by
  have hinv : unitNormPair.frobSemisimple⁻¹ = Matrix.of ![![(1 / 2 : ℚ), 0], ![0, 1 / 2]] :=
    Matrix.inv_eq_right_inv rat_matrix_pair
  refine ⟨⟨?_, rat_matrix_pair, ?_⟩, ⟨rat_matrix_pair, rat_matrix_pair, rat_matrix_pair⟩,
    rat_matrix_pair, fun hadm ↦ absurd hadm.2.1.1 (by decide)⟩
  · rw [Matrix.det_fin_two]
    norm_num [unitNormPair]
  · rw [hinv]
    exact rat_matrix_pair

/-- Sharpness of `N ^ n = 0`: on `nonNilpotentSample`, truncated log and exp fail to invert. -/
theorem sharpness_nonNilpotent_log_exp :
    nonNilpotentSample ^ 3 ≠ 0 ∧
      nilpotentMatrixLog 3 (nilpotentMatrixExp 3 nonNilpotentSample) ≠ nonNilpotentSample := by
  have hsq : nonNilpotentSample ^ 2 =
      Matrix.of ![![(4 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 0]] := rat_matrix_triple
  refine ⟨?_, ?_⟩
  · intro hcube
    rw [pow_succ, hsq] at hcube
    exact absurd (congrFun (congrFun hcube 0) 0)
      (by norm_num [nonNilpotentSample, Matrix.mul_apply, Fin.sum_univ_three])
  · have hexp : nilpotentMatrixExp 3 nonNilpotentSample =
        Matrix.of ![![(5 : ℚ), 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
      unfold nilpotentMatrixExp
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hsq]
      exact rat_matrix_triple
    intro hlog
    rw [hexp] at hlog
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    unfold nilpotentMatrixLog at hlog
    rw [hIco, Finset.sum_insert (by decide), Finset.sum_singleton] at hlog
    have hsub : Matrix.of ![![(5 : ℚ), 0, 0], ![0, 1, 0], ![0, 0, 1]] - 1 =
        Matrix.of ![![(4 : ℚ), 0, 0], ![0, 0, 0], ![0, 0, 0]] := rat_matrix_triple
    rw [hsub] at hlog
    exact absurd (congrFun (congrFun hlog 0) 0)
      (by norm_num [nonNilpotentSample, sq, Matrix.mul_apply, Fin.sum_univ_three])

end GroundProducers

end NumberTheory.GaloisRepresentations.TameMonodromyPair
