module

public import PaperLib.LinearAlgebra.QuantumInformation.CliffordGroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stabilizer Purity, Second Stabilizer Rényi Entropy, and Faithfulness

This module develops the theory of multi-qubit unsigned Pauli expectation coefficients, their
Walsh–Parseval second-moment identity, the stabilizer purity $\Xi_2(\psi)$ and second stabilizer
Rényi entropy $M_2(\psi)$ on `QubitSpace n` (Leone, Oliviero & Hamma, *Phys. Rev. Lett.* 128
(2022), 050402), sharp universal upper and lower bounds on normalized pure states, the
faithfulness theorem characterizing `IsStabilizerState ψ` as `stabilizerPurity ψ = 1`
(equivalently `stabilizerRenyiTwo ψ = 0`), non-Clifford gate witness criteria, and explicit
evaluations on computational basis kets, uniform plus product states, and the single-qubit
$\pi/8$ magic state `tState`.

## Main declarations

- `QuantumInformation.pauliStringExpectation`,
  `QuantumInformation.pauliStringExpectation_false_false`,
  `QuantumInformation.im_pauliStringExpectation`,
  `QuantumInformation.norm_pauliStringExpectation_le`,
  `QuantumInformation.sum_norm_sq_pauliStringExpectation`: unsigned $n$-qubit Pauli expectations,
  reality, Cauchy–Schwarz bound, and Parseval identity $\sum_{x, z} |c_\psi(x, z)|^2 = 2^n
  \|\psi\|^4$.
- `QuantumInformation.stabilizerPurity`, `QuantumInformation.stabilizerRenyiTwo`,
  `QuantumInformation.stabilizerPurity_smul_of_norm_eq_one`,
  `QuantumInformation.stabilizerRenyiTwo_smul_of_norm_eq_one`,
  `QuantumInformation.stabilizerPurity_unitaryAct_of_mem_cliffordGroup`,
  `QuantumInformation.stabilizerRenyiTwo_unitaryAct_of_mem_cliffordGroup`: stabilizer purity
  $\Xi_2(\psi)$, second stabilizer Rényi entropy $M_2(\psi)$, and global phase and Clifford
  invariance.
- `QuantumInformation.stabilizerPurity_le_one`,
  `QuantumInformation.two_div_two_pow_add_one_le_stabilizerPurity`,
  `QuantumInformation.stabilizerPurity_pos`, `QuantumInformation.stabilizerRenyiTwo_nonneg`,
  `QuantumInformation.stabilizerRenyiTwo_le_logb`,
  `QuantumInformation.stabilizerRenyiTwo_le_nat_sub_one_add_logb`: sharp universal bounds on
  $\Xi_2(\psi)$ and $M_2(\psi)$ for normalized pure states.
- `QuantumInformation.stabilizerPurity_eq_one_iff_isStabilizerState`,
  `QuantumInformation.stabilizerRenyiTwo_eq_zero_iff_isStabilizerState`,
  `QuantumInformation.stabilizerRenyiTwo_pos_iff_not_isStabilizerState`,
  `QuantumInformation.not_mem_cliffordGroup_of_stabilizerRenyiTwo_pos`: faithfulness theorem and
  non-Clifford witness criterion.
- `QuantumInformation.stabilizerRenyiTwo_ket`,
  `QuantumInformation.stabilizerRenyiTwo_plusProductState`, `QuantumInformation.tState`,
  `QuantumInformation.isNormalizedState_tState`, `QuantumInformation.stabilizerPurity_tState`,
  `QuantumInformation.stabilizerRenyiTwo_tState`, `QuantumInformation.not_isStabilizerState_tState`:
  explicit evaluations on $|x\rangle$, $|+\rangle^{\otimes n}$, and $|T\rangle$.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace QuantumInformation

section PauliExpectationsAndParseval

/-- Unsigned $n$-qubit Pauli string expectation
$c_\psi(x, z) = \langle \psi, P_{x, z}\psi \rangle_{\mathbb{C}} \in \mathbb{C}$ on
`QubitSpace n`. -/
noncomputable def pauliStringExpectation {n : ℕ} (ψ : QubitSpace n) (x z : Fin n → Bool) : ℂ :=
  ⟪ψ, Matrix.toEuclideanLin (pauliNMat 0 x z) ψ⟫_ℂ

/-- Unapplied definitional expansion of `pauliStringExpectation ψ`. -/
lemma pauliStringExpectation_def {n : ℕ} (ψ : QubitSpace n) :
    pauliStringExpectation ψ = fun x z ↦ ⟪ψ, Matrix.toEuclideanLin (pauliNMat 0 x z) ψ⟫_ℂ := by
  rfl

@[simp, grind =]
lemma pauliStringExpectation_apply {n : ℕ} (ψ : QubitSpace n) (x z : Fin n → Bool) :
    pauliStringExpectation ψ x z = ⟪ψ, Matrix.toEuclideanLin (pauliNMat 0 x z) ψ⟫_ℂ := by
  rfl

lemma pauliStringExpectation_eq_inner_unitaryAct {n : ℕ} (ψ : QubitSpace n)
    (x z : Fin n → Bool) :
    pauliStringExpectation ψ x z = ⟪ψ, unitaryAct (pauliNUnitary 0 x z) ψ⟫_ℂ := by
  rw [pauliStringExpectation_apply, unitaryAct_apply, coe_pauliNUnitary]

/-- At the trivial bitstring pair `(false, false)`, `pauliStringExpectation` equals `‖ψ‖ ^ 2`. -/
theorem pauliStringExpectation_false_false {n : ℕ} (ψ : QubitSpace n) :
    pauliStringExpectation ψ (fun _ ↦ false) (fun _ ↦ false) = (‖ψ‖ ^ 2 : ℝ) := by
  rw [pauliStringExpectation_eq_inner_unitaryAct, pauliNUnitary_zero_false_false, unitaryAct_one,
    LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma IsNormalizedState.pauliStringExpectation_false_false {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    pauliStringExpectation ψ (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  rw [QuantumInformation.pauliStringExpectation_false_false, (isNormalizedState_iff ψ).mp hψ]
  norm_num

lemma star_pauliStringExpectation {n : ℕ} (ψ : QubitSpace n) (x z : Fin n → Bool) :
    star (pauliStringExpectation ψ x z) = pauliStringExpectation ψ x z := by
  rw [pauliStringExpectation_eq_inner_unitaryAct]
  change starRingEnd ℂ ⟪ψ, unitaryAct (pauliNUnitary 0 x z) ψ⟫_ℂ =
    ⟪ψ, unitaryAct (pauliNUnitary 0 x z) ψ⟫_ℂ
  rw [inner_conj_symm, inner_unitaryAct_left, pauliNUnitary_inv, neg_zero]

/-- Because every unsigned Pauli matrix `pauliNMat 0 x z` is Hermitian, its expectation in any
vector $\psi \in \mathrm{QubitSpace}(n)$ has zero imaginary part. -/
theorem im_pauliStringExpectation {n : ℕ} (ψ : QubitSpace n) (x z : Fin n → Bool) :
    (pauliStringExpectation ψ x z).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_pauliStringExpectation ψ x z)

lemma coe_re_pauliStringExpectation {n : ℕ} (ψ : QubitSpace n) (x z : Fin n → Bool) :
    ((pauliStringExpectation ψ x z).re : ℂ) = pauliStringExpectation ψ x z :=
  Complex.ext rfl (im_pauliStringExpectation ψ x z).symm

/-- Cauchy–Schwarz bound on unsigned Pauli string expectations:
$\|c_\psi(x, z)\| \le \|\psi\|^2$. -/
theorem norm_pauliStringExpectation_le {n : ℕ} (ψ : QubitSpace n) (x z : Fin n → Bool) :
    ‖pauliStringExpectation ψ x z‖ ≤ ‖ψ‖ ^ 2 := by
  rw [pauliStringExpectation_eq_inner_unitaryAct]
  calc ‖⟪ψ, unitaryAct (pauliNUnitary 0 x z) ψ⟫_ℂ‖
      ≤ ‖ψ‖ * ‖unitaryAct (pauliNUnitary 0 x z) ψ‖ := norm_inner_le_norm _ _
    _ = ‖ψ‖ ^ 2 := by rw [norm_unitaryAct, sq]

lemma IsNormalizedState.norm_pauliStringExpectation_le_one {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) (x z : Fin n → Bool) :
    ‖pauliStringExpectation ψ x z‖ ≤ 1 := by
  have h := norm_pauliStringExpectation_le ψ x z
  rw [(isNormalizedState_iff ψ).mp hψ, one_pow] at h
  exact h

/-- Homogeneous quadratic scaling of `pauliStringExpectation` under scalar multiplication. -/
theorem pauliStringExpectation_smul {n : ℕ} (c : ℂ) (ψ : QubitSpace n) (x z : Fin n → Bool) :
    pauliStringExpectation (c • ψ) x z = (‖c‖ ^ 2 : ℝ) * pauliStringExpectation ψ x z := by
  rw [pauliStringExpectation_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    ← pauliStringExpectation_apply]
  congr 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma pauliBitMat_entry_eq (xb zb ai bi : Bool) :
    pauliBitMat xb zb (finTwoEquiv.symm ai) (finTwoEquiv.symm bi) =
      if bi = xor xb ai then
        (if xb && zb then Complex.I else 1) * (if zb then (bitSpin bi : ℂ) else 1)
      else 0 := by
  cases xb <;> cases zb <;> cases ai <;> cases bi <;> simp [finTwoEquiv]

private lemma pauliNMat_zero_entry_eq {n : ℕ} (x z a b : Fin n → Bool) :
    pauliNMat 0 x z a b =
      if b = (fun i ↦ xor (x i) (a i)) then
        (∏ i : Fin n, if x i && z i then Complex.I else 1) *
          (∏ i : Fin n, if z i then (bitSpin (b i) : ℂ) else 1)
      else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  split_ifs with hb
  · subst hb
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [pauliBitMat_entry_eq, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [pauliBitMat_entry_eq]
    exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim

private def walshChar {n : ℕ} (z u : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if z i then bitSpin (u i) else 1

private lemma sum_walshChar_mul {n : ℕ} (u v : Fin n → Bool) :
    (∑ z : Fin n → Bool, walshChar z u * walshChar z v) = if u = v then (2 : ℝ) ^ n else 0 := by
  classical
  have hprod : ∀ z : Fin n → Bool,
      walshChar z u * walshChar z v =
        ∏ i : Fin n, if z i then bitSpin (u i) * bitSpin (v i) else 1 := fun z ↦ by
    simp only [walshChar, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by cases z i <;> simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (i : Fin n) (zb : Bool) ↦
    if zb then bitSpin (u i) * bitSpin (v i) else (1 : ℝ)]
  have hbool : ∀ i : Fin n,
      (∑ zb : Bool, if zb then bitSpin (u i) * bitSpin (v i) else (1 : ℝ)) =
        1 + bitSpin (u i) * bitSpin (v i) := fun i ↦ by simp [add_comm]
  simp_rw [hbool]
  split_ifs with huv
  · subst huv
    simp [bitSpin_mul_self, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hu : u i <;> cases hv : v i <;> simp_all

private lemma sum_z_norm_sq_walsh {n : ℕ} (x : Fin n → Bool) (f : (Fin n → Bool) → ℂ) :
    (∑ z : Fin n → Bool,
      ‖∑ a : Fin n → Bool, (walshChar z (fun i ↦ xor (x i) (a i)) : ℂ) * f a‖ ^ 2) =
      (2 : ℝ) ^ n * ∑ a : Fin n → Bool, ‖f a‖ ^ 2 := by
  classical
  let u : (Fin n → Bool) → (Fin n → Bool) := fun a i ↦ xor (x i) (a i)
  have hu_inj : Function.Injective u := fun a b hab ↦ funext fun i ↦ by
    have hi := congrFun hab i
    cases hx : x i <;> cases ha : a i <;> cases hb : b i <;> simp_all [u]
  have hnorm_re : ∀ w : ℂ, ‖w‖ ^ 2 = (star w * w).re := fun w ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_re]
  rw [← Complex.re_sum]
  have hexp :
      (∑ z : Fin n → Bool,
        star (∑ a : Fin n → Bool, (walshChar z (u a) : ℂ) * f a) *
          (∑ b : Fin n → Bool, (walshChar z (u b) : ℂ) * f b)) =
        ∑ a : Fin n → Bool, ((((2 : ℝ) ^ n : ℝ) : ℂ) * (star (f a) * f a)) := by
    have hterm : ∀ z : Fin n → Bool,
        star (∑ a : Fin n → Bool, (walshChar z (u a) : ℂ) * f a) *
          (∑ b : Fin n → Bool, (walshChar z (u b) : ℂ) * f b) =
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          ((walshChar z (u a) * walshChar z (u b) : ℝ) : ℂ) * (star (f a) * f b) := fun z ↦ by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin n → Bool,
        (∑ z : Fin n → Bool,
          ((walshChar z (u a) * walshChar z (u b) : ℝ) : ℂ) * (star (f a) * f b)) =
          if b = a then (((2 : ℝ) ^ n : ℝ) : ℂ) * (star (f a) * f a) else 0 := fun b ↦ by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_walshChar_mul]
      by_cases hba : b = a
      · subst hba; simp
      · have hne : u a ≠ u b := fun h ↦ hba (hu_inj h).symm
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_right_iff.mpr fun h ↦ (hba h).elim]
        simp
    simp_rw [hinner]
    simp
  rw [hexp, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfa : star (f a) * f a = ((‖f a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [hfa, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]

/-- **Walsh–Parseval Purity Identity**: the sum of squared moduli of all $4^n$ unsigned $n$-qubit
Pauli expectations equals $2^n \|\psi\|^4$. -/
theorem sum_norm_sq_pauliStringExpectation {n : ℕ} (ψ : QubitSpace n) :
    ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ‖pauliStringExpectation ψ x z‖ ^ 2 =
      (2 : ℝ) ^ n * ‖ψ‖ ^ 4 := by
  classical
  have hexp_eq : ∀ x z : Fin n → Bool,
      pauliStringExpectation ψ x z =
        (∏ i : Fin n, if x i && z i then Complex.I else 1) *
          ∑ a : Fin n → Bool,
            (walshChar z (fun i ↦ xor (x i) (a i)) : ℂ) *
              (ψ.ofLp (fun i ↦ xor (x i) (a i)) * star (ψ.ofLp a)) := by
    intro x z
    rw [pauliStringExpectation_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmv : (Matrix.toEuclideanLin (pauliNMat 0 x z) ψ).ofLp a =
        (∏ i : Fin n, if x i && z i then Complex.I else 1) *
          (walshChar z (fun i ↦ xor (x i) (a i)) : ℂ) *
          ψ.ofLp (fun i ↦ xor (x i) (a i)) := by
      change (pauliNMat 0 x z *ᵥ ψ.ofLp) a = _
      rw [Matrix.mulVec, dotProduct]
      simp_rw [pauliNMat_zero_entry_eq]
      rw [Finset.sum_eq_single (fun i ↦ xor (x i) (a i))
        (fun b _ hb ↦ by rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim, zero_mul]) (by simp),
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      simp only [walshChar, Complex.ofReal_prod]
      congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_; cases z i <;> simp
    rw [RCLike.inner_apply, hmv]
    change _ * star (ψ.ofLp a) = _
    ring
  have hnorm_prod : ∀ x z : Fin n → Bool,
      ‖∏ i : Fin n, if x i && z i then Complex.I else (1 : ℂ)‖ = 1 := fun x z ↦ by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ ↦ by cases x i && z i <;> simp
  have hzsum : ∀ x : Fin n → Bool,
      (∑ z : Fin n → Bool, ‖pauliStringExpectation ψ x z‖ ^ 2) =
        (2 : ℝ) ^ n * ∑ a : Fin n → Bool,
          ‖ψ.ofLp (fun i ↦ xor (x i) (a i))‖ ^ 2 * ‖ψ.ofLp a‖ ^ 2 := by
    intro x
    have h1 : ∀ z : Fin n → Bool,
        ‖pauliStringExpectation ψ x z‖ ^ 2 =
          ‖∑ a : Fin n → Bool,
            (walshChar z (fun i ↦ xor (x i) (a i)) : ℂ) *
              (ψ.ofLp (fun i ↦ xor (x i) (a i)) * star (ψ.ofLp a))‖ ^ 2 := fun z ↦ by
      rw [hexp_eq, norm_mul, hnorm_prod, one_mul]
    simp_rw [h1]
    rw [sum_z_norm_sq_walsh]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [norm_mul, norm_star, mul_pow]
  simp_rw [hzsum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hxsum : ∀ a : Fin n → Bool,
      (∑ x : Fin n → Bool, ‖ψ.ofLp (fun i ↦ xor (x i) (a i))‖ ^ 2 * ‖ψ.ofLp a‖ ^ 2) =
        ‖ψ‖ ^ 2 * ‖ψ.ofLp a‖ ^ 2 := by
    intro a
    rw [← Finset.sum_mul]
    congr 1
    have hinv : Function.Involutive (fun (x : Fin n → Bool) (i : Fin n) ↦ xor (x i) (a i)) :=
      fun x ↦ funext fun i ↦ by dsimp only; cases x i <;> cases a i <;> rfl
    let ea : Equiv.Perm (Fin n → Bool) := hinv.toPerm
    have hea : ∀ x : Fin n → Bool, (fun i ↦ xor (x i) (a i)) = ea x :=
      fun x ↦ (congr_fun hinv.coe_toPerm x).symm
    simp_rw [hea]
    rw [Equiv.sum_comp ea (fun b ↦ ‖ψ.ofLp b‖ ^ 2), ← EuclideanSpace.norm_sq_eq]
  simp_rw [hxsum, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  ring

lemma IsNormalizedState.sum_norm_sq_pauliStringExpectation {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ‖pauliStringExpectation ψ x z‖ ^ 2 = (2 : ℝ) ^ n := by
  rw [QuantumInformation.sum_norm_sq_pauliStringExpectation, (isNormalizedState_iff ψ).mp hψ]
  ring

end PauliExpectationsAndParseval

section StabilizerPurityAndBounds

/-- The stabilizer purity $\Xi_2(\psi) = 2^{-n} \sum_{x, z} |c_\psi(x, z)|^4 \in \mathbb{R}$ of an
$n$-qubit state vector $\psi \in \mathrm{QubitSpace}(n)$. -/
noncomputable def stabilizerPurity {n : ℕ} (ψ : QubitSpace n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ‖pauliStringExpectation ψ x z‖ ^ 4

/-- Definitional expansion of `stabilizerPurity ψ`. -/
lemma stabilizerPurity_def {n : ℕ} (ψ : QubitSpace n) :
    stabilizerPurity ψ =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ‖pauliStringExpectation ψ x z‖ ^ 4 := by
  rfl

/-- The second stabilizer Rényi entropy $M_2(\psi) = -\log_2 \Xi_2(\psi) \in \mathbb{R}$ of an
$n$-qubit state vector $\psi \in \mathrm{QubitSpace}(n)$. -/
noncomputable def stabilizerRenyiTwo {n : ℕ} (ψ : QubitSpace n) : ℝ :=
  -Real.logb 2 (stabilizerPurity ψ)

/-- Definitional expansion of `stabilizerRenyiTwo ψ`. -/
lemma stabilizerRenyiTwo_def {n : ℕ} (ψ : QubitSpace n) :
    stabilizerRenyiTwo ψ = -Real.logb 2 (stabilizerPurity ψ) := by
  rfl

lemma stabilizerPurity_nonneg {n : ℕ} (ψ : QubitSpace n) : 0 ≤ stabilizerPurity ψ := by
  rw [stabilizerPurity_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Global phase invariance of `stabilizerPurity` under unit-modulus scalars. -/
theorem stabilizerPurity_smul_of_norm_eq_one {n : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (ψ : QubitSpace n) :
    stabilizerPurity (c • ψ) = stabilizerPurity ψ := by
  simp_rw [stabilizerPurity_def, pauliStringExpectation_smul, hc]
  simp

/-- Global phase invariance of `stabilizerRenyiTwo` under unit-modulus scalars. -/
theorem stabilizerRenyiTwo_smul_of_norm_eq_one {n : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (ψ : QubitSpace n) :
    stabilizerRenyiTwo (c • ψ) = stabilizerRenyiTwo ψ := by
  rw [stabilizerRenyiTwo_def, stabilizerRenyiTwo_def, stabilizerPurity_smul_of_norm_eq_one hc]

private lemma unitaryAct_pauliNUnitary_eq_smul {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool)
    (ψ : QubitSpace n) :
    unitaryAct (pauliNUnitary k x z) ψ =
      pauliPhase k • unitaryAct (pauliNUnitary 0 x z) ψ := by
  have hmat : pauliNMat k x z = pauliPhase k • pauliNMat 0 x z := by
    ext a b; simp [pauliNMat_def]
  ext a
  rw [unitaryAct_apply, unitaryAct_apply, coe_pauliNUnitary, coe_pauliNUnitary, hmat]
  change ((pauliPhase k • pauliNMat 0 x z) *ᵥ ψ.ofLp) a =
    pauliPhase k * (pauliNMat 0 x z *ᵥ ψ.ofLp) a
  simp [Matrix.smul_mulVec]

/-- Clifford invariance of `stabilizerPurity`: for every $U \in \mathrm{Cl}_n$ and
$\psi \in \mathrm{QubitSpace}(n)$, $\Xi_2(U\psi) = \Xi_2(\psi)$. -/
theorem stabilizerPurity_unitaryAct_of_mem_cliffordGroup {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordGroup n) (ψ : QubitSpace n) :
    stabilizerPurity (unitaryAct U ψ) = stabilizerPurity ψ := by
  classical
  let code : (Fin n → Bool) × (Fin n → Bool) → ZMod 4 × (Fin n → Bool) × (Fin n → Bool) :=
    fun p ↦ (equivPauliQubitGroup n).symm
      ⟨U⁻¹ * pauliNUnitary 0 p.1 p.2 * U,
        inv_conj_mem_pauliQubitGroup_of_mem_cliffordGroup hU
          (pauliNUnitary_mem_pauliQubitGroup 0 p.1 p.2)⟩
  have hcode_eq : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      U⁻¹ * pauliNUnitary 0 p.1 p.2 * U =
        pauliNUnitary (code p).1 (code p).2.1 (code p).2.2 := fun p ↦ by
    have h := (equivPauliQubitGroup n).apply_symm_apply
      ⟨U⁻¹ * pauliNUnitary 0 p.1 p.2 * U,
        inv_conj_mem_pauliQubitGroup_of_mem_cliffordGroup hU
          (pauliNUnitary_mem_pauliQubitGroup 0 p.1 p.2)⟩
    exact (congrArg Subtype.val h).symm
  let π : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
    fun p ↦ (code p).2
  have hπ_inj : Function.Injective π := by
    intro p₁ p₂ hp
    have h1 := hcode_eq p₁
    have h2 := hcode_eq p₂
    have hmul : (U⁻¹ * pauliNUnitary 0 p₁.1 p₁.2 * U) *
        (U⁻¹ * pauliNUnitary 0 p₂.1 p₂.2 * U)⁻¹ =
        pauliNUnitary ((code p₁).1 - (code p₂).1) (fun _ ↦ false) (fun _ ↦ false) := by
      rw [h1, h2, pauliNUnitary_inv, pauliNUnitary_mul]
      have hx : (code p₁).2.1 = (code p₂).2.1 := congrArg Prod.fst hp
      have hz : (code p₁).2.2 = (code p₂).2.2 := congrArg Prod.snd hp
      rw [hx, hz]
      simp_rw [fun i ↦ pauliMulPhase_self _ _, Finset.sum_const_zero, add_zero, Bool.xor_self,
        sub_eq_add_neg]
    have hgrp : (U⁻¹ * pauliNUnitary 0 p₁.1 p₁.2 * U) *
        (U⁻¹ * pauliNUnitary 0 p₂.1 p₂.2 * U)⁻¹ =
        U⁻¹ * (pauliNUnitary 0 p₁.1 p₁.2 * (pauliNUnitary 0 p₂.1 p₂.2)⁻¹) * U := by group
    rw [hgrp] at hmul
    have hscalar : pauliNUnitary ((code p₁).1 - (code p₂).1) (fun _ ↦ false) (fun _ ↦ false) =
        phaseUnitary n ⟨pauliPhase ((code p₁).1 - (code p₂).1),
          pauliPhase_mem_unitary _⟩ := by
      apply Subtype.ext
      rw [coe_pauliNUnitary, coe_phaseUnitary]
      have hsm : pauliNMat ((code p₁).1 - (code p₂).1) (fun _ : Fin n ↦ false)
            (fun _ : Fin n ↦ false) =
          pauliPhase ((code p₁).1 - (code p₂).1) •
            pauliNMat 0 (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) := by
        ext a b
        simp only [pauliNMat_def, Matrix.smul_apply, smul_eq_mul, pauliPhase_zero, one_mul]
      rw [hsm, pauliNMat_zero_false_false]
    have hback : pauliNUnitary 0 p₁.1 p₁.2 * (pauliNUnitary 0 p₂.1 p₂.2)⁻¹ =
        pauliNUnitary ((code p₁).1 - (code p₂).1) (fun _ ↦ false) (fun _ ↦ false) := by
      calc pauliNUnitary 0 p₁.1 p₁.2 * (pauliNUnitary 0 p₂.1 p₂.2)⁻¹
          = U * (U⁻¹ * (pauliNUnitary 0 p₁.1 p₁.2 * (pauliNUnitary 0 p₂.1 p₂.2)⁻¹) * U) * U⁻¹ := by
            group
        _ = U * phaseUnitary n ⟨pauliPhase ((code p₁).1 - (code p₂).1),
              pauliPhase_mem_unitary _⟩ * U⁻¹ := by rw [hmul, hscalar]
        _ = pauliNUnitary ((code p₁).1 - (code p₂).1) (fun _ ↦ false) (fun _ ↦ false) := by
            rw [← phaseUnitary_comm, mul_assoc, mul_inv_cancel, mul_one, ← hscalar]
    rw [pauliNUnitary_inv, pauliNUnitary_mul] at hback
    have hinj := @pauliNUnitary_injective n (_, _, _) (_, _, _) hback
    have hx0 : (fun i ↦ xor (p₁.1 i) (p₂.1 i)) = fun _ ↦ false := congrArg (fun q ↦ q.2.1) hinj
    have hz0 : (fun i ↦ xor (p₁.2 i) (p₂.2 i)) = fun _ ↦ false := congrArg (fun q ↦ q.2.2) hinj
    ext i
    · have hi := congrFun hx0 i; cases h1i : p₁.1 i <;> cases h2i : p₂.1 i <;> simp_all
    · have hi := congrFun hz0 i; cases h1i : p₁.2 i <;> cases h2i : p₂.2 i <;> simp_all
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
    Equiv.ofBijective π ⟨hπ_inj, Finite.surjective_of_injective hπ_inj⟩
  have hterm : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      ‖pauliStringExpectation (unitaryAct U ψ) p.1 p.2‖ ^ 4 =
        ‖pauliStringExpectation ψ (e p).1 (e p).2‖ ^ 4 := by
    intro p
    have hexp : pauliStringExpectation (unitaryAct U ψ) p.1 p.2 =
        pauliPhase (code p).1 * pauliStringExpectation ψ (e p).1 (e p).2 := by
      rw [pauliStringExpectation_eq_inner_unitaryAct, inner_unitaryAct_left,
        ← unitaryAct_mul_apply, ← unitaryAct_mul_apply, hcode_eq p,
        unitaryAct_pauliNUnitary_eq_smul, inner_smul_right,
        ← pauliStringExpectation_eq_inner_unitaryAct]
      rfl
    have hph_norm : ‖pauliPhase (code p).1‖ = 1 := by
      rw [pauliPhase_def, norm_pow, Complex.norm_I, one_pow]
    rw [hexp, norm_mul, hph_norm, one_mul]
  rw [stabilizerPurity_def, stabilizerPurity_def, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  congr 1
  simp_rw [hterm]
  exact Equiv.sum_comp e fun q ↦ ‖pauliStringExpectation ψ q.1 q.2‖ ^ 4

/-- Clifford invariance of `stabilizerRenyiTwo`: for every $U \in \mathrm{Cl}_n$ and
$\psi \in \mathrm{QubitSpace}(n)$, $M_2(U\psi) = M_2(\psi)$. -/
theorem stabilizerRenyiTwo_unitaryAct_of_mem_cliffordGroup {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordGroup n) (ψ : QubitSpace n) :
    stabilizerRenyiTwo (unitaryAct U ψ) = stabilizerRenyiTwo ψ := by
  rw [stabilizerRenyiTwo_def, stabilizerRenyiTwo_def,
    stabilizerPurity_unitaryAct_of_mem_cliffordGroup hU]

/-- Upper bound on stabilizer purity for normalized pure states: $\Xi_2(\psi) \le 1$. -/
theorem stabilizerPurity_le_one {n : ℕ} {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    stabilizerPurity ψ ≤ 1 := by
  rw [stabilizerPurity_def]
  have hle : (∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ‖pauliStringExpectation ψ x z‖ ^ 4) ≤
      ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ‖pauliStringExpectation ψ x z‖ ^ 2 := by
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
    have h1 := hψ.norm_pauliStringExpectation_le_one x z
    have h0 : 0 ≤ ‖pauliStringExpectation ψ x z‖ := norm_nonneg _
    have hsq1 : ‖pauliStringExpectation ψ x z‖ ^ 2 ≤ 1 := by nlinarith
    have hsq0 : 0 ≤ ‖pauliStringExpectation ψ x z‖ ^ 2 := sq_nonneg _
    have h4 : ‖pauliStringExpectation ψ x z‖ ^ 4 =
        (‖pauliStringExpectation ψ x z‖ ^ 2) ^ 2 := by ring
    nlinarith
  rw [hψ.sum_norm_sq_pauliStringExpectation] at hle
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
        ‖pauliStringExpectation ψ x z‖ ^ 4
      ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hsub : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - 2 * f i * f j :=
      fun i j ↦ by ring
    have ht1 : (∑ i ∈ s, ∑ j ∈ s, f i ^ 2) = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have ht2 : (∑ i ∈ s, ∑ j ∈ s, f j ^ 2) = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have ht3 : (∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [ht1, ht2, ht3]
    ring
  linarith

/-- Sharp universal lower bound on stabilizer purity for normalized pure states:
$\frac{2}{2^n + 1} \le \Xi_2(\psi)$. -/
theorem two_div_two_pow_add_one_le_stabilizerPurity {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    2 / ((2 : ℝ) ^ n + 1) ≤ stabilizerPurity ψ := by
  classical
  let p₀ : (Fin n → Bool) × (Fin n → Bool) := (fun _ ↦ false, fun _ ↦ false)
  let s : Finset ((Fin n → Bool) × (Fin n → Bool)) := Finset.univ.erase p₀
  have hp0 : ‖pauliStringExpectation ψ p₀.1 p₀.2‖ = 1 := by
    change ‖pauliStringExpectation ψ (fun _ ↦ false) (fun _ ↦ false)‖ = 1
    rw [hψ.pauliStringExpectation_false_false, norm_one]
  have hsum4 :
      (∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ‖pauliStringExpectation ψ x z‖ ^ 4) =
        1 + ∑ p ∈ s, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4 := by
    rw [← Fintype.sum_prod_type',
      ← Finset.add_sum_erase Finset.univ
        (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4)
        (Finset.mem_univ p₀),
      hp0, one_pow]
  by_cases hn : n = 0
  · subst hn
    rw [stabilizerPurity_def, hsum4]
    have hs_nonneg : 0 ≤ ∑ p ∈ s, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have h20 : ((2 : ℝ) ^ 0)⁻¹ = 1 := by norm_num
    have hlhs : (2 : ℝ) / ((2 : ℝ) ^ 0 + 1) = 1 := by norm_num
    rw [h20, hlhs, one_mul]
    linarith
  · have h2n_gt : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn
    have hsum2 : (∑ p ∈ s, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) = (2 : ℝ) ^ n - 1 := by
      have htot := hψ.sum_norm_sq_pauliStringExpectation
      rw [← Fintype.sum_prod_type',
        ← Finset.add_sum_erase Finset.univ
          (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2)
          (Finset.mem_univ p₀),
        hp0, one_pow] at htot
      linarith
    have hcard_univ : Fintype.card ((Fin n → Bool) × (Fin n → Bool)) = 4 ^ n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
      norm_num
    have hcard_s : (s.card : ℝ) = ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1) := by
      have hc1 : s.card + 1 = 4 ^ n := by
        rw [Finset.card_erase_add_one (Finset.mem_univ p₀), Finset.card_univ, hcard_univ]
      have hc2 : (s.card : ℝ) + 1 = (4 : ℝ) ^ n := by exact_mod_cast hc1
      have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith
    have hcs : ((2 : ℝ) ^ n - 1) ^ 2 ≤
        ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1) *
          ∑ p ∈ s, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4 := by
      have h := sq_sum_le_card_mul_sum_sq_real s
        (fun p ↦ ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2)
      simp_rw [← pow_mul, show 2 * 2 = 4 from rfl] at h
      rw [hsum2, hcard_s] at h
      exact h
    have htail : (2 : ℝ) ^ n - 1 ≤
        ((2 : ℝ) ^ n + 1) * ∑ p ∈ s, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4 := by
      nlinarith
    rw [stabilizerPurity_def, hsum4, div_le_iff₀ (by positivity)]
    have hpos_inv : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
    nlinarith [inv_mul_cancel₀ (show (2 : ℝ) ^ n ≠ 0 by positivity)]

/-- Strict positivity of `stabilizerPurity ψ` for every normalized pure state. -/
theorem stabilizerPurity_pos {n : ℕ} {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    0 < stabilizerPurity ψ :=
  lt_of_lt_of_le (by positivity) (two_div_two_pow_add_one_le_stabilizerPurity hψ)

/-- Nonnegativity of the second stabilizer Rényi entropy $M_2(\psi) \ge 0$ for normalized states. -/
theorem stabilizerRenyiTwo_nonneg {n : ℕ} {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    0 ≤ stabilizerRenyiTwo ψ := by
  rw [stabilizerRenyiTwo_def, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (le_of_lt (stabilizerPurity_pos hψ))
    (stabilizerPurity_le_one hψ)

/-- Sharp universal upper bound $M_2(\psi) \le \log_2((2^n + 1)/2)$ for normalized pure states. -/
theorem stabilizerRenyiTwo_le_logb {n : ℕ} {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    stabilizerRenyiTwo ψ ≤ Real.logb 2 (((2 : ℝ) ^ n + 1) / 2) := by
  rw [stabilizerRenyiTwo_def]
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (two_div_two_pow_add_one_le_stabilizerPurity hψ)
  have hinv : -Real.logb 2 (2 / ((2 : ℝ) ^ n + 1)) = Real.logb 2 (((2 : ℝ) ^ n + 1) / 2) := by
    rw [← Real.logb_inv, inv_div]
  linarith

/-- Equivalent additive form $M_2(\psi) \le n - 1 + \log_2(1 + 2^{-n})$ for normalized states. -/
theorem stabilizerRenyiTwo_le_nat_sub_one_add_logb {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    stabilizerRenyiTwo ψ ≤ (n : ℝ) - 1 + Real.logb 2 (1 + ((2 : ℝ) ^ n)⁻¹) := by
  refine (stabilizerRenyiTwo_le_logb hψ).trans_eq ?_
  have hsplit : ((2 : ℝ) ^ n + 1) / 2 = ((2 : ℝ) ^ n / 2) * (1 + ((2 : ℝ) ^ n)⁻¹) := by
    field_simp
  rw [hsplit, Real.logb_mul (by positivity) (by positivity),
    Real.logb_div (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

end StabilizerPurityAndBounds

section FaithfulnessAndEvaluations

private lemma norm_pauliPhase_eq_one (k : ZMod 4) : ‖pauliPhase k‖ = 1 := by
  rw [pauliPhase_def, norm_pow, Complex.norm_I, one_pow]

private lemma pauliStringExpectation_of_unitaryAct_eq_self {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {k : ZMod 4} {x z : Fin n → Bool}
    (hfix : unitaryAct (pauliNUnitary k x z) ψ = ψ) :
    pauliStringExpectation ψ x z = pauliPhase (-k) := by
  have hact : unitaryAct (pauliNUnitary 0 x z) ψ = pauliPhase (-k) • ψ := by
    have h1 := congrArg (pauliPhase (-k) • ·) hfix
    rw [unitaryAct_pauliNUnitary_eq_smul, smul_smul, ← pauliPhase_add, neg_add_cancel,
      pauliPhase_zero, one_smul] at h1
    exact h1
  rw [pauliStringExpectation_eq_inner_unitaryAct, hact, inner_smul_right,
    inner_self_eq_norm_sq_to_K, (isNormalizedState_iff ψ).mp hψ]
  simp

private lemma unitaryAct_eq_self_of_norm_pauliStringExpectation_eq_one {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {x z : Fin n → Bool}
    (hone : ‖pauliStringExpectation ψ x z‖ = 1) :
    ∃ k : ZMod 4, unitaryAct (pauliNUnitary k x z) ψ = ψ := by
  let α : ℂ := pauliStringExpectation ψ x z
  have hre : ((α.re : ℂ)) = α := coe_re_pauliStringExpectation ψ x z
  have habs : |α.re| = 1 := by
    have h : ‖((α.re : ℂ))‖ = 1 := hre.symm ▸ hone
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  have hpm : α = 1 ∨ α = -1 := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp habs with hr | hr
    · left; rw [← hre, hr, Complex.ofReal_one]
    · right; rw [← hre, hr, Complex.ofReal_neg, Complex.ofReal_one]
  let φ : QubitSpace n := unitaryAct (pauliNUnitary 0 x z) ψ
  have hφ_norm : ‖φ‖ = 1 := by rw [norm_unitaryAct, (isNormalizedState_iff ψ).mp hψ]
  have hdiff_zero : φ - α • ψ = 0 := by
    have hinner_zero : ⟪φ - α • ψ, φ - α • ψ⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hφ_norm, (isNormalizedState_iff ψ).mp hψ]
      have hψφ : ⟪ψ, φ⟫_ℂ = α := (pauliStringExpectation_eq_inner_unitaryAct ψ x z).symm
      have hφψ : ⟪φ, ψ⟫_ℂ = starRingEnd ℂ α := by rw [← inner_conj_symm, hψφ]
      rw [hψφ, hφψ]
      rcases hpm with hα | hα <;> simp [hα]
    exact inner_self_eq_zero.mp hinner_zero
  have hφα : φ = α • ψ := sub_eq_zero.mp hdiff_zero
  rcases hpm with hα | hα
  · refine ⟨0, ?_⟩
    simpa [φ, hα] using hφα
  · refine ⟨2, ?_⟩
    rw [unitaryAct_pauliNUnitary_eq_smul, pauliPhase_two]
    change (-1 : ℂ) • φ = ψ
    rw [hφα, hα, smul_smul]
    norm_num

/-- **Faithfulness of Stabilizer Purity** (Leone–Oliviero–Hamma 2022): for a normalized pure state
$\psi \in \mathrm{QubitSpace}(n)$, $\Xi_2(\psi) = 1$ if and only if $\psi$ is a pure stabilizer
state. -/
theorem stabilizerPurity_eq_one_iff_isStabilizerState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    stabilizerPurity ψ = 1 ↔ IsStabilizerState ψ := by
  classical
  refine ⟨fun hpurity ↦ ?_, fun hstab ↦ ?_⟩
  · have hsum4 :
        (∑ p : (Fin n → Bool) × (Fin n → Bool), ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4) =
          (2 : ℝ) ^ n := by
      rw [Fintype.sum_prod_type]
      have h := congrArg ((2 : ℝ) ^ n * ·) hpurity
      rw [stabilizerPurity_def, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
        mul_one] at h
      exact h
    have hsum2 :
        (∑ p : (Fin n → Bool) × (Fin n → Bool), ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) =
          (2 : ℝ) ^ n := by
      rw [Fintype.sum_prod_type, hψ.sum_norm_sq_pauliStringExpectation]
    have hdiff :
        (∑ p ∈ (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))),
          (‖pauliStringExpectation ψ p.1 p.2‖ ^ 2 -
            ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum2, hsum4, sub_self]
    have hnonneg : ∀ p ∈ (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))),
        0 ≤ ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2 -
          ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4 := fun p _ ↦ by
      have h1 := hψ.norm_pauliStringExpectation_le_one p.1 p.2
      have h0 : 0 ≤ ‖pauliStringExpectation ψ p.1 p.2‖ := norm_nonneg _
      have hsq1 : ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2 ≤ 1 := by nlinarith
      have hsq0 : 0 ≤ ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2 := sq_nonneg _
      have h4 : ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4 =
          (‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) ^ 2 := by ring
      nlinarith
    have h01 : ∀ p : (Fin n → Bool) × (Fin n → Bool),
        ‖pauliStringExpectation ψ p.1 p.2‖ = 0 ∨ ‖pauliStringExpectation ψ p.1 p.2‖ = 1 := by
      intro p
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff p (Finset.mem_univ p)
      have h0 : 0 ≤ ‖pauliStringExpectation ψ p.1 p.2‖ := norm_nonneg _
      have hfac : ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2 *
          (1 - ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) = 0 := by
        have h4 : ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4 =
            (‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) ^ 2 := by ring
        linarith
      rcases mul_eq_zero.mp hfac with hsq0 | hsq1
      · left; nlinarith
      · right; nlinarith
    let T : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
      Finset.univ.filter fun p ↦ ‖pauliStringExpectation ψ p.1 p.2‖ = 1
    have hcard_T : T.card = 2 ^ n := by
      have hsplit :
          (∑ p : (Fin n → Bool) × (Fin n → Bool), ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) =
            (T.card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ ‖pauliStringExpectation ψ p.1 p.2‖ = 1)]
        have hon : (∑ p ∈ T, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) = (T.card : ℝ) := by
          have h1 : ∀ p ∈ T, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2 = (1 : ℝ) := fun p hp ↦ by
            rw [(Finset.mem_filter.mp hp).2, one_pow]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hoff : (∑ p ∈ Finset.univ.filter
            (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ ¬‖pauliStringExpectation ψ p.1 p.2‖ = 1),
            ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            have hnot := (Finset.mem_filter.mp hp).2
            rw [(h01 p).resolve_right hnot, zero_pow two_ne_zero]
        rw [hon, hoff, add_zero]
      rw [hsum2] at hsplit
      exact_mod_cast hsplit.symm
    let S : Subgroup ↥(pauliQubitGroup n) :=
      { carrier := { g | unitaryAct g.1 ψ = ψ }
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change unitaryAct (a.1 * b.1) ψ = ψ
          rw [unitaryAct_mul_apply, hb, ha]
        inv_mem' := fun {a} ha ↦ by
          change unitaryAct a.1⁻¹ ψ = ψ
          calc unitaryAct a.1⁻¹ ψ = unitaryAct a.1⁻¹ (unitaryAct a.1 ψ) := by rw [ha]
            _ = ψ := unitaryAct_inv_apply_unitaryAct a.1 ψ }
    rw [isStabilizerState_iff]
    refine ⟨hψ, S, ?_, ?_, fun g hg ↦ ?_⟩
    · refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩⟩
      obtain ⟨k₁, x₁, z₁, hk₁⟩ := mem_pauliQubitGroup_iff.mp a.2
      obtain ⟨k₂, x₂, z₂, hk₂⟩ := mem_pauliQubitGroup_iff.mp b.2
      rcases pauliNMat_zero_comm_or_anticomm x₁ z₁ x₂ z₂ with hcomm | hanti
      · apply Subtype.ext
        change a.1 * b.1 = b.1 * a.1
        rw [hk₁, hk₂]
        apply Subtype.ext
        rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_pauliNUnitary, coe_pauliNUnitary]
        have hm1 : pauliNMat k₁ x₁ z₁ = pauliPhase k₁ • pauliNMat 0 x₁ z₁ := by
          ext u v; simp [pauliNMat_def]
        have hm2 : pauliNMat k₂ x₂ z₂ = pauliPhase k₂ • pauliNMat 0 x₂ z₂ := by
          ext u v; simp [pauliNMat_def]
        rw [hm1, hm2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hcomm,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, mul_comm]
      · exfalso
        have hab_mem : a * b ∈ S := S.mul_mem ha hb
        have hba_mem : b * a ∈ S := S.mul_mem hb ha
        have hmat_neg : ((a * b : ↥(pauliQubitGroup n)).1 :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            -((b * a : ↥(pauliQubitGroup n)).1 :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
          change (a.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              (b.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            -((b.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              (a.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
          rw [hk₁, hk₂, coe_pauliNUnitary, coe_pauliNUnitary]
          have hm1 : pauliNMat k₁ x₁ z₁ = pauliPhase k₁ • pauliNMat 0 x₁ z₁ := by
            ext u v; simp [pauliNMat_def]
          have hm2 : pauliNMat k₂ x₂ z₂ = pauliPhase k₂ • pauliNMat 0 x₂ z₂ := by
            ext u v; simp [pauliNMat_def]
          rw [hm1, hm2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hanti,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_neg, smul_neg, smul_smul,
            smul_smul, mul_comm]
        have hact_neg : unitaryAct (a * b).1 ψ = -unitaryAct (b * a).1 ψ := by
          rw [unitaryAct_apply, unitaryAct_apply, hmat_neg, map_neg, LinearMap.neg_apply]
        have hψ_neg : ψ = -ψ := by
          calc ψ = unitaryAct (a * b).1 ψ := hab_mem.symm
            _ = -unitaryAct (b * a).1 ψ := hact_neg
            _ = -ψ := by rw [hba_mem]
        have h2ψ : (2 : ℂ) • ψ = 0 := by
          calc (2 : ℂ) • ψ = ψ + ψ := two_smul ℂ ψ
            _ = ψ + (-ψ) := by conv_rhs => rw [← hψ_neg]
            _ = 0 := add_neg_cancel ψ
        have hnorm0 : ‖(2 : ℂ) • ψ‖ = 0 := by rw [h2ψ, norm_zero]
        rw [norm_smul, (isNormalizedState_iff ψ).mp hψ, mul_one] at hnorm0
        norm_num at hnorm0
    · let π : ↥S → ↥T := fun g ↦
        ⟨((equivPauliQubitGroup n).symm g.1).2, by
          let q := (equivPauliQubitGroup n).symm g.1
          have hg_eq : g.1.1 = pauliNUnitary q.1 q.2.1 q.2.2 :=
            (congrArg Subtype.val ((equivPauliQubitGroup n).apply_symm_apply g.1)).symm
          have hfix : unitaryAct (pauliNUnitary q.1 q.2.1 q.2.2) ψ = ψ := by
            have hg_fix : unitaryAct g.1.1 ψ = ψ := g.2
            rwa [hg_eq] at hg_fix
          have hexp := pauliStringExpectation_of_unitaryAct_eq_self hψ hfix
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hexp, norm_pauliPhase_eq_one]⟩⟩
      have hπ_inj : Function.Injective π := by
        intro g₁ g₂ hπ
        let q₁ := (equivPauliQubitGroup n).symm g₁.1
        let q₂ := (equivPauliQubitGroup n).symm g₂.1
        have hq2 : q₁.2 = q₂.2 := congrArg Subtype.val hπ
        have hg1 : g₁.1.1 = pauliNUnitary q₁.1 q₁.2.1 q₁.2.2 :=
          (congrArg Subtype.val ((equivPauliQubitGroup n).apply_symm_apply g₁.1)).symm
        have hg2 : g₂.1.1 = pauliNUnitary q₂.1 q₂.2.1 q₂.2.2 :=
          (congrArg Subtype.val ((equivPauliQubitGroup n).apply_symm_apply g₂.1)).symm
        have hfix1 : unitaryAct (pauliNUnitary q₁.1 q₁.2.1 q₁.2.2) ψ = ψ := by
          have h : unitaryAct g₁.1.1 ψ = ψ := g₁.2
          rwa [hg1] at h
        have hfix2 : unitaryAct (pauliNUnitary q₂.1 q₂.2.1 q₂.2.2) ψ = ψ := by
          have h : unitaryAct g₂.1.1 ψ = ψ := g₂.2
          rwa [hg2] at h
        have hexp1 := pauliStringExpectation_of_unitaryAct_eq_self hψ hfix1
        have hexp2 := pauliStringExpectation_of_unitaryAct_eq_self hψ hfix2
        have hph : pauliPhase (-q₁.1) = pauliPhase (-q₂.1) := by
          rw [← hexp1, ← hexp2, congrArg Prod.fst hq2, congrArg Prod.snd hq2]
        have hk : q₁.1 = q₂.1 := neg_injective (pauliPhase_injective hph)
        have hq : q₁ = q₂ := Prod.ext hk hq2
        exact Subtype.ext ((equivPauliQubitGroup n).symm.injective hq)
      have hπ_surj : Function.Surjective π := by
        rintro ⟨p, hp⟩
        obtain ⟨k, hk⟩ := unitaryAct_eq_self_of_norm_pauliStringExpectation_eq_one hψ
          (Finset.mem_filter.mp hp).2
        refine ⟨⟨⟨pauliNUnitary k p.1 p.2, pauliNUnitary_mem_pauliQubitGroup k p.1 p.2⟩, hk⟩, ?_⟩
        apply Subtype.ext
        simp [π]
      rw [Nat.card_congr (Equiv.ofBijective π ⟨hπ_inj, hπ_surj⟩), Nat.card_eq_fintype_card,
        Fintype.card_coe, hcard_T]
    · have h : unitaryAct g.1 ψ = ψ := hg
      rwa [unitaryAct_def] at h
  · rcases (isStabilizerState_iff ψ).mp hstab with ⟨_, S, _, hcard, hfix⟩
    have : Finite ↥(pauliQubitGroup n) := finite_pauliQubitGroup n
    have : Fintype ↥S := Fintype.ofFinite ↥S
    let π : ↥S → (Fin n → Bool) × (Fin n → Bool) :=
      fun g ↦ ((equivPauliQubitGroup n).symm g.1).2
    have hπ_norm : ∀ g : ↥S, ‖pauliStringExpectation ψ (π g).1 (π g).2‖ = 1 := by
      intro g
      let q := (equivPauliQubitGroup n).symm g.1
      have hg_eq : g.1.1 = pauliNUnitary q.1 q.2.1 q.2.2 :=
        (congrArg Subtype.val ((equivPauliQubitGroup n).apply_symm_apply g.1)).symm
      have hfg : unitaryAct (pauliNUnitary q.1 q.2.1 q.2.2) ψ = ψ := by
        have h := hfix g.1 g.2
        rw [unitaryAct_def, ← hg_eq]
        exact h
      have hexp := pauliStringExpectation_of_unitaryAct_eq_self hψ hfg
      change ‖pauliStringExpectation ψ q.2.1 q.2.2‖ = 1
      rw [hexp, norm_pauliPhase_eq_one]
    have hπ_inj : Function.Injective π := by
      intro g₁ g₂ hπ
      let q₁ := (equivPauliQubitGroup n).symm g₁.1
      let q₂ := (equivPauliQubitGroup n).symm g₂.1
      have hq2 : q₁.2 = q₂.2 := hπ
      have hg1 : g₁.1.1 = pauliNUnitary q₁.1 q₁.2.1 q₁.2.2 :=
        (congrArg Subtype.val ((equivPauliQubitGroup n).apply_symm_apply g₁.1)).symm
      have hg2 : g₂.1.1 = pauliNUnitary q₂.1 q₂.2.1 q₂.2.2 :=
        (congrArg Subtype.val ((equivPauliQubitGroup n).apply_symm_apply g₂.1)).symm
      have hfg1 : unitaryAct (pauliNUnitary q₁.1 q₁.2.1 q₁.2.2) ψ = ψ := by
        have h := hfix g₁.1 g₁.2
        rw [unitaryAct_def, ← hg1]
        exact h
      have hfg2 : unitaryAct (pauliNUnitary q₂.1 q₂.2.1 q₂.2.2) ψ = ψ := by
        have h := hfix g₂.1 g₂.2
        rw [unitaryAct_def, ← hg2]
        exact h
      have hexp1 := pauliStringExpectation_of_unitaryAct_eq_self hψ hfg1
      have hexp2 := pauliStringExpectation_of_unitaryAct_eq_self hψ hfg2
      have hph : pauliPhase (-q₁.1) = pauliPhase (-q₂.1) := by
        rw [← hexp1, ← hexp2, congrArg Prod.fst hq2, congrArg Prod.snd hq2]
      have hk : q₁.1 = q₂.1 := neg_injective (pauliPhase_injective hph)
      exact Subtype.ext ((equivPauliQubitGroup n).symm.injective (Prod.ext hk hq2))
    let T : Finset ((Fin n → Bool) × (Fin n → Bool)) := Finset.univ.image π
    have hcard_T : T.card = 2 ^ n := by
      rw [Finset.card_image_of_injective _ hπ_inj, Finset.card_univ, ← Nat.card_eq_fintype_card,
        hcard]
    have hon : ∀ p ∈ T, ‖pauliStringExpectation ψ p.1 p.2‖ = 1 := by
      intro p hp
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
      exact hπ_norm g
    have hsum2_T : (∑ p ∈ T, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) = (2 : ℝ) ^ n := by
      have h1 : ∀ p ∈ T, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2 = (1 : ℝ) := fun p hp ↦ by
        rw [hon p hp, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard_T, nsmul_eq_mul, mul_one]
      norm_cast
    have hoff_sum : (∑ p ∈ Finset.univ \ T, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) = 0 := by
      have htot :
          (∑ p : (Fin n → Bool) × (Fin n → Bool), ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) =
            (2 : ℝ) ^ n := by
        rw [Fintype.sum_prod_type, hψ.sum_norm_sq_pauliStringExpectation]
      rw [← Finset.sum_sdiff (Finset.subset_univ T), hsum2_T] at htot
      linarith
    have hoff : ∀ p ∈ Finset.univ \ T, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4 = 0 := by
      intro p hp
      have hsq0 : ‖pauliStringExpectation ψ p.1 p.2‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hoff_sum p hp
      calc ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4
          = (‖pauliStringExpectation ψ p.1 p.2‖ ^ 2) ^ 2 := by ring
        _ = 0 := by rw [hsq0]; norm_num
    have hsum4_T : (∑ p ∈ T, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4) = (2 : ℝ) ^ n := by
      have h1 : ∀ p ∈ T, ‖pauliStringExpectation ψ p.1 p.2‖ ^ 4 = (1 : ℝ) := fun p hp ↦ by
        rw [hon p hp, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard_T, nsmul_eq_mul, mul_one]
      norm_cast
    rw [stabilizerPurity_def, ← Fintype.sum_prod_type',
      ← Finset.sum_sdiff (Finset.subset_univ T), Finset.sum_eq_zero hoff, zero_add, hsum4_T,
      inv_mul_cancel₀ (by positivity)]

/-- **Faithfulness of Second Stabilizer Rényi Entropy** (Leone–Oliviero–Hamma 2022): for a
normalized pure state $\psi \in \mathrm{QubitSpace}(n)$, $M_2(\psi) = 0$ if and only if $\psi$ is a
pure stabilizer state. -/
theorem stabilizerRenyiTwo_eq_zero_iff_isStabilizerState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    stabilizerRenyiTwo ψ = 0 ↔ IsStabilizerState ψ := by
  rw [← stabilizerPurity_eq_one_iff_isStabilizerState hψ, stabilizerRenyiTwo_def, neg_eq_zero]
  exact ⟨Real.eq_one_of_pos_of_logb_eq_zero (by norm_num) (stabilizerPurity_pos hψ),
    fun h ↦ by rw [h, Real.logb_one]⟩

/-- Strict positivity $M_2(\psi) > 0$ characterizes non-stabilizer normalized pure states. -/
theorem stabilizerRenyiTwo_pos_iff_not_isStabilizerState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    0 < stabilizerRenyiTwo ψ ↔ ¬ IsStabilizerState ψ := by
  rw [← stabilizerRenyiTwo_eq_zero_iff_isStabilizerState hψ]
  exact ⟨fun h heq ↦ ne_of_gt h heq,
    fun hne ↦ lt_of_le_of_ne (stabilizerRenyiTwo_nonneg hψ) (Ne.symm hne)⟩

/-- Non-Clifford gate witness criterion: if $\psi$ is a pure stabilizer state and
$M_2(U\psi) > 0$, then $U \notin \mathrm{Cl}_n$. -/
theorem not_mem_cliffordGroup_of_stabilizerRenyiTwo_pos {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hpos : 0 < stabilizerRenyiTwo (unitaryAct U ψ)) :
    U ∉ cliffordGroup n := by
  intro hU
  have hzero : stabilizerRenyiTwo (unitaryAct U ψ) = 0 := by
    rw [stabilizerRenyiTwo_unitaryAct_of_mem_cliffordGroup hU,
      (stabilizerRenyiTwo_eq_zero_iff_isStabilizerState hψ.isNormalizedState).mpr hψ]
  linarith

@[simp]
theorem stabilizerPurity_ket {n : ℕ} (x : Fin n → Bool) : stabilizerPurity (ket x) = 1 :=
  (stabilizerPurity_eq_one_iff_isStabilizerState (isNormalizedState_ket x)).mpr
    (isStabilizerState_ket x)

@[simp]
theorem stabilizerRenyiTwo_ket {n : ℕ} (x : Fin n → Bool) : stabilizerRenyiTwo (ket x) = 0 :=
  (stabilizerRenyiTwo_eq_zero_iff_isStabilizerState (isNormalizedState_ket x)).mpr
    (isStabilizerState_ket x)

@[simp]
theorem stabilizerPurity_plusProductState (n : ℕ) : stabilizerPurity (plusProductState n) = 1 :=
  (stabilizerPurity_eq_one_iff_isStabilizerState (isNormalizedState_plusProductState n)).mpr
    (isStabilizerState_plusProductState n)

@[simp]
theorem stabilizerRenyiTwo_plusProductState (n : ℕ) :
    stabilizerRenyiTwo (plusProductState n) = 0 :=
  (stabilizerRenyiTwo_eq_zero_iff_isStabilizerState (isNormalizedState_plusProductState n)).mpr
    (isStabilizerState_plusProductState n)

/-- The canonical single-qubit $\pi/8$ magic state
$|T\rangle = \frac{1}{\sqrt{2}}(|0\rangle + e^{i\pi/4}|1\rangle) \in \mathrm{QubitSpace}(1)$. -/
noncomputable def tState : QubitSpace 1 :=
  WithLp.toLp 2 fun x : Fin 1 → Bool ↦
    if x 0 then (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * (Real.pi / 4))
    else (Real.sqrt 2 : ℂ)⁻¹

/-- Definitional expansion of `tState`. -/
lemma tState_def :
    tState = WithLp.toLp 2 fun x : Fin 1 → Bool ↦
      if x 0 then (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * (Real.pi / 4))
      else (Real.sqrt 2 : ℂ)⁻¹ := by
  rfl

@[simp, grind =]
lemma tState_apply (x : Fin 1 → Bool) :
    tState.ofLp x =
      if x 0 then (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * (Real.pi / 4))
      else (Real.sqrt 2 : ℂ)⁻¹ := by
  rfl

private lemma exp_pi_div_four_eq :
    Complex.exp (Complex.I * (Real.pi / 4)) = (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) := by
  have h1 : Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have hsqrt : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
    have hr : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      rw [inv_eq_one_div, div_eq_div_iff (by norm_num) (by positivity), one_mul]
      exact Real.mul_self_sqrt (by positivity)
    exact_mod_cast hr
  rw [hsqrt]
  ring

private lemma tState_true_eq :
    tState.ofLp (fun _ ↦ true) = (1 + Complex.I) / 2 := by
  rw [tState_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, exp_pi_div_four_eq, ← mul_assoc]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]; norm_cast; rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  rw [h2, div_eq_inv_mul]

private lemma sum_fin_one_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    (∑ x : Fin 1 → Bool, f x) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Equiv.sum_comp e f]
  have hf : e false = fun _ ↦ false := rfl
  have ht : e true = fun _ ↦ true := rfl
  simp [hf, ht, add_comm]

/-- The single-qubit magic state `tState` is normalized. -/
theorem isNormalizedState_tState : IsNormalizedState tState := by
  rw [isNormalizedState_iff]
  have hsq : ‖tState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin_one_bool, tState_true_eq]
    have hf : tState.ofLp (fun _ ↦ false) = (Real.sqrt 2 : ℂ)⁻¹ := rfl
    rw [hf, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by positivity), norm_div, Complex.norm_ofNat]
    have h1I : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply]
    rw [div_pow, h1I]
    norm_num
  nlinarith [norm_nonneg tState]

/-- Explicit evaluation $\Xi_2(|T\rangle) = 3/4$. -/
theorem stabilizerPurity_tState : stabilizerPurity tState = 3 / 4 := by
  have heval : ∀ xb zb : Bool,
      pauliStringExpectation tState (fun _ ↦ xb) (fun _ ↦ zb) =
        if xb = false ∧ zb = false then 1
        else if xb = false ∧ zb = true then 0
        else (Real.sqrt 2 : ℂ)⁻¹ := by
    intro xb zb
    rw [pauliStringExpectation_apply, PiLp.inner_apply, sum_fin_one_bool]
    have hmv : ∀ b : Bool,
        (Matrix.toEuclideanLin (pauliNMat 0 (fun _ ↦ xb) (fun _ ↦ zb)) tState).ofLp
            (fun _ ↦ b) =
          pauliBitMat xb zb (finTwoEquiv.symm b) (finTwoEquiv.symm false) *
              tState.ofLp (fun _ ↦ false) +
            pauliBitMat xb zb (finTwoEquiv.symm b) (finTwoEquiv.symm true) *
              tState.ofLp (fun _ ↦ true) := by
      intro b
      change (pauliNMat 0 (fun _ ↦ xb) (fun _ ↦ zb) *ᵥ tState.ofLp) (fun _ ↦ b) = _
      rw [Matrix.mulVec, dotProduct, sum_fin_one_bool]
      simp [pauliNMat_def]
    rw [hmv false, hmv true, RCLike.inner_apply, RCLike.inner_apply,
      pauliBitMat_entry_eq xb zb false false, pauliBitMat_entry_eq xb zb false true,
      pauliBitMat_entry_eq xb zb true false, pauliBitMat_entry_eq xb zb true true,
      tState_true_eq]
    have hf : tState.ofLp (fun _ ↦ false) = (Real.sqrt 2 : ℂ)⁻¹ := rfl
    rw [hf]
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv]; norm_cast; rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    cases xb <;> cases zb
    · simp only [and_self, ↓reduceIte, Bool.false_xor, Bool.false_eq_true, Bool.true_eq_false,
        Bool.false_and, one_mul, zero_mul, add_zero, zero_add, map_inv₀, Complex.conj_ofReal,
        map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
      calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (1 + Complex.I) / 2 * ((1 - Complex.I) / 2)
          = (2 : ℂ)⁻¹ + (1 - Complex.I * Complex.I) / 4 := by rw [h2]; ring
        _ = 1 := by rw [Complex.I_mul_I]; norm_num
    · simp only [and_false, and_self, ↓reduceIte, Bool.false_xor, Bool.false_eq_true,
        Bool.true_eq_false, Bool.false_and, bitSpin_false, bitSpin_true, Complex.ofReal_one,
        Complex.ofReal_neg, one_mul, zero_mul, add_zero, zero_add, map_inv₀, Complex.conj_ofReal,
        map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
      calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (-1 * ((1 + Complex.I) / 2)) * ((1 - Complex.I) / 2)
          = (2 : ℂ)⁻¹ - (1 - Complex.I * Complex.I) / 4 := by rw [h2]; ring
        _ = 0 := by rw [Complex.I_mul_I]; norm_num
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte, Bool.true_xor, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, Bool.and_false, one_mul, zero_mul, add_zero, zero_add,
        map_inv₀, Complex.conj_ofReal, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
      ring
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte, Bool.true_xor, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, Bool.and_self, bitSpin_true, bitSpin_false,
        Complex.ofReal_neg, Complex.ofReal_one, zero_mul, add_zero, zero_add, map_inv₀,
        Complex.conj_ofReal, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
      linear_combination -(Real.sqrt 2 : ℂ)⁻¹ * Complex.I_mul_I
  have hnorm4 : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 4 = (1 / 4 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow]
    have h4 : Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
    rw [h4, Real.sq_sqrt (by positivity)]
    norm_num
  rw [stabilizerPurity_def, sum_fin_one_bool, sum_fin_one_bool, sum_fin_one_bool]
  rw [heval false false, heval false true, heval true false, heval true true]
  simp only [and_self, and_false, Bool.false_eq_true, Bool.true_eq_false, false_and, ↓reduceIte,
    norm_one, norm_zero, hnorm4]
  norm_num

/-- Explicit evaluation $M_2(|T\rangle) = \log_2(4/3)$. -/
theorem stabilizerRenyiTwo_tState : stabilizerRenyiTwo tState = Real.logb 2 (4 / 3) := by
  rw [stabilizerRenyiTwo_def, stabilizerPurity_tState, ← Real.logb_inv]
  congr 1; norm_num

/-- Strict positivity $M_2(|T\rangle) > 0$ for the single-qubit magic state `tState`. -/
theorem stabilizerRenyiTwo_tState_pos : 0 < stabilizerRenyiTwo tState := by
  rw [stabilizerRenyiTwo_tState]
  exact Real.logb_pos (by norm_num) (by norm_num)

/-- The single-qubit $\pi/8$ magic state `tState` is not a pure stabilizer state. -/
theorem not_isStabilizerState_tState : ¬ IsStabilizerState tState :=
  (stabilizerRenyiTwo_pos_iff_not_isStabilizerState isNormalizedState_tState).mp
    stabilizerRenyiTwo_tState_pos

end FaithfulnessAndEvaluations

end QuantumInformation
