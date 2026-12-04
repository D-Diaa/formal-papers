module

public import PaperLib.NumberTheory.Automorphic.AsaiPoleDichotomy

import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card

/-!
# Unitary Parity Signs, Endoscopic Shifts, and Isobaric Parity-Sign Descent

Algebraic $L$-group parity invariants and an axiomatic global isobaric Asai pole-order dichotomy
modeling the parity-sign criteria for standard and $\kappa$-twisted cyclic CM unitary base-change
transfers from $U(n)(\mathbb{A}_F)$ to $\mathrm{GL}_n(\mathbb{A}_E)$ following Mok (2015, Ch. 2)
and Harris--Labesse (2004):

1. **Rank parity signs and the anti-diagonal unitary matrix $\Phi_n$
   (`AutomorphicForm.standardRankSign`, `AutomorphicForm.unitaryJMatrix`,
   `AutomorphicForm.unitaryLGroupInvolution`)**: constructs the explicit anti-diagonal alternating
   matrix $(\Phi_n)_{i, j} = (-1)^i \delta_{i + j, n - 1}$, proves $\Phi_n^{\mathsf{T}} =
   (-1)^{n - 1} \Phi_n$, $\Phi_n^2 = (-1)^{n - 1} I_n$, $\Phi_n \Phi_n^{\mathsf{T}} = I_n$,
   symmetry iff `Odd n`, skew-symmetry and alternating bilinear form $v^{\mathsf{T}} \Phi_n v = 0$
   iff `Even n`, the unitary $L$-group involution $\theta_n(g) = \Phi_n g^{-\mathsf{T}}
   \Phi_n^{-1}$, and the Asai invariant-line sign law $T_\varepsilon(\eta_R I_n)(\Phi_n) = \Phi_n
   \iff \varepsilon = \eta \cdot (-1)^{n - 1}$.
2. **Mok's endoscopic sign cancellation (`AutomorphicForm.endoscopicShiftMode`,
   `AutomorphicForm.endoscopic_partition_uniform_sign`)**: proves that across any rank partition
   $n = \sum_{i=1}^r n_i$ ($n_i \ge 1$), the endoscopic transfer shift $\eta_i = \eta \cdot
   (-1)^{n - n_i}$ yields $\eta_i \cdot (-1)^{n_i - 1} = \eta \cdot (-1)^{n - 1}$ uniformly for
   every summand $i$, independent of $n_i$ (Mok 2015, eq. (2.2.8) and Lemma 2.2.1).
3. **Isobaric Asai pole orders and endoscopic parity-sign compatibility
   (`AutomorphicForm.ConjugateSelfDualSummand`, `AutomorphicForm.IsobaricDecomposition`,
   `AutomorphicForm.IsobaricDecomposition.standard_baseChange_dichotomy`,
   `AutomorphicForm.IsobaricDecomposition.twisted_baseChange_dichotomy`)**: on axiomatic isobaric
   $L$-function tuples, proves $\mathrm{ordPole}_{s=1} L(s, D, \mathrm{As}^\nu) =
   |\{i \mid \varepsilon(\Pi_i) = \nu\}|$ and $\mathrm{ordPole}_{s=1} L(s, D \times D^c) = r$,
   characterizes per-summand endoscopic parity-sign compatibility (`IsEndoscopicBaseChange`,
   modeling standard vs.\ $\kappa$-twisted cyclic base change rather than constructing automorphic
   lifts from $U(n)$) by order-$r$ poles vs.\ holomorphy at $s = 1$, proves disjointness for
   $r \ge 1$, mixed-sign failure for $r \ge 2$, and the central character parity product law, and
   constructs concrete rank-partition witnesses ($r = 1$, $(1,1) \to 2$, $(1,2) \to 3$, and
   sharpness examples).

All results in this module hold under standard Lean axioms.

## Main declarations

- `AutomorphicForm.parityAsaiSign`, `AutomorphicForm.standardRankSign`,
  `AutomorphicForm.twistedRankSign`, `AutomorphicForm.baseChangeTargetSign`
- `AutomorphicForm.unitaryJMatrix`, `AutomorphicForm.unitaryJUnits`,
  `AutomorphicForm.unitaryLGroupInvolution`, `AutomorphicForm.isSymm_unitaryJMatrix_iff`,
  `AutomorphicForm.alternating_unitaryJMatrix_iff_even`,
  `AutomorphicForm.inertAsaiMap_unitaryJMatrix_fixed_iff`
- `AutomorphicForm.endoscopicShiftMode`,
  `AutomorphicForm.endoscopicShiftMode_mul_standardRankSign`,
  `AutomorphicForm.endoscopic_partition_uniform_sign`
- `AutomorphicForm.ConjugateSelfDualSummand`, `AutomorphicForm.IsobaricDecomposition`,
  `AutomorphicForm.IsobaricDecomposition.hasPoleOrderAt_totalAsaiL`,
  `AutomorphicForm.IsobaricDecomposition.hasPoleOrderAt_totalRankinSelbergL`,
  `AutomorphicForm.IsobaricDecomposition.standard_baseChange_dichotomy`,
  `AutomorphicForm.IsobaricDecomposition.twisted_baseChange_dichotomy`,
  `AutomorphicForm.endoscopicU1U1ToU2_standard_descent`,
  `AutomorphicForm.endoscopicU1U2ToU3_standard_descent`,
  `AutomorphicForm.exists_mixed_sign_isobaric_neither_descends`,
  `AutomorphicForm.exists_repeated_summand_pole_order_jump`
-/

public section

open Filter Finset Matrix
open scoped Topology

namespace AutomorphicForm

/-! ### 1. Rank Parity Signs in `AsaiSign` and `ℤˣ` -/

/-- Natural-number parity character $\varpi(k) = (-1)^k \in \mathrm{AsaiSign}$, sending even
integers to `pos` and odd integers to `neg`. -/
def parityAsaiSign (k : ℕ) : AsaiSign := AsaiSign.neg ^ k

/-- Evaluation `parityAsaiSign 0 = pos`. -/
@[scoped simp] theorem parityAsaiSign_zero : parityAsaiSign 0 = .pos := by
  rw [parityAsaiSign, pow_zero, AsaiSign.one_eq_pos]

/-- Evaluation `parityAsaiSign 1 = neg`. -/
@[scoped simp] theorem parityAsaiSign_one : parityAsaiSign 1 = .neg := by
  rw [parityAsaiSign, pow_one]

/-- Additivity homomorphism `parityAsaiSign (a + b) = parityAsaiSign a * parityAsaiSign b`. -/
theorem parityAsaiSign_add (a b : ℕ) :
    parityAsaiSign (a + b) = parityAsaiSign a * parityAsaiSign b :=
  pow_add AsaiSign.neg a b

/-- Successor step `parityAsaiSign (k + 1) = (parityAsaiSign k).opp`. -/
theorem parityAsaiSign_succ (k : ℕ) :
    parityAsaiSign (k + 1) = (parityAsaiSign k).opp := by
  rw [parityAsaiSign_add, parityAsaiSign_one, mul_comm, ← AsaiSign.opp_eq_neg_mul]

/-- Ring scalar valuation `(parityAsaiSign k).zval R = (-1 : R) ^ k`. -/
theorem zval_parityAsaiSign (R : Type*) [Ring R] (k : ℕ) :
    (parityAsaiSign k).zval R = (-1 : R) ^ k := by
  rw [parityAsaiSign, AsaiSign.zval_pow, AsaiSign.zval_neg]

/-- Unit valuation `equivUnitsInt (parityAsaiSign k) = (-1 : ℤˣ) ^ k`. -/
theorem equivUnitsInt_parityAsaiSign (k : ℕ) :
    AsaiSign.equivUnitsInt (parityAsaiSign k) = (-1 : ℤˣ) ^ k := by
  have hneg : AsaiSign.equivUnitsInt .neg = (-1 : ℤˣ) := by
    rcases Int.units_eq_one_or (AsaiSign.equivUnitsInt .neg) with h1 | hm1
    · exfalso
      have hpos1 : AsaiSign.equivUnitsInt .pos = 1 := AsaiSign.equivUnitsInt.map_one
      exact AsaiSign.neg_ne_pos (AsaiSign.equivUnitsInt.injective (h1.trans hpos1.symm))
    · exact hm1
  rw [parityAsaiSign, map_pow, hneg]

/-- `parityAsaiSign k = pos` if and only if `Even k`. -/
theorem parityAsaiSign_eq_pos_iff (k : ℕ) : parityAsaiSign k = .pos ↔ Even k := by
  constructor
  · intro hk
    rcases Nat.even_or_odd k with heven | ⟨m, rfl⟩
    · exact heven
    · exfalso
      rw [parityAsaiSign_add, parityAsaiSign_one, parityAsaiSign, pow_mul,
        AsaiSign.sq_eq_pos, ← AsaiSign.one_eq_pos, one_pow, one_mul] at hk
      exact AsaiSign.neg_ne_pos hk
  · rintro ⟨m, rfl⟩
    rw [← two_mul, parityAsaiSign, pow_mul, AsaiSign.sq_eq_pos, ← AsaiSign.one_eq_pos, one_pow]

/-- `parityAsaiSign k = neg` if and only if `Odd k`. -/
theorem parityAsaiSign_eq_neg_iff (k : ℕ) : parityAsaiSign k = .neg ↔ Odd k := by
  rw [← Nat.not_even_iff_odd, ← parityAsaiSign_eq_pos_iff]
  cases parityAsaiSign k with
  | pos => decide
  | neg => decide

/-- Standard unitary base-change rank sign $\varepsilon_{\mathrm{std}}(n) := (-1)^{n - 1} \in
\mathrm{AsaiSign}$. -/
def standardRankSign (n : ℕ) : AsaiSign := parityAsaiSign (n - 1)

/-- $\kappa$-twisted unitary base-change rank sign $\varepsilon_{\mathrm{tw}}(n) :=
-\varepsilon_{\mathrm{std}}(n) \in \mathrm{AsaiSign}$. -/
def twistedRankSign (n : ℕ) : AsaiSign := (standardRankSign n).opp

/-- Ambient base-change target sign $\varepsilon_{\mathrm{BC}}(\eta, n) :=
\eta \cdot \varepsilon_{\mathrm{std}}(n)$ for mode $\eta \in \mathrm{AsaiSign}$. -/
def baseChangeTargetSign (η : AsaiSign) (n : ℕ) : AsaiSign := η * standardRankSign n

/-- At mode `pos`, `baseChangeTargetSign` is `standardRankSign`. -/
@[scoped simp] theorem baseChangeTargetSign_pos (n : ℕ) :
    baseChangeTargetSign .pos n = standardRankSign n :=
  AsaiSign.pos_mul (standardRankSign n)

/-- At mode `neg`, `baseChangeTargetSign` is `twistedRankSign`. -/
@[scoped simp] theorem baseChangeTargetSign_neg (n : ℕ) :
    baseChangeTargetSign .neg n = twistedRankSign n := by
  rw [baseChangeTargetSign, twistedRankSign, AsaiSign.opp_eq_neg_mul]

/-- Opposite mode flips `baseChangeTargetSign` to its opposite sign. -/
theorem baseChangeTargetSign_opp (η : AsaiSign) (n : ℕ) :
    baseChangeTargetSign η.opp n = (baseChangeTargetSign η n).opp :=
  AsaiSign.opp_mul η (standardRankSign n)

/-- Opposite of `standardRankSign n` is `twistedRankSign n`. -/
@[scoped simp] theorem opp_standardRankSign (n : ℕ) :
    (standardRankSign n).opp = twistedRankSign n := by rfl

/-- Opposite of `twistedRankSign n` is `standardRankSign n`. -/
@[scoped simp] theorem opp_twistedRankSign (n : ℕ) :
    (twistedRankSign n).opp = standardRankSign n :=
  AsaiSign.opp_opp (standardRankSign n)

/-- Ring valuation `(standardRankSign n).zval R = (-1 : R) ^ (n - 1)`. -/
theorem zval_standardRankSign (R : Type*) [Ring R] (n : ℕ) :
    (standardRankSign n).zval R = (-1 : R) ^ (n - 1) :=
  zval_parityAsaiSign R (n - 1)

/-- Ring valuation `(twistedRankSign n).zval R = (-1 : R) ^ n` for `1 ≤ n`. -/
theorem zval_twistedRankSign (R : Type*) [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    (twistedRankSign n).zval R = (-1 : R) ^ n := by
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  calc
    (twistedRankSign n).zval R = -((-1 : R) ^ (n - 1)) := by
          rw [twistedRankSign, AsaiSign.zval_opp, zval_standardRankSign]
    _ = (-1 : R) ^ (n - 1 + 1) := by rw [pow_succ, mul_neg_one]
    _ = (-1 : R) ^ n := by rw [hn1]

/-- For `1 ≤ n`, `standardRankSign n = pos` if and only if `Odd n`. -/
theorem standardRankSign_eq_pos_iff {n : ℕ} (hn : 1 ≤ n) :
    standardRankSign n = .pos ↔ Odd n := by
  rw [standardRankSign, parityAsaiSign_eq_pos_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

/-- For `1 ≤ n`, `standardRankSign n = neg` if and only if `Even n`. -/
theorem standardRankSign_eq_neg_iff {n : ℕ} (hn : 1 ≤ n) :
    standardRankSign n = .neg ↔ Even n := by
  rw [standardRankSign, parityAsaiSign_eq_neg_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · omega
    · exact ⟨k, by omega⟩

/-! ### 2. Anti-Diagonal Matrix $\Phi_n$, Symmetry Dichotomy, and $L$-Group Involution -/

/-- Explicit anti-diagonal alternating matrix $\Phi_n \in M_n(R)$ with entries
$(\Phi_n)_{i, j} = (-1)^i \delta_{i + j, n - 1}$ defining the quasi-split unitary group $U(n)$
and its Langlands dual group ${}^L U(n)$ (Mok 2015, Section 2.1). -/
def unitaryJMatrix (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) + (j : ℕ) = n - 1 then (-1 : R) ^ (i : ℕ) else 0

/-- Entry evaluation of `unitaryJMatrix R n`. -/
theorem unitaryJMatrix_apply (R : Type*) [Ring R] (n : ℕ) (i j : Fin n) :
    unitaryJMatrix R n i j = if (i : ℕ) + (j : ℕ) = n - 1 then (-1 : R) ^ (i : ℕ) else 0 := by rfl

private def finReflect (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - (i : ℕ), by omega⟩
  invFun i := ⟨n - 1 - (i : ℕ), by omega⟩
  left_inv i := by
    ext
    dsimp
    omega
  right_inv i := by
    ext
    dsimp
    omega

private lemma finReflect_involutive (n : ℕ) (i : Fin n) :
    finReflect n (finReflect n i) = i :=
  (finReflect n).left_inv i

private lemma add_eq_sub_one_iff_eq_finReflect {n : ℕ} (i j : Fin n) :
    (i : ℕ) + (j : ℕ) = n - 1 ↔ j = finReflect n i := by
  rw [Fin.ext_iff]
  dsimp [finReflect]
  omega

/-- **Transpose Sign Identity**: $\Phi_n^{\mathsf{T}} = (-1)^{n - 1} \Phi_n$ over every ring $R$. -/
theorem unitaryJMatrix_transpose (R : Type*) [Ring R] (n : ℕ) :
    (unitaryJMatrix R n).transpose = ((-1 : R) ^ (n - 1)) • unitaryJMatrix R n := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, unitaryJMatrix_apply]
  rw [Nat.add_comm (j : ℕ) (i : ℕ)]
  split_ifs with hij
  · rw [← hij, ← zval_parityAsaiSign R ((i : ℕ) + (j : ℕ)), ← zval_parityAsaiSign R (i : ℕ),
      ← zval_parityAsaiSign R (j : ℕ), ← AsaiSign.zval_mul, parityAsaiSign_add]
    have hcancel : parityAsaiSign (i : ℕ) * parityAsaiSign (j : ℕ) * parityAsaiSign (i : ℕ) =
        parityAsaiSign (j : ℕ) := by
      rw [mul_right_comm, AsaiSign.mul_self, AsaiSign.pos_mul]
    rw [hcancel]
  · rw [mul_zero]

/-- **Square Sign Identity**: $\Phi_n^2 = (-1)^{n - 1} I_n$ over every ring $R$. -/
theorem unitaryJMatrix_mul_self (R : Type*) [Ring R] (n : ℕ) :
    unitaryJMatrix R n * unitaryJMatrix R n =
      ((-1 : R) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (finReflect n i)]
  · have hij : (i : ℕ) + (finReflect n i : ℕ) = n - 1 :=
      (add_eq_sub_one_iff_eq_finReflect i (finReflect n i)).mpr rfl
    have hki : (finReflect n i : ℕ) + (k : ℕ) = n - 1 ↔ i = k := by
      rw [add_eq_sub_one_iff_eq_finReflect, finReflect_involutive, eq_comm]
    simp only [unitaryJMatrix_apply, hij, ↓reduceIte, hki, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs with hEq
    · rw [← pow_add, hij, mul_one]
    · rw [mul_zero, mul_zero]
  · intro j _ hj
    have hne : (i : ℕ) + (j : ℕ) ≠ n - 1 :=
      mt (add_eq_sub_one_iff_eq_finReflect i j).mp hj
    simp [unitaryJMatrix_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Orthogonality $\Phi_n \Phi_n^{\mathsf{T}} = I_n$ over every ring $R$. -/
theorem unitaryJMatrix_mul_transpose (R : Type*) [Ring R] (n : ℕ) :
    unitaryJMatrix R n * (unitaryJMatrix R n).transpose = 1 := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (finReflect n i)]
  · have hij : (i : ℕ) + (finReflect n i : ℕ) = n - 1 :=
      (add_eq_sub_one_iff_eq_finReflect i (finReflect n i)).mpr rfl
    have hkj : (k : ℕ) + (finReflect n i : ℕ) = n - 1 ↔ i = k := by
      rw [add_eq_sub_one_iff_eq_finReflect, EmbeddingLike.apply_eq_iff_eq]
    simp only [Matrix.transpose_apply, unitaryJMatrix_apply, hij, ↓reduceIte, hkj,
      Matrix.one_apply]
    split_ifs with hEq
    · subst hEq
      rw [← zval_parityAsaiSign R (i : ℕ), AsaiSign.zval_mul_self]
    · rw [mul_zero]
  · intro j _ hj
    have hne : (i : ℕ) + (j : ℕ) ≠ n - 1 :=
      mt (add_eq_sub_one_iff_eq_finReflect i j).mp hj
    simp [unitaryJMatrix_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Dual orthogonality $\Phi_n^{\mathsf{T}} \Phi_n = I_n$ over every ring $R$. -/
theorem unitaryJMatrix_transpose_mul (R : Type*) [Ring R] (n : ℕ) :
    (unitaryJMatrix R n).transpose * unitaryJMatrix R n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (finReflect n i)]
  · have hji : (finReflect n i : ℕ) + (i : ℕ) = n - 1 := by
      rw [Nat.add_comm]
      exact (add_eq_sub_one_iff_eq_finReflect i (finReflect n i)).mpr rfl
    have hjk : (finReflect n i : ℕ) + (k : ℕ) = n - 1 ↔ i = k := by
      rw [add_eq_sub_one_iff_eq_finReflect, finReflect_involutive, eq_comm]
    simp only [Matrix.transpose_apply, unitaryJMatrix_apply, hji, ↓reduceIte, hjk,
      Matrix.one_apply]
    split_ifs with hEq
    · rw [← zval_parityAsaiSign R (finReflect n i : ℕ), AsaiSign.zval_mul_self]
    · rw [mul_zero]
  · intro j _ hj
    have hne : (j : ℕ) + (i : ℕ) ≠ n - 1 := by
      rw [Nat.add_comm]
      exact mt (add_eq_sub_one_iff_eq_finReflect i j).mp hj
    simp [unitaryJMatrix_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Canonical lift of $\Phi_n$ to $(\mathrm{M}_n(R))^\times$ with inverse $\Phi_n^{\mathsf{T}}$. -/
def unitaryJUnits (R : Type*) [Ring R] (n : ℕ) : (Matrix (Fin n) (Fin n) R)ˣ where
  val := unitaryJMatrix R n
  inv := (unitaryJMatrix R n).transpose
  val_inv := unitaryJMatrix_mul_transpose R n
  inv_val := unitaryJMatrix_transpose_mul R n

/-- $\Phi_n$ is invertible in $\mathrm{M}_n(R)$ for every ring $R$ and $n \in \mathbb{N}$. -/
theorem isUnit_unitaryJMatrix (R : Type*) [Ring R] (n : ℕ) :
    IsUnit (unitaryJMatrix R n) :=
  (unitaryJUnits R n).isUnit

private lemma eq_of_smul_unitaryJMatrix_eq {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n) {c d : R}
    (hEq : c • unitaryJMatrix R n = d • unitaryJMatrix R n) : c = d := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hent := congr_fun (congr_fun hEq i₀) j₀
  have hij : (i₀ : ℕ) + (j₀ : ℕ) = n - 1 := by
    dsimp [i₀, j₀]
    omega
  simpa [unitaryJMatrix_apply, hij, i₀] using hent

/-- **Symmetry Characterization**: for $n \ge 1$ and $2 \ne 0$ in $R$, $\Phi_n$ is symmetric if
and only if $n$ is odd. -/
theorem isSymm_unitaryJMatrix_iff {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n) (h2 : (2 : R) ≠ 0) :
    (unitaryJMatrix R n).IsSymm ↔ Odd n := by
  rw [Matrix.IsSymm, unitaryJMatrix_transpose, ← zval_standardRankSign R n,
    ← standardRankSign_eq_pos_iff hn, ← AsaiSign.zval_eq_one_iff h2]
  constructor
  · intro hEq
    exact eq_of_smul_unitaryJMatrix_eq hn (hEq.trans (one_smul R (unitaryJMatrix R n)).symm)
  · intro hz
    rw [hz, one_smul]

/-- **Skew-Symmetry Characterization**: for $n \ge 1$ and $2 \ne 0$ in $R$,
$\Phi_n^{\mathsf{T}} = -\Phi_n$ if and only if $n$ is even. -/
theorem transpose_unitaryJMatrix_eq_neg_iff {R : Type*} [Ring R] {n : ℕ}
    (hn : 1 ≤ n) (h2 : (2 : R) ≠ 0) :
    (unitaryJMatrix R n).transpose = -unitaryJMatrix R n ↔ Even n := by
  rw [unitaryJMatrix_transpose, ← zval_standardRankSign R n, ← standardRankSign_eq_neg_iff hn]
  have hopp : (standardRankSign n = .neg) ↔ ((standardRankSign n).opp = .pos) := by
    cases standardRankSign n with
    | pos => simp [AsaiSign.opp_pos, AsaiSign.pos_ne_neg, AsaiSign.neg_ne_pos]
    | neg => simp [AsaiSign.opp_neg]
  rw [hopp, ← AsaiSign.zval_eq_one_iff h2, AsaiSign.zval_opp]
  constructor
  · intro hEq
    have hval := eq_of_smul_unitaryJMatrix_eq hn
      (hEq.trans (neg_one_smul R (unitaryJMatrix R n)).symm)
    rw [hval, neg_neg]
  · intro hz
    have hval : (standardRankSign n).zval R = -1 := by
      have hneg := congrArg Neg.neg hz
      simpa using hneg
    rw [hval, neg_one_smul]

/-- **Alternating Form Characterization**: over every nontrivial commutative ring $R$ (including
characteristic $2$) and every $n \in \mathbb{N}$, $v^{\mathsf{T}} \Phi_n v = 0$ for all $v \in R^n$
if and only if $n$ is even. -/
theorem alternating_unitaryJMatrix_iff_even {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (∀ v : Fin n → R, dotProduct v ((unitaryJMatrix R n).mulVec v) = 0) ↔ Even n := by
  have hquad : ∀ v : Fin n → R, dotProduct v ((unitaryJMatrix R n).mulVec v) =
      ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * (v i * v (finReflect n i)) := by
    intro v
    dsimp [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (finReflect n i)]
    · have hij : (i : ℕ) + (finReflect n i : ℕ) = n - 1 :=
        (add_eq_sub_one_iff_eq_finReflect i (finReflect n i)).mpr rfl
      simp only [unitaryJMatrix_apply, hij, ↓reduceIte]
      ring
    · intro j _ hj
      have hne : (i : ℕ) + (j : ℕ) ≠ n - 1 :=
        mt (add_eq_sub_one_iff_eq_finReflect i j).mp hj
      simp [unitaryJMatrix_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  constructor
  · intro halt
    rcases Nat.even_or_odd n with heven | ⟨k, rfl⟩
    · exact heven
    · exfalso
      let m : Fin (2 * k + 1) := ⟨k, by omega⟩
      let v : Fin (2 * k + 1) → R := fun i ↦ if i = m then 1 else 0
      have hv := halt v
      rw [hquad v, Finset.sum_eq_single m] at hv
      · have href : finReflect (2 * k + 1) m = m := by
          ext
          dsimp [finReflect, m]
          omega
        simp only [v, href, ↓reduceIte, mul_one] at hv
        rw [← zval_parityAsaiSign R (m : ℕ)] at hv
        have h1 : (1 : R) = 0 := by
          rw [← AsaiSign.zval_mul_self R (parityAsaiSign (m : ℕ)), hv, mul_zero]
        exact one_ne_zero h1
      · intro i _ hi
        simp [v, hi]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  · rintro ⟨k, rfl⟩ v
    rw [hquad v]
    let S_lo : Finset (Fin (k + k)) :=
      Finset.univ.filter fun i ↦ (i : ℕ) < (finReflect (k + k) i : ℕ)
    let S_hi : Finset (Fin (k + k)) :=
      Finset.univ.filter fun i ↦ (finReflect (k + k) i : ℕ) < (i : ℕ)
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    have huniv : (Finset.univ : Finset (Fin (k + k))) = S_lo ∪ S_hi := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        S_lo, S_hi]
      have hlt_n : (i : ℕ) < k + k := i.isLt
      have href_val : (finReflect (k + k) i : ℕ) = k + k - 1 - (i : ℕ) := rfl
      rw [href_val]
      omega
    rw [huniv, Finset.sum_union hdisj]
    have hbij : (∑ i ∈ S_hi, (-1 : R) ^ (i : ℕ) * (v i * v (finReflect (k + k) i))) =
        ∑ j ∈ S_lo, -((-1 : R) ^ (j : ℕ) * (v j * v (finReflect (k + k) j))) := by
      refine Finset.sum_bij (fun i _ ↦ finReflect (k + k) i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        rw [finReflect_involutive]
        exact ⟨Finset.mem_univ _, hi.2⟩
      · intro i₁ _ i₂ _ hEq
        exact (finReflect (k + k)).injective hEq
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨finReflect (k + k) j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          finReflect_involutive (k + k) j⟩
        rw [finReflect_involutive]
        exact hj.2
      · intro i _
        have hlt_n : (i : ℕ) < k + k := i.isLt
        have hk1 : 1 ≤ k + k := by omega
        have hsum_idx : (i : ℕ) + (finReflect (k + k) i : ℕ) = k + k - 1 :=
          (add_eq_sub_one_iff_eq_finReflect i (finReflect (k + k) i)).mpr rfl
        have hodd : parityAsaiSign (k + k - 1) = .neg := by
          rw [parityAsaiSign_eq_neg_iff]
          exact ⟨k - 1, by omega⟩
        have hsign : (-1 : R) ^ (i : ℕ) = -((-1 : R) ^ (finReflect (k + k) i : ℕ)) := by
          rw [← zval_parityAsaiSign R (i : ℕ), ← zval_parityAsaiSign R (finReflect (k + k) i : ℕ)]
          have hp : parityAsaiSign (i : ℕ) = (parityAsaiSign (finReflect (k + k) i : ℕ)).opp := by
            rw [AsaiSign.opp_eq_neg_mul, ← hodd, ← hsum_idx, parityAsaiSign_add]
            rw [mul_assoc, AsaiSign.mul_self, AsaiSign.mul_pos]
          rw [hp, AsaiSign.zval_opp]
        rw [finReflect_involutive, hsign, mul_comm (v _) (v i)]
        ring
    rw [hbij, ← Finset.sum_add_distrib]
    simp

private def transposeInvUnits {R : Type*} [CommRing R] {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) R)ˣ) : (Matrix (Fin n) (Fin n) R)ˣ where
  val := (↑g⁻¹ : Matrix (Fin n) (Fin n) R).transpose
  inv := (↑g : Matrix (Fin n) (Fin n) R).transpose
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

/-- Unitary $L$-group contragredient outer automorphism $\theta_n(g) :=
\Phi_n (g^{\mathsf{T}})^{-1} \Phi_n^{-1}$ on $\mathrm{GL}_n(R) = (\mathrm{M}_n(R))^\times$. -/
def unitaryLGroupInvolution (R : Type*) [CommRing R] (n : ℕ) :
    (Matrix (Fin n) (Fin n) R)ˣ →* (Matrix (Fin n) (Fin n) R)ˣ where
  toFun g := unitaryJUnits R n * transposeInvUnits g * (unitaryJUnits R n)⁻¹
  map_one' := by
    ext i j
    simp [transposeInvUnits, unitaryJUnits, unitaryJMatrix_mul_transpose]
  map_mul' g₁ g₂ := by
    apply Units.ext
    have hti : (transposeInvUnits (g₁ * g₂) : Matrix (Fin n) (Fin n) R) =
        (transposeInvUnits g₁ : Matrix (Fin n) (Fin n) R) *
          (transposeInvUnits g₂ : Matrix (Fin n) (Fin n) R) := by
      dsimp [transposeInvUnits]
      rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
    simp only [Units.val_mul, hti]
    have hmid : (↑(unitaryJUnits R n)⁻¹ : Matrix (Fin n) (Fin n) R) *
        (unitaryJUnits R n : Matrix (Fin n) (Fin n) R) = 1 := Units.inv_mul (unitaryJUnits R n)
    calc
      (unitaryJUnits R n : Matrix (Fin n) (Fin n) R) *
          ((transposeInvUnits g₁ : Matrix (Fin n) (Fin n) R) *
            (transposeInvUnits g₂ : Matrix (Fin n) (Fin n) R)) *
          (↑(unitaryJUnits R n)⁻¹ : Matrix (Fin n) (Fin n) R)
        = (unitaryJUnits R n : Matrix (Fin n) (Fin n) R) *
            (transposeInvUnits g₁ : Matrix (Fin n) (Fin n) R) *
            ((↑(unitaryJUnits R n)⁻¹ : Matrix (Fin n) (Fin n) R) *
              (unitaryJUnits R n : Matrix (Fin n) (Fin n) R)) *
            (transposeInvUnits g₂ : Matrix (Fin n) (Fin n) R) *
            (↑(unitaryJUnits R n)⁻¹ : Matrix (Fin n) (Fin n) R) := by
              rw [hmid, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- $\theta_n$ is an involution on $(\mathrm{M}_n(R))^\times$: $\theta_n(\theta_n(g)) = g$. -/
theorem unitaryLGroupInvolution_involutive (R : Type*) [CommRing R] (n : ℕ) :
    Function.Involutive (unitaryLGroupInvolution R n) := by
  intro g
  apply Units.ext
  have hinv : ((unitaryLGroupInvolution R n g)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) =
      unitaryLGroupInvolution R n g⁻¹ := (map_inv (unitaryLGroupInvolution R n) g).symm
  change (unitaryJMatrix R n) *
      (((unitaryLGroupInvolution R n g)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) :
        Matrix (Fin n) (Fin n) R).transpose *
      (unitaryJMatrix R n).transpose = (g : Matrix (Fin n) (Fin n) R)
  rw [hinv]
  change unitaryJMatrix R n *
      (unitaryJMatrix R n * (↑g⁻¹⁻¹ : Matrix (Fin n) (Fin n) R).transpose *
        (unitaryJMatrix R n).transpose).transpose *
      (unitaryJMatrix R n).transpose = (g : Matrix (Fin n) (Fin n) R)
  rw [inv_inv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  calc
    unitaryJMatrix R n *
        (unitaryJMatrix R n * ((g : Matrix (Fin n) (Fin n) R) * (unitaryJMatrix R n).transpose)) *
        (unitaryJMatrix R n).transpose
      = (unitaryJMatrix R n * unitaryJMatrix R n) * (g : Matrix (Fin n) (Fin n) R) *
          ((unitaryJMatrix R n * unitaryJMatrix R n).transpose) := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
    _ = (g : Matrix (Fin n) (Fin n) R) := by
          rw [unitaryJMatrix_mul_self, Matrix.transpose_smul, Matrix.transpose_one,
            Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
            ← zval_standardRankSign R n, AsaiSign.zval_mul_self, one_smul]

/-- Every element $(g, \theta_n(g))$ in the diagonal $L$-group embedding fixes $\Phi_n$ under
`splitAsaiMap`. -/
theorem splitAsaiMap_unitaryLGroupInvolution_fixed {R : Type*} [CommRing R] {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    splitAsaiMap (g : Matrix (Fin n) (Fin n) R)
      (unitaryLGroupInvolution R n g : Matrix (Fin n) (Fin n) R) (unitaryJMatrix R n) =
      unitaryJMatrix R n := by
  rw [splitAsaiMap_apply]
  change (g : Matrix (Fin n) (Fin n) R) * unitaryJMatrix R n *
      (unitaryJMatrix R n * (↑g⁻¹ : Matrix (Fin n) (Fin n) R).transpose *
        (unitaryJMatrix R n).transpose).transpose = unitaryJMatrix R n
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  calc
    (g : Matrix (Fin n) (Fin n) R) * unitaryJMatrix R n *
        (unitaryJMatrix R n * ((↑g⁻¹ : Matrix (Fin n) (Fin n) R) *
          (unitaryJMatrix R n).transpose))
      = (g : Matrix (Fin n) (Fin n) R) * (unitaryJMatrix R n * unitaryJMatrix R n) *
          (↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (unitaryJMatrix R n).transpose := by
            simp only [Matrix.mul_assoc]
    _ = unitaryJMatrix R n := by
          rw [unitaryJMatrix_mul_self, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.smul_mul, Units.mul_inv, Matrix.one_mul, unitaryJMatrix_transpose, smul_smul,
            ← zval_standardRankSign R n, AsaiSign.zval_mul_self, one_smul]

/-- Eigenvalue action of $T_\varepsilon(\eta_R I_n)$ on $\Phi_n$ over any commutative ring $R$. -/
theorem inertAsaiMap_unitaryJMatrix_eigen (R : Type*) [CommRing R] (n : ℕ) (ε η : AsaiSign) :
    inertAsaiMap ε (η.zval R • (1 : Matrix (Fin n) (Fin n) R)) (unitaryJMatrix R n) =
      (ε * baseChangeTargetSign η n).zval R • unitaryJMatrix R n := by
  rw [inertAsaiMap_zval_smul, inertAsaiMap_apply, Matrix.one_mul, unitaryJMatrix_transpose,
    ← zval_standardRankSign R n, smul_smul, ← AsaiSign.zval_mul, mul_assoc]
  rfl

/-- **$L$-Group Asai Invariant-Line Sign Dichotomy**: for $n \ge 1$ and $2 \ne 0$ in $R$,
$T_\varepsilon(\eta_R I_n)(\Phi_n) = \Phi_n \iff \varepsilon = \varepsilon_{\mathrm{BC}}(\eta, n)$.
-/
theorem inertAsaiMap_unitaryJMatrix_fixed_iff {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) (h2 : (2 : R) ≠ 0) (ε η : AsaiSign) :
    inertAsaiMap ε (η.zval R • (1 : Matrix (Fin n) (Fin n) R)) (unitaryJMatrix R n) =
        unitaryJMatrix R n ↔
      ε = baseChangeTargetSign η n := by
  rw [inertAsaiMap_unitaryJMatrix_eigen]
  constructor
  · intro hEq
    have hz : (ε * baseChangeTargetSign η n).zval R = 1 :=
      eq_of_smul_unitaryJMatrix_eq hn (hEq.trans (one_smul R (unitaryJMatrix R n)).symm)
    have hpos : ε * baseChangeTargetSign η n = .pos := (AsaiSign.zval_eq_one_iff h2 _).mp hz
    calc
      ε = ε * (baseChangeTargetSign η n * baseChangeTargetSign η n) := by
            rw [AsaiSign.mul_self, AsaiSign.mul_pos]
      _ = (ε * baseChangeTargetSign η n) * baseChangeTargetSign η n :=
            (mul_assoc _ _ _).symm
      _ = baseChangeTargetSign η n := by rw [hpos, AsaiSign.pos_mul]
  · rintro rfl
    rw [AsaiSign.mul_self, AsaiSign.zval_pos, one_smul]

/-! ### 3. Mok's Endoscopic Sign-Cancellation Identity -/

/-- Local endoscopic transfer mode $\eta_i := \eta \cdot \varpi(n - n_i)$ on the $U(n_i)$ factor
of $U(n_1) \times \cdots \times U(n_r) \hookrightarrow U(n)$ (Mok 2015, eq. (2.2.8)). -/
def endoscopicShiftMode (η : AsaiSign) (n n_i : ℕ) : AsaiSign :=
  η * parityAsaiSign (n - n_i)

/-- At $n_i = n$, the endoscopic shift mode is $\eta$ itself. -/
@[scoped simp] theorem endoscopicShiftMode_self (η : AsaiSign) (n : ℕ) :
    endoscopicShiftMode η n n = η := by
  rw [endoscopicShiftMode, Nat.sub_self, parityAsaiSign_zero, AsaiSign.mul_pos]

/-- **Mok's Endoscopic Sign-Cancellation Identity** (Mok 2015, Lemma 2.2.1): for $1 \le n_i \le n$,
$(\eta \cdot (-1)^{n - n_i}) \cdot (-1)^{n_i - 1} = \eta \cdot (-1)^{n - 1}$. -/
theorem endoscopicShiftMode_mul_standardRankSign (η : AsaiSign) {n n_i : ℕ}
    (hpos : 1 ≤ n_i) (hle : n_i ≤ n) :
    endoscopicShiftMode η n n_i * standardRankSign n_i = baseChangeTargetSign η n := by
  dsimp [endoscopicShiftMode, standardRankSign, baseChangeTargetSign]
  rw [mul_assoc, ← parityAsaiSign_add]
  have hsub : n - n_i + (n_i - 1) = n - 1 := by omega
  rw [hsub]

/-- **Uniform Partition Sign Theorem**: across any rank partition $n = \sum_{i=1}^r n_i$ with
$n_i \ge 1$, every endoscopic summand has the ambient rank sign $\eta \cdot (-1)^{n - 1}$. -/
theorem endoscopic_partition_uniform_sign (η : AsaiSign) {r n : ℕ}
    (ranks : Fin r → ℕ) (hpos : ∀ i : Fin r, 1 ≤ ranks i) (hsum : (∑ i : Fin r, ranks i) = n)
    (i : Fin r) :
    baseChangeTargetSign (endoscopicShiftMode η n (ranks i)) (ranks i) =
      baseChangeTargetSign η n := by
  have hle : ranks i ≤ n := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ranks j)) (Finset.mem_univ i)
  exact endoscopicShiftMode_mul_standardRankSign η (hpos i) hle

/-! ### 4. Isobaric Pole-Order Calculus and Mok--Harris--Labesse Parity Descent -/

/-- Axiomatic $L$-function data modeling a conjugate self-dual cuspidal summand $\Pi_i$ of
positive rank $n_i \ge 1$: complex functions modeling $L(s, \Pi_i, \mathrm{As}^\pm)$ and
$L(s, \Pi_i \times \Pi_i^c)$ satisfying local-global factorization, simple-pole conjugate
self-duality, and Shahidi boundary regularity at $s = 1$. -/
structure ConjugateSelfDualSummand where
  /-- Positive rank $n_i \ge 1$ of $\Pi_i$. -/
  rank : ℕ
  /-- Positivity proof $1 \le n_i$. -/
  rank_pos : 1 ≤ rank
  /-- Standard and quadratic-twisted Asai $L$-functions $L(s, \Pi_i, \mathrm{As}^\pm)$. -/
  asaiL : AsaiSign → ℂ → ℂ
  /-- Diagonal conjugate Rankin--Selberg $L$-function $L(s, \Pi_i \times \Pi_i^c)$. -/
  rankinSelbergL : ℂ → ℂ
  /-- Punctured-neighborhood Asai factorization around $s = 1$. -/
  asai_factorization :
    rankinSelbergL =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ] (asaiL .pos * asaiL .neg)
  /-- Conjugate self-duality witness: $L(s, \Pi_i \times \Pi_i^c)$ has a simple pole at $s = 1$. -/
  simple_pole_rankinSelberg : HasSimplePoleAt rankinSelbergL 1
  /-- Shahidi boundary regularity of $L(s, \Pi_i, \mathrm{As}^\pm)$ at $s = 1$. -/
  shahidi_regular : ∀ ε : AsaiSign, HasAtMostSimplePoleAt (asaiL ε) 1

namespace ConjugateSelfDualSummand

/-- Canonical Asai parity sign $\varepsilon(\Pi_i) \in \mathrm{AsaiSign}$ extracted from the
simple-pole dichotomy at $s = 1$. -/
noncomputable def paritySign (S : ConjugateSelfDualSummand) : AsaiSign :=
  (asai_simple_pole_dichotomy S.asai_factorization S.simple_pole_rankinSelberg
    S.shahidi_regular).choose

/-- $L(s, \Pi_i, \mathrm{As}^{\varepsilon(\Pi_i)})$ has a simple pole at $s = 1$. -/
theorem hasSimplePoleAt_paritySign (S : ConjugateSelfDualSummand) :
    HasSimplePoleAt (S.asaiL S.paritySign) 1 :=
  (asai_simple_pole_dichotomy S.asai_factorization S.simple_pole_rankinSelberg
    S.shahidi_regular).choose_spec.1.1

/-- $L(s, \Pi_i, \mathrm{As}^{\mathrm{opp}(\varepsilon(\Pi_i))})$ is holomorphic and nonvanishing
at $s = 1$. -/
theorem isHolomorphicNonzeroAt_opp_paritySign (S : ConjugateSelfDualSummand) :
    IsHolomorphicNonzeroAt (S.asaiL S.paritySign.opp) 1 :=
  (asai_simple_pole_dichotomy S.asai_factorization S.simple_pole_rankinSelberg
    S.shahidi_regular).choose_spec.1.2.1

/-- Any simple pole of $L(s, \Pi_i, \mathrm{As}^\varepsilon)$ at $s = 1$ forces
$\varepsilon(\Pi_i) = \varepsilon$. -/
theorem paritySign_eq_of_hasSimplePoleAt (S : ConjugateSelfDualSummand) {ε : AsaiSign}
    (h : HasSimplePoleAt (S.asaiL ε) 1) : S.paritySign = ε := by
  by_cases hEq : S.paritySign = ε
  · exact hEq
  · exfalso
    have hopp : ε = S.paritySign.opp := AsaiSign.ne_iff_eq_opp.mp (Ne.symm hEq)
    rw [hopp] at h
    exact S.isHolomorphicNonzeroAt_opp_paritySign.not_hasSimplePoleAt h

/-- Exact pole order (`1` if $\varepsilon(\Pi_i) = \nu$, `0` otherwise) of
$L(s, \Pi_i, \mathrm{As}^\nu)$ at $s = 1$. -/
theorem hasPoleOrderAt_asaiL (S : ConjugateSelfDualSummand) (ν : AsaiSign) :
    HasPoleOrderAt (S.asaiL ν) 1 (if S.paritySign = ν then 1 else 0) := by
  by_cases hEq : S.paritySign = ν
  · simp only [hEq, ↓reduceIte, hasPoleOrderAt_one_iff]
    rw [← hEq]
    exact S.hasSimplePoleAt_paritySign
  · simp only [hEq, ↓reduceIte]
    have hopp : ν = S.paritySign.opp := AsaiSign.ne_iff_eq_opp.mp (Ne.symm hEq)
    rw [hopp]
    exact S.isHolomorphicNonzeroAt_opp_paritySign.hasPoleOrderAt_zero

end ConjugateSelfDualSummand

/-- Axiomatic isobaric $L$-function decomposition $\Pi = \Pi_0 \boxplus \cdots \boxplus \Pi_{r-1}$
of $r$ conjugate self-dual summand tuples of total rank $n = \sum_i n_i$, equipped with
holomorphic-nonvanishing off-diagonal factors modeling $L(s, \Pi_i \times \Pi_j^c)$ ($i < j$). -/
structure IsobaricDecomposition (r n : ℕ) where
  /-- Indexed family of conjugate self-dual cuspidal summands $\Pi_0, \dots, \Pi_{r-1}$. -/
  summands : Fin r → ConjugateSelfDualSummand
  /-- Total rank partition $\sum_{i=0}^{r-1} n_i = n$. -/
  rank_sum : (∑ i : Fin r, (summands i).rank) = n
  /-- Off-diagonal Rankin--Selberg $L$-functions $L(s, \Pi_i \times \Pi_j^c)$ for $i < j$. -/
  offDiagL : UpperOffDiagIdx r → ℂ → ℂ
  /-- Pairwise distinctness $\Pi_i \not\cong \Pi_j$: off-diagonal factors are holomorphic and
  nonvanishing at $s = 1$. -/
  offDiag_holomorphic : ∀ p : UpperOffDiagIdx r, IsHolomorphicNonzeroAt (offDiagL p) 1

namespace IsobaricDecomposition

variable {r n : ℕ}

/-- Global isobaric Asai $L$-function $L(s, D, \mathrm{As}^\nu) =
(\prod_i L(s, \Pi_i, \mathrm{As}^\nu)) \prod_{i < j} L(s, \Pi_i \times \Pi_j^c)$. -/
noncomputable def totalAsaiL (D : IsobaricDecomposition r n) (ν : AsaiSign) : ℂ → ℂ :=
  fun s ↦ (∏ i : Fin r, (D.summands i).asaiL ν s) * ∏ p : UpperOffDiagIdx r, D.offDiagL p s

/-- Global isobaric Rankin--Selberg $L$-function $L(s, D \times D^c) =
(\prod_i L(s, \Pi_i \times \Pi_i^c)) \prod_{i < j} L(s, \Pi_i \times \Pi_j^c)^2$. -/
noncomputable def totalRankinSelbergL (D : IsobaricDecomposition r n) : ℂ → ℂ :=
  fun s ↦ (∏ i : Fin r, (D.summands i).rankinSelbergL s) *
    ∏ p : UpperOffDiagIdx r, D.offDiagL p s ^ 2

/-- Number of summands $0 \le i < r$ whose canonical parity sign equals $\nu$. -/
noncomputable def signCount (D : IsobaricDecomposition r n) (ν : AsaiSign) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ (D.summands i).paritySign = ν).card

/-- Per-summand endoscopic $\eta$-parity-sign compatibility predicate on an axiomatic isobaric
decomposition: each summand $\Pi_i$ has parity sign matching the shifted $U(n_i)$ target sign for
mode $\eta_i = \eta \cdot \varpi(n - n_i)$. This formalizes the parity-sign compatibility
criterion of endoscopic base change from $U(n)$ on abstract $L$-function tuples, rather than
constructing an automorphic base-change transfer from $U(n)$. -/
def IsEndoscopicBaseChange (D : IsobaricDecomposition r n) (η : AsaiSign) : Prop :=
  ∀ i : Fin r,
    (D.summands i).paritySign =
      baseChangeTargetSign (endoscopicShiftMode η n (D.summands i).rank) (D.summands i).rank

private lemma eventuallyEq_finset_prod {ι : Type*} (I : Finset ι) {l : Filter ℂ}
    {F G : ι → ℂ → ℂ} (hFG : ∀ i ∈ I, F i =ᶠ[l] G i) :
    (fun s ↦ ∏ i ∈ I, F i s) =ᶠ[l] (fun s ↦ ∏ i ∈ I, G i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact Filter.EventuallyEq.rfl
  | @insert a J ha ih =>
    filter_upwards [hFG a (Finset.mem_insert_self a J),
      ih fun i hi ↦ hFG i (Finset.mem_insert_of_mem hi)] with s hsa hsJ
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hsa, hsJ]

/-- Global punctured-neighborhood factorization
$L(s, D \times D^c) = L(s, D, \mathrm{As}^+) \cdot L(s, D, \mathrm{As}^-)$ around $s = 1$. -/
theorem totalRankinSelbergL_eventuallyEq_mul (D : IsobaricDecomposition r n) :
    D.totalRankinSelbergL =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ]
      (D.totalAsaiL .pos * D.totalAsaiL .neg) := by
  filter_upwards [eventuallyEq_finset_prod Finset.univ fun i _ ↦
    (D.summands i).asai_factorization] with s hs
  dsimp [totalRankinSelbergL, totalAsaiL]
  simp only [Pi.mul_apply] at hs
  rw [hs, Finset.prod_mul_distrib]
  have hoff : (∏ p : UpperOffDiagIdx r, D.offDiagL p s ^ 2) =
      (∏ p : UpperOffDiagIdx r, D.offDiagL p s) * ∏ p : UpperOffDiagIdx r, D.offDiagL p s := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ sq (D.offDiagL p s)
  rw [hoff]
  ring

/-- **Isobaric Asai Pole-Order Theorem**: $L(s, D, \mathrm{As}^\nu)$ has exact Laurent pole order
`D.signCount ν` at $s = 1$. -/
theorem hasPoleOrderAt_totalAsaiL (D : IsobaricDecomposition r n) (ν : AsaiSign) :
    HasPoleOrderAt (D.totalAsaiL ν) 1 (D.signCount ν) := by
  have hdiag : HasPoleOrderAt (fun s ↦ ∏ i : Fin r, (D.summands i).asaiL ν s) 1
      (D.signCount ν) := by
    have hprod := HasPoleOrderAt.finset_prod (Finset.univ : Finset (Fin r))
      (fun i _ ↦ (D.summands i).hasPoleOrderAt_asaiL ν)
    have hsum : (∑ i : Fin r, if (D.summands i).paritySign = ν then 1 else 0) = D.signCount ν := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, mul_one, add_zero]
      rfl
    rw [hsum] at hprod
    exact hprod
  have hoff_hol : IsHolomorphicNonzeroAt (fun s ↦ ∏ p : UpperOffDiagIdx r, D.offDiagL p s) 1 :=
    IsHolomorphicNonzeroAt.finset_prod Finset.univ fun p _ ↦ D.offDiag_holomorphic p
  have hmul := hdiag.mul hoff_hol.hasPoleOrderAt_zero
  rw [Nat.add_zero] at hmul
  exact hmul

/-- Partition of summands by sign: `D.signCount .pos + D.signCount .neg = r`. -/
theorem signCount_pos_add_neg (D : IsobaricDecomposition r n) :
    D.signCount .pos + D.signCount .neg = r := by
  let S_pos := Finset.univ.filter fun i : Fin r ↦ (D.summands i).paritySign = .pos
  let S_neg := Finset.univ.filter fun i : Fin r ↦ (D.summands i).paritySign = .neg
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact AsaiSign.pos_ne_neg (h1.2.symm.trans h2.2)
  have huniv : S_pos ∪ S_neg = (Finset.univ : Finset (Fin r)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S_pos, S_neg]
    cases (D.summands i).paritySign with
    | pos => exact Or.inl rfl
    | neg => exact Or.inr rfl
  change S_pos.card + S_neg.card = r
  rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]

/-- Sign-count partition for any $\nu \in \mathrm{AsaiSign}$:
`D.signCount ν + D.signCount ν.opp = r`. -/
theorem signCount_add_opp (D : IsobaricDecomposition r n) (ν : AsaiSign) :
    D.signCount ν + D.signCount ν.opp = r := by
  cases ν with
  | pos =>
    rw [AsaiSign.opp_pos]
    exact D.signCount_pos_add_neg
  | neg => rw [AsaiSign.opp_neg, add_comm, D.signCount_pos_add_neg]

/-- **Isobaric Rankin--Selberg Pole-Order Theorem**: $L(s, D \times D^c)$ has exact Laurent pole
order $r$ at $s = 1$. -/
theorem hasPoleOrderAt_totalRankinSelbergL (D : IsobaricDecomposition r n) :
    HasPoleOrderAt D.totalRankinSelbergL 1 r := by
  have hprod := (D.hasPoleOrderAt_totalAsaiL .pos).mul (D.hasPoleOrderAt_totalAsaiL .neg)
  rw [D.signCount_pos_add_neg] at hprod
  exact hprod.congr_nhdsWithin D.totalRankinSelbergL_eventuallyEq_mul.symm

/-- $L(s, D, \mathrm{As}^\nu)$ is holomorphic and nonvanishing at $s = 1$ if and only if
`D.signCount ν = 0`. -/
theorem isHolomorphicNonzeroAt_totalAsaiL_iff_signCount_eq_zero
    (D : IsobaricDecomposition r n) (ν : AsaiSign) :
    IsHolomorphicNonzeroAt (D.totalAsaiL ν) 1 ↔ D.signCount ν = 0 := by
  constructor
  · intro hhol
    exact (D.hasPoleOrderAt_totalAsaiL ν).unique hhol.hasPoleOrderAt_zero
  · intro hzero
    have hempty : (Finset.univ.filter fun i : Fin r ↦ (D.summands i).paritySign = ν) = ∅ :=
      Finset.card_eq_zero.mp hzero
    have hdiag_hol : IsHolomorphicNonzeroAt (fun s ↦ ∏ i : Fin r, (D.summands i).asaiL ν s) 1 := by
      refine IsHolomorphicNonzeroAt.finset_prod Finset.univ fun i _ ↦ ?_
      have hne : (D.summands i).paritySign ≠ ν := fun hEq ↦ by
        have hmem : i ∈ (Finset.univ.filter fun j : Fin r ↦ (D.summands j).paritySign = ν) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
      have hopp : ν = (D.summands i).paritySign.opp := AsaiSign.ne_iff_eq_opp.mp (Ne.symm hne)
      rw [hopp]
      exact (D.summands i).isHolomorphicNonzeroAt_opp_paritySign
    have hoff_hol : IsHolomorphicNonzeroAt (fun s ↦ ∏ p : UpperOffDiagIdx r, D.offDiagL p s) 1 :=
      IsHolomorphicNonzeroAt.finset_prod Finset.univ fun p _ ↦ D.offDiag_holomorphic p
    exact hdiag_hol.mul hoff_hol

/-- **Uniform Sign Equivalence**: per-summand endoscopic $\eta$-parity-sign compatibility holds
if and only if every summand $\Pi_i$ has parity sign $\varepsilon_{\mathrm{BC}}(\eta, n) =
\eta \cdot (-1)^{n - 1}$. -/
theorem isEndoscopicBaseChange_iff_forall_sign (D : IsobaricDecomposition r n) (η : AsaiSign) :
    D.IsEndoscopicBaseChange η ↔
      ∀ i : Fin r, (D.summands i).paritySign = baseChangeTargetSign η n := by
  refine forall_congr' fun i ↦ ?_
  rw [endoscopic_partition_uniform_sign η (fun j ↦ (D.summands j).rank)
    (fun j ↦ (D.summands j).rank_pos) D.rank_sum i]

private lemma forall_paritySign_eq_iff_signCount_eq (D : IsobaricDecomposition r n) (ν : AsaiSign) :
    (∀ i : Fin r, (D.summands i).paritySign = ν) ↔ D.signCount ν = r := by
  constructor
  · intro hall
    have hfilt :
        (Finset.univ.filter fun i : Fin r ↦ (D.summands i).paritySign = ν) = Finset.univ := by
      ext i
      simp [hall i]
    dsimp [signCount]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · intro hcard i
    have hle : (Finset.univ : Finset (Fin r)).card ≤ D.signCount ν := by
      rw [Finset.card_univ, Fintype.card_fin, hcard]
    have huniv : (Finset.univ.filter fun j : Fin r ↦ (D.summands j).paritySign = ν) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hle
    have hmem : i ∈ (Finset.univ.filter fun j : Fin r ↦ (D.summands j).paritySign = ν) := by
      rw [huniv]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2

/-- **Target Pole-Order Equivalence**: per-summand endoscopic $\eta$-parity-sign compatibility
holds if and only if $L(s, D, \mathrm{As}^{\varepsilon_{\mathrm{BC}}(\eta, n)})$ has pole order
$r$ at $s = 1$. -/
theorem isEndoscopicBaseChange_iff_poleOrder_target (D : IsobaricDecomposition r n) (η : AsaiSign) :
    D.IsEndoscopicBaseChange η ↔
      HasPoleOrderAt (D.totalAsaiL (baseChangeTargetSign η n)) 1 r := by
  rw [D.isEndoscopicBaseChange_iff_forall_sign, D.forall_paritySign_eq_iff_signCount_eq]
  constructor
  · intro hEq
    have h := D.hasPoleOrderAt_totalAsaiL (baseChangeTargetSign η n)
    rw [hEq] at h
    exact h
  · intro hpole
    exact (D.hasPoleOrderAt_totalAsaiL (baseChangeTargetSign η n)).unique hpole

/-- **Opposite-Sign Holomorphy Equivalence**: per-summand endoscopic $\eta$-parity-sign
compatibility holds if and only if
$L(s, D, \mathrm{As}^{\mathrm{opp}(\varepsilon_{\mathrm{BC}}(\eta, n))})$ is holomorphic and
nonvanishing at $s = 1$. -/
theorem isEndoscopicBaseChange_iff_holomorphic_opp (D : IsobaricDecomposition r n) (η : AsaiSign) :
    D.IsEndoscopicBaseChange η ↔
      IsHolomorphicNonzeroAt (D.totalAsaiL (baseChangeTargetSign η n).opp) 1 := by
  rw [D.isEndoscopicBaseChange_iff_forall_sign, D.forall_paritySign_eq_iff_signCount_eq,
    D.isHolomorphicNonzeroAt_totalAsaiL_iff_signCount_eq_zero]
  have hsum := D.signCount_add_opp (baseChangeTargetSign η n)
  omega

/-- **Standard Endoscopic Parity-Sign Dichotomy ($\eta = \mathrm{pos}$)**: on axiomatic isobaric
$L$-function data, characterizes per-summand standard parity-sign compatibility (modeling the
Mok--Harris--Labesse standard cyclic base-change criterion) via uniform signs, order-$r$ poles,
and opposite-sign holomorphy. -/
theorem standard_baseChange_dichotomy (D : IsobaricDecomposition r n) :
    (D.IsEndoscopicBaseChange .pos ↔
        ∀ i : Fin r, (D.summands i).paritySign = standardRankSign n) ∧
      (D.IsEndoscopicBaseChange .pos ↔
        HasPoleOrderAt (D.totalAsaiL (standardRankSign n)) 1 r) ∧
      (D.IsEndoscopicBaseChange .pos ↔
        IsHolomorphicNonzeroAt (D.totalAsaiL (twistedRankSign n)) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [baseChangeTargetSign_pos] using D.isEndoscopicBaseChange_iff_forall_sign .pos
  · simpa only [baseChangeTargetSign_pos] using D.isEndoscopicBaseChange_iff_poleOrder_target .pos
  · simpa only [baseChangeTargetSign_pos, opp_standardRankSign] using
      D.isEndoscopicBaseChange_iff_holomorphic_opp .pos

/-- **$\kappa$-Twisted Endoscopic Parity-Sign Dichotomy ($\eta = \mathrm{neg}$)**: on axiomatic
isobaric $L$-function data, characterizes per-summand $\kappa$-twisted parity-sign compatibility
(modeling the Mok--Harris--Labesse $\kappa$-twisted cyclic base-change criterion) via uniform
signs, order-$r$ poles, and opposite-sign holomorphy. -/
theorem twisted_baseChange_dichotomy (D : IsobaricDecomposition r n) :
    (D.IsEndoscopicBaseChange .neg ↔
        ∀ i : Fin r, (D.summands i).paritySign = twistedRankSign n) ∧
      (D.IsEndoscopicBaseChange .neg ↔
        HasPoleOrderAt (D.totalAsaiL (twistedRankSign n)) 1 r) ∧
      (D.IsEndoscopicBaseChange .neg ↔
        IsHolomorphicNonzeroAt (D.totalAsaiL (standardRankSign n)) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [baseChangeTargetSign_neg] using D.isEndoscopicBaseChange_iff_forall_sign .neg
  · simpa only [baseChangeTargetSign_neg] using D.isEndoscopicBaseChange_iff_poleOrder_target .neg
  · simpa only [baseChangeTargetSign_neg, opp_twistedRankSign] using
      D.isEndoscopicBaseChange_iff_holomorphic_opp .neg

/-- **Disjointness of Standard and $\kappa$-Twisted Parity-Sign Compatibility**: for $r \ge 1$, no
axiomatic isobaric decomposition satisfies both standard and $\kappa$-twisted endoscopic
parity-sign compatibility. -/
theorem not_standard_and_twisted_baseChange (D : IsobaricDecomposition r n) (hr : 1 ≤ r) :
    ¬ (D.IsEndoscopicBaseChange .pos ∧ D.IsEndoscopicBaseChange .neg) := by
  rintro ⟨hstd, htw⟩
  let i₀ : Fin r := ⟨0, hr⟩
  have h1 := (D.isEndoscopicBaseChange_iff_forall_sign .pos).mp hstd i₀
  have h2 := (D.isEndoscopicBaseChange_iff_forall_sign .neg).mp htw i₀
  rw [baseChangeTargetSign_pos] at h1
  rw [baseChangeTargetSign_neg, h1] at h2
  exact AsaiSign.opp_ne_self (standardRankSign n) h2.symm

/-- **Single-Summand Exhaustiveness ($r = 1$)**: every single-summand axiomatic decomposition
satisfies endoscopic parity-sign compatibility for a unique mode $\eta \in \mathrm{AsaiSign}$. -/
theorem cuspidal_baseChange_exclusive_dichotomy (D : IsobaricDecomposition 1 n) :
    ∃! η : AsaiSign, D.IsEndoscopicBaseChange η := by
  by_cases hEq : (D.summands 0).paritySign = standardRankSign n
  · have hpos : D.IsEndoscopicBaseChange .pos := by
      rw [D.isEndoscopicBaseChange_iff_forall_sign, baseChangeTargetSign_pos]
      intro i
      fin_cases i
      exact hEq
    refine ⟨.pos, hpos, fun η hη ↦ ?_⟩
    cases η with
    | pos => rfl
    | neg => exact absurd ⟨hpos, hη⟩ (D.not_standard_and_twisted_baseChange le_rfl)
  · have htw_eq : (D.summands 0).paritySign = twistedRankSign n :=
      AsaiSign.ne_iff_eq_opp.mp hEq
    have hneg : D.IsEndoscopicBaseChange .neg := by
      rw [D.isEndoscopicBaseChange_iff_forall_sign, baseChangeTargetSign_neg]
      intro i
      fin_cases i
      exact htw_eq
    refine ⟨.neg, hneg, fun η hη ↦ ?_⟩
    cases η with
    | pos => exact absurd ⟨hη, hneg⟩ (D.not_standard_and_twisted_baseChange le_rfl)
    | neg => rfl

/-- **Mixed-Sign Obstruction ($r \ge 2$)**: if two summands have opposite parity signs, endoscopic
parity-sign compatibility fails for both modes $\eta$ and both $L(s, D, \mathrm{As}^\pm)$ have
positive-order poles at $s = 1$. -/
theorem not_baseChange_of_mixed_signs (D : IsobaricDecomposition r n) {i j : Fin r}
    (hmix : (D.summands i).paritySign ≠ (D.summands j).paritySign) :
    (∀ η : AsaiSign, ¬ D.IsEndoscopicBaseChange η) ∧
      1 ≤ D.signCount .pos ∧
      1 ≤ D.signCount .neg ∧
      HasPoleOrderAt (D.totalAsaiL .pos) 1 (D.signCount .pos) ∧
      HasPoleOrderAt (D.totalAsaiL .neg) 1 (D.signCount .neg) := by
  have hnot_BC : ∀ η : AsaiSign, ¬ D.IsEndoscopicBaseChange η := fun η hBC ↦ by
    have hall := (D.isEndoscopicBaseChange_iff_forall_sign η).mp hBC
    exact hmix ((hall i).trans (hall j).symm)
  have hcounts : 1 ≤ D.signCount .pos ∧ 1 ≤ D.signCount .neg := by
    cases hi : (D.summands i).paritySign with
    | pos =>
      have hj : (D.summands j).paritySign = .neg := by
        cases hjs : (D.summands j).paritySign with
        | pos => exact absurd (hi.trans hjs.symm) hmix
        | neg => rfl
      refine ⟨Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩,
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩⟩
    | neg =>
      have hj : (D.summands j).paritySign = .pos := by
        cases hjs : (D.summands j).paritySign with
        | pos => rfl
        | neg => exact absurd (hi.trans hjs.symm) hmix
      refine ⟨Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩,
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  exact ⟨hnot_BC, hcounts.1, hcounts.2, D.hasPoleOrderAt_totalAsaiL .pos,
    D.hasPoleOrderAt_totalAsaiL .neg⟩

/-- **Central Character Restriction Parity Product Law**: under endoscopic $\eta$-parity-sign
compatibility, $\prod_{i=0}^{r-1} \varepsilon(\Pi_i) = (\eta \cdot (-1)^{n - 1})^r$. -/
theorem centralChar_parity_prod_eq (D : IsobaricDecomposition r n) {η : AsaiSign}
    (hBC : D.IsEndoscopicBaseChange η) :
    (∏ i : Fin r, (D.summands i).paritySign) = baseChangeTargetSign η n ^ r ∧
      (∏ i : Fin r, ((D.summands i).paritySign).zval ℤ) =
        (η.zval ℤ * (-1 : ℤ) ^ (n - 1)) ^ r := by
  have hall := (D.isEndoscopicBaseChange_iff_forall_sign η).mp hBC
  constructor
  · simp_rw [hall]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hz : ∀ i : Fin r, ((D.summands i).paritySign).zval ℤ =
        η.zval ℤ * (-1 : ℤ) ^ (n - 1) := fun i ↦ by
      rw [hall i, baseChangeTargetSign, AsaiSign.zval_mul, zval_standardRankSign]
    simp_rw [hz]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end IsobaricDecomposition

/-! ### 5. Concrete Cuspidal/Endoscopic Ground Producers and Sharpness Counterexamples -/

/-- Canonical complex rational producer of a conjugate self-dual cuspidal summand of rank $m \ge 1$
and prescribed Asai parity sign $\varepsilon \in \mathrm{AsaiSign}$. -/
noncomputable def cuspidalSummandOfRankSign (m : ℕ) (hm : 1 ≤ m) (ε : AsaiSign) :
    ConjugateSelfDualSummand where
  rank := m
  rank_pos := hm
  asaiL ν := gl1UntwistedAsaiL (ε * ν)
  rankinSelbergL := gl1UntwistedRankinSelbergL
  asai_factorization := by
    have hbase := exists_gl1_untwisted_pos_pole_dichotomy.1
    cases ε with
    | pos => simpa only [AsaiSign.pos_mul] using hbase
    | neg =>
      simpa only [AsaiSign.neg_mul_pos, AsaiSign.neg_mul_neg,
        mul_comm (gl1UntwistedAsaiL .pos) (gl1UntwistedAsaiL .neg)] using hbase
  simple_pole_rankinSelberg := exists_gl1_untwisted_pos_pole_dichotomy.2.1
  shahidi_regular ν := exists_gl1_untwisted_pos_pole_dichotomy.2.2.1 (ε * ν)

/-- The canonical producer `cuspidalSummandOfRankSign m hm ε` has `paritySign = ε`. -/
@[scoped simp] theorem paritySign_cuspidalSummandOfRankSign (m : ℕ) (hm : 1 ≤ m) (ε : AsaiSign) :
    (cuspidalSummandOfRankSign m hm ε).paritySign = ε := by
  apply (cuspidalSummandOfRankSign m hm ε).paritySign_eq_of_hasSimplePoleAt
  change HasSimplePoleAt (gl1UntwistedAsaiL (ε * ε)) 1
  rw [AsaiSign.mul_self, hasSimplePoleAt_iff]
  exact ⟨1, exists_gl1_untwisted_pos_pole_dichotomy.2.2.2.1⟩

/-- Transcendental exponential Euler producer of a conjugate self-dual cuspidal summand of rank
$m \ge 1$ and prescribed Asai parity sign $\varepsilon \in \mathrm{AsaiSign}$. -/
noncomputable def twistedEulerSummandOfRankSign (m : ℕ) (hm : 1 ≤ m) (ε : AsaiSign) :
    ConjugateSelfDualSummand where
  rank := m
  rank_pos := hm
  asaiL ν := gl1TwistedEulerAsaiL (ε.opp * ν)
  rankinSelbergL := gl1TwistedEulerRankinSelbergL
  asai_factorization := by
    have hbase := exists_gl1_twisted_euler_neg_pole_dichotomy.1
    cases ε with
    | pos =>
      simpa only [AsaiSign.opp_pos, AsaiSign.neg_mul_pos, AsaiSign.neg_mul_neg,
        mul_comm (gl1TwistedEulerAsaiL .pos) (gl1TwistedEulerAsaiL .neg)] using hbase
    | neg => simpa only [AsaiSign.opp_neg, AsaiSign.pos_mul] using hbase
  simple_pole_rankinSelberg := exists_gl1_twisted_euler_neg_pole_dichotomy.2.1
  shahidi_regular ν := exists_gl1_twisted_euler_neg_pole_dichotomy.2.2.1 (ε.opp * ν)

/-- The transcendental producer `twistedEulerSummandOfRankSign m hm ε` has `paritySign = ε`. -/
@[scoped simp] theorem paritySign_twistedEulerSummandOfRankSign
    (m : ℕ) (hm : 1 ≤ m) (ε : AsaiSign) :
    (twistedEulerSummandOfRankSign m hm ε).paritySign = ε := by
  apply (twistedEulerSummandOfRankSign m hm ε).paritySign_eq_of_hasSimplePoleAt
  change HasSimplePoleAt (gl1TwistedEulerAsaiL (ε.opp * ε)) 1
  have hopp_mul : ε.opp * ε = .neg := by
    rw [AsaiSign.opp_eq_neg_mul, mul_assoc, AsaiSign.mul_self, AsaiSign.mul_pos]
  rw [hopp_mul, hasSimplePoleAt_iff]
  exact ⟨1, exists_gl1_twisted_euler_neg_pole_dichotomy.2.2.2.2.1⟩

/-- Canonical $r = 1$ cuspidal isobaric decomposition of rank $n \ge 1$ descending to $U(n)$ via
mode $\eta \in \mathrm{AsaiSign}$. -/
noncomputable def cuspidalIsobaricOfRankSign (n : ℕ) (hn : 1 ≤ n) (η : AsaiSign) :
    IsobaricDecomposition 1 n where
  summands _ := cuspidalSummandOfRankSign n hn (baseChangeTargetSign η n)
  rank_sum := by
    rw [Fin.sum_univ_one]
    rfl
  offDiagL _ s := (s + 2)⁻¹
  offDiag_holomorphic _ := isHolomorphicNonzeroAt_add_inv_one (by norm_num)

/-- **Ground Producer 1 ($r = 1$ Odd-Rank, Even-Rank Standard, and $\kappa$-Twisted Cuspidal Base
Change)**: for $n = 3$ (odd), standard base change from $U(3)$ has a simple pole at $\mathrm{As}^+$
and is holomorphic at $\mathrm{As}^-$, whereas for $n = 2$ (even), standard base change from $U(2)$
has a simple pole at $\mathrm{As}^-$ and is holomorphic at $\mathrm{As}^+$, and $\kappa$-twisted
base change from $U(2)$ flips the simple pole to $\mathrm{As}^+$ and holomorphy to $\mathrm{As}^-$.
-/
theorem exists_cuspidal_odd_and_even_baseChange_producers :
    let D3 := cuspidalIsobaricOfRankSign 3 (by omega) .pos
    let D2 := cuspidalIsobaricOfRankSign 2 (by omega) .pos
    let D2tw := cuspidalIsobaricOfRankSign 2 (by omega) .neg
    D3.IsEndoscopicBaseChange .pos ∧
      HasSimplePoleAt (D3.totalAsaiL .pos) 1 ∧
      IsHolomorphicNonzeroAt (D3.totalAsaiL .neg) 1 ∧
      D2.IsEndoscopicBaseChange .pos ∧
      HasSimplePoleAt (D2.totalAsaiL .neg) 1 ∧
      IsHolomorphicNonzeroAt (D2.totalAsaiL .pos) 1 ∧
      D2tw.IsEndoscopicBaseChange .neg ∧
      HasSimplePoleAt (D2tw.totalAsaiL .pos) 1 ∧
      IsHolomorphicNonzeroAt (D2tw.totalAsaiL .neg) 1 := by
  dsimp only
  let D3 := cuspidalIsobaricOfRankSign 3 (by omega) .pos
  let D2 := cuspidalIsobaricOfRankSign 2 (by omega) .pos
  let D2tw := cuspidalIsobaricOfRankSign 2 (by omega) .neg
  have hBC3 : D3.IsEndoscopicBaseChange .pos := by
    rw [D3.isEndoscopicBaseChange_iff_forall_sign]
    intro i
    fin_cases i
    exact paritySign_cuspidalSummandOfRankSign 3 (by omega) _
  have hBC2 : D2.IsEndoscopicBaseChange .pos := by
    rw [D2.isEndoscopicBaseChange_iff_forall_sign]
    intro i
    fin_cases i
    exact paritySign_cuspidalSummandOfRankSign 2 (by omega) _
  have hBC2tw : D2tw.IsEndoscopicBaseChange .neg := by
    rw [D2tw.isEndoscopicBaseChange_iff_forall_sign]
    intro i
    fin_cases i
    exact paritySign_cuspidalSummandOfRankSign 2 (by omega) _
  have hs3 : standardRankSign 3 = .pos := (standardRankSign_eq_pos_iff (by omega)).mpr ⟨1, rfl⟩
  have ht3 : twistedRankSign 3 = .neg := by rw [twistedRankSign, hs3, AsaiSign.opp_pos]
  have hs2 : standardRankSign 2 = .neg := (standardRankSign_eq_neg_iff (by omega)).mpr ⟨1, rfl⟩
  have ht2 : twistedRankSign 2 = .pos := by rw [twistedRankSign, hs2, AsaiSign.opp_neg]
  have hp3 := (D3.standard_baseChange_dichotomy.2.1).mp hBC3
  have hh3 := (D3.standard_baseChange_dichotomy.2.2).mp hBC3
  have hp2 := (D2.standard_baseChange_dichotomy.2.1).mp hBC2
  have hh2 := (D2.standard_baseChange_dichotomy.2.2).mp hBC2
  have hp2tw := (D2tw.twisted_baseChange_dichotomy.2.1).mp hBC2tw
  have hh2tw := (D2tw.twisted_baseChange_dichotomy.2.2).mp hBC2tw
  rw [hs3, hasPoleOrderAt_one_iff] at hp3
  rw [ht3] at hh3
  rw [hs2, hasPoleOrderAt_one_iff] at hp2
  rw [ht2] at hh2
  rw [ht2, hasPoleOrderAt_one_iff] at hp2tw
  rw [hs2] at hh2tw
  exact ⟨hBC3, hp3, hh3, hBC2, hp2, hh2, hBC2tw, hp2tw, hh2tw⟩

/-- **Ground Producer 2A (Endoscopic $U(1) \times U(1) \hookrightarrow U(2)$)**: two genuinely
distinct rank-$1$ summands (rational polar vs.\ transcendental exponential Euler) carrying
$\kappa$-twisted endoscopic shifts $\eta_0 = \eta_1 = \mathrm{neg}$. -/
noncomputable def endoscopicU1U1ToU2 : IsobaricDecomposition 2 2 where
  summands i := if i = 0 then cuspidalSummandOfRankSign 1 le_rfl .neg
    else twistedEulerSummandOfRankSign 1 le_rfl .neg
  rank_sum := by
    rw [Fin.sum_univ_two]
    rfl
  offDiagL _ s := (s + 2)⁻¹
  offDiag_holomorphic _ := isHolomorphicNonzeroAt_add_inv_one (by norm_num)

/-- Endoscopic transfer $U(1) \times U(1) \hookrightarrow U(2)$ has distinct summands and descends
via standard base change to $U(2)$, producing a double pole at $\mathrm{As}^-$ and holomorphy at
$\mathrm{As}^+$. -/
theorem endoscopicU1U1ToU2_standard_descent :
    endoscopicShiftMode .pos 2 1 = .neg ∧
      endoscopicU1U1ToU2.summands 0 ≠ endoscopicU1U1ToU2.summands 1 ∧
      endoscopicU1U1ToU2.IsEndoscopicBaseChange .pos ∧
      HasPoleOrderAt (endoscopicU1U1ToU2.totalAsaiL .neg) 1 2 ∧
      IsHolomorphicNonzeroAt (endoscopicU1U1ToU2.totalAsaiL .pos) 1 ∧
      HasPoleOrderAt endoscopicU1U1ToU2.totalRankinSelbergL 1 2 := by
  have hshift : endoscopicShiftMode .pos 2 1 = .neg := by
    rw [endoscopicShiftMode, AsaiSign.pos_mul]
    exact parityAsaiSign_one
  have hdist : endoscopicU1U1ToU2.summands 0 ≠ endoscopicU1U1ToU2.summands 1 := fun hEq ↦ by
    have hval := congr_fun (congr_fun (congrArg ConjugateSelfDualSummand.asaiL hEq) .neg) 2
    have hlhs : (endoscopicU1U1ToU2.summands 0).asaiL .neg 2 = 1 := by
      dsimp [endoscopicU1U1ToU2, cuspidalSummandOfRankSign]
      rw [AsaiSign.neg_mul_neg, gl1UntwistedAsaiL_pos_apply]
      norm_num
    have hrhs : (endoscopicU1U1ToU2.summands 1).asaiL .neg 2 =
        (1 - Complex.exp (1 - (2 : ℂ)))⁻¹ := by
      dsimp [endoscopicU1U1ToU2, twistedEulerSummandOfRankSign]
      rw [AsaiSign.opp_neg, AsaiSign.pos_mul, gl1TwistedEulerAsaiL_neg_apply]
    rw [hlhs, hrhs] at hval
    have hinv := congrArg Inv.inv hval
    rw [inv_one, inv_inv] at hinv
    have hexp_zero : Complex.exp (1 - (2 : ℂ)) = 0 := by
      have hsub := congrArg ((1 : ℂ) - ·) hinv
      simpa using hsub.symm
    exact Complex.exp_ne_zero (1 - (2 : ℂ)) hexp_zero
  have hs2 : standardRankSign 2 = .neg := (standardRankSign_eq_neg_iff (by omega)).mpr ⟨1, rfl⟩
  have ht2 : twistedRankSign 2 = .pos := by rw [twistedRankSign, hs2, AsaiSign.opp_neg]
  have hBC : endoscopicU1U1ToU2.IsEndoscopicBaseChange .pos := by
    rw [endoscopicU1U1ToU2.isEndoscopicBaseChange_iff_forall_sign, baseChangeTargetSign_pos, hs2]
    intro i
    fin_cases i
    · exact paritySign_cuspidalSummandOfRankSign 1 le_rfl .neg
    · exact paritySign_twistedEulerSummandOfRankSign 1 le_rfl .neg
  have hp := (endoscopicU1U1ToU2.standard_baseChange_dichotomy.2.1).mp hBC
  have hh := (endoscopicU1U1ToU2.standard_baseChange_dichotomy.2.2).mp hBC
  rw [hs2] at hp
  rw [ht2] at hh
  exact ⟨hshift, hdist, hBC, hp, hh, endoscopicU1U1ToU2.hasPoleOrderAt_totalRankinSelbergL⟩

/-- **Ground Producer 2B (Endoscopic $U(1) \times U(2) \hookrightarrow U(3)$)**: rank-$1$ summand
with untwisted shift $\eta_0 = \mathrm{pos}$ and rank-$2$ summand with $\kappa$-twisted shift
$\eta_1 = \mathrm{neg}$, both aligning at parity sign $\mathrm{pos}$. -/
noncomputable def endoscopicU1U2ToU3 : IsobaricDecomposition 2 3 where
  summands i := if i = 0 then cuspidalSummandOfRankSign 1 le_rfl .pos
    else cuspidalSummandOfRankSign 2 (by omega) .pos
  rank_sum := by
    rw [Fin.sum_univ_two]
    rfl
  offDiagL _ s := (s + 2)⁻¹
  offDiag_holomorphic _ := isHolomorphicNonzeroAt_add_inv_one (by norm_num)

/-- Endoscopic transfer $U(1) \times U(2) \hookrightarrow U(3)$ descends via standard base change
to $U(3)$, producing a double pole at $\mathrm{As}^+$ and holomorphy at $\mathrm{As}^-$. -/
theorem endoscopicU1U2ToU3_standard_descent :
    endoscopicShiftMode .pos 3 1 = .pos ∧
      endoscopicShiftMode .pos 3 2 = .neg ∧
      endoscopicU1U2ToU3.IsEndoscopicBaseChange .pos ∧
      HasPoleOrderAt (endoscopicU1U2ToU3.totalAsaiL .pos) 1 2 ∧
      IsHolomorphicNonzeroAt (endoscopicU1U2ToU3.totalAsaiL .neg) 1 ∧
      HasPoleOrderAt endoscopicU1U2ToU3.totalRankinSelbergL 1 2 := by
  have hshift1 : endoscopicShiftMode .pos 3 1 = .pos := by
    rw [endoscopicShiftMode, AsaiSign.pos_mul, parityAsaiSign_eq_pos_iff]
    exact ⟨1, rfl⟩
  have hshift2 : endoscopicShiftMode .pos 3 2 = .neg := by
    rw [endoscopicShiftMode, AsaiSign.pos_mul]
    exact parityAsaiSign_one
  have hs3 : standardRankSign 3 = .pos := (standardRankSign_eq_pos_iff (by omega)).mpr ⟨1, rfl⟩
  have ht3 : twistedRankSign 3 = .neg := by rw [twistedRankSign, hs3, AsaiSign.opp_pos]
  have hBC : endoscopicU1U2ToU3.IsEndoscopicBaseChange .pos := by
    rw [endoscopicU1U2ToU3.isEndoscopicBaseChange_iff_forall_sign, baseChangeTargetSign_pos, hs3]
    intro i
    fin_cases i
    · exact paritySign_cuspidalSummandOfRankSign 1 le_rfl .pos
    · exact paritySign_cuspidalSummandOfRankSign 2 (by omega) .pos
  have hp := (endoscopicU1U2ToU3.standard_baseChange_dichotomy.2.1).mp hBC
  have hh := (endoscopicU1U2ToU3.standard_baseChange_dichotomy.2.2).mp hBC
  rw [hs3] at hp
  rw [ht3] at hh
  exact ⟨hshift1, hshift2, hBC, hp, hh, endoscopicU1U2ToU3.hasPoleOrderAt_totalRankinSelbergL⟩

/-- **Sharpness Witness 1 (Mixed-Sign Rank-$2$ Isobaric Sum)**: two distinct rank-$1$ summands of
opposite parity signs `pos` and `neg`. -/
noncomputable def mixedSignRankTwoIsobaric : IsobaricDecomposition 2 2 where
  summands i := if i = 0 then cuspidalSummandOfRankSign 1 le_rfl .pos
    else cuspidalSummandOfRankSign 1 le_rfl .neg
  rank_sum := by
    rw [Fin.sum_univ_two]
    rfl
  offDiagL _ s := (s + 2)⁻¹
  offDiag_holomorphic _ := isHolomorphicNonzeroAt_add_inv_one (by norm_num)

/-- Both $L(s, D, \mathrm{As}^+)$ and $L(s, D, \mathrm{As}^-)$ of `mixedSignRankTwoIsobaric` have
simple poles at $s = 1$, so `mixedSignRankTwoIsobaric` descends via neither base-change mode. -/
theorem exists_mixed_sign_isobaric_neither_descends :
    (∀ η : AsaiSign, ¬ mixedSignRankTwoIsobaric.IsEndoscopicBaseChange η) ∧
      HasSimplePoleAt (mixedSignRankTwoIsobaric.totalAsaiL .pos) 1 ∧
      HasSimplePoleAt (mixedSignRankTwoIsobaric.totalAsaiL .neg) 1 ∧
      HasPoleOrderAt mixedSignRankTwoIsobaric.totalRankinSelbergL 1 2 := by
  have hp0 : (mixedSignRankTwoIsobaric.summands 0).paritySign = .pos :=
    paritySign_cuspidalSummandOfRankSign 1 le_rfl .pos
  have hp1 : (mixedSignRankTwoIsobaric.summands 1).paritySign = .neg :=
    paritySign_cuspidalSummandOfRankSign 1 le_rfl .neg
  have hmix : (mixedSignRankTwoIsobaric.summands 0).paritySign ≠
      (mixedSignRankTwoIsobaric.summands 1).paritySign := by
    rw [hp0, hp1]
    exact AsaiSign.pos_ne_neg
  obtain ⟨hnot, hge_pos, hge_neg, hord_pos, hord_neg⟩ :=
    mixedSignRankTwoIsobaric.not_baseChange_of_mixed_signs hmix
  have hsum := mixedSignRankTwoIsobaric.signCount_pos_add_neg
  have hc_pos : mixedSignRankTwoIsobaric.signCount .pos = 1 := by omega
  have hc_neg : mixedSignRankTwoIsobaric.signCount .neg = 1 := by omega
  rw [hc_pos, hasPoleOrderAt_one_iff] at hord_pos
  rw [hc_neg, hasPoleOrderAt_one_iff] at hord_neg
  exact ⟨hnot, hord_pos, hord_neg, mixedSignRankTwoIsobaric.hasPoleOrderAt_totalRankinSelbergL⟩

/-- **Sharpness Witness 2 (Repeated Summand $\Pi_1 = \Pi_2$ Pole-Order Jump)**:
when $\Pi_1 = \Pi_2$ (violating pairwise distinctness), the off-diagonal factor
$L(s, \Pi_1 \times \Pi_1^c)$ acquires a simple pole at $s = 1$, jumping the pole orders of
$L(s, \Pi, \mathrm{As}^+)$, $L(s, \Pi, \mathrm{As}^-)$, and $L(s, \Pi \times \Pi^c)$ from
$(2, 0, 2)$ to $(3, 1, 4)$. -/
theorem exists_repeated_summand_pole_order_jump :
    ∃ (S₁ : ConjugateSelfDualSummand) (L_off : ℂ → ℂ),
      S₁.paritySign = .pos ∧
        L_off = S₁.rankinSelbergL ∧
        HasSimplePoleAt L_off 1 ∧
        HasPoleOrderAt (fun s ↦ (S₁.asaiL .pos s) ^ 2 * L_off s) 1 3 ∧
        HasPoleOrderAt (fun s ↦ (S₁.asaiL .neg s) ^ 2 * L_off s) 1 1 ∧
        HasPoleOrderAt (fun s ↦ (S₁.rankinSelbergL s) ^ 2 * L_off s ^ 2) 1 4 := by
  let S₁ := cuspidalSummandOfRankSign 1 le_rfl .pos
  let L_off := S₁.rankinSelbergL
  have hpar : S₁.paritySign = .pos := paritySign_cuspidalSummandOfRankSign 1 le_rfl .pos
  have hpos1 : HasPoleOrderAt (S₁.asaiL .pos) 1 1 := by
    simpa [hpar] using S₁.hasPoleOrderAt_asaiL .pos
  have hneg0 : HasPoleOrderAt (S₁.asaiL .neg) 1 0 := by
    simpa [hpar, AsaiSign.pos_ne_neg] using S₁.hasPoleOrderAt_asaiL .neg
  have hoff1 : HasPoleOrderAt L_off 1 1 := hasPoleOrderAt_one_iff.mpr S₁.simple_pole_rankinSelberg
  have hpos3 : HasPoleOrderAt (fun s ↦ (S₁.asaiL .pos s) ^ 2 * L_off s) 1 3 :=
    (hpos1.pow 2).mul hoff1
  have hneg1 : HasPoleOrderAt (fun s ↦ (S₁.asaiL .neg s) ^ 2 * L_off s) 1 1 :=
    (hneg0.pow 2).mul hoff1
  have hrs4 : HasPoleOrderAt (fun s ↦ (S₁.rankinSelbergL s) ^ 2 * L_off s ^ 2) 1 4 :=
    (hoff1.pow 2).mul (hoff1.pow 2)
  exact ⟨S₁, L_off, hpar, rfl, S₁.simple_pole_rankinSelberg, hpos3, hneg1, hrs4⟩

end AutomorphicForm

end
