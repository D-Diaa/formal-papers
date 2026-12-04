module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polarized CM Auxiliary Prime Selection and Dual Selmer Annihilation

Following Jack Thorne (*J. Inst. Math. Jussieu* 11 (2012), Proposition 4.4 and Theorem 7.1) and
Barnet-Lamb, Gee, Geraghty, and Taylor (*Ann. of Math.* (2) 179 (2014), Theorem 2.1.1), this
module develops Taylor-Wiles auxiliary prime selection and dual Selmer annihilation for polarized
Galois representations over CM fields under adequacy rather than big-image hypotheses:

1. **Polarized Adjoint Involution and Trace Pairing**: Twisted transpose operator
   `polarizedAdjoint J X = -(J.val * X.transpose * J.inv)` for `J ∈ GL_n(K)`, Lie bracket
   preservation, involutivity, trace invariance and non-degeneracy, characteristic-zero `(±1)`
   eigenspace splitting, and archimedean skew-symmetric dimension `n * (n - 1) / 2`.
2. **Simple Frobenius Root Projectors and Split Auxiliary Primes**: Rank-one Frobenius root
   projectors (`IsSimpleEigenprojector`), simple characteristic roots (`IsSimpleEigenroot`),
   Lagrange spectral interpolation (`lagrangeProj`), and congruence primes `q ≡ 1 [MOD l ^ N]`.
3. **Thorne's Dual Selmer Annihilation and Patching Balance**: Rank-orthogonality on
   `AuxiliaryFrame`, fiberwise and inductive dual Selmer annihilation, and Greenberg-Wiles balance.
4. **Closed Realizations and Sharpness**: Closed frames in rank `2` over `ZMod 11` and `ℚ` and in
   rank `3` over `ZMod 13`, together with three sharpness theorems.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.ThorneDualVanish

open Matrix Module Polynomial

/-! ### 1. Polarized Conjugate-Dual Adjoint Involution and Trace Pairing -/

/-- The polarized conjugate-dual adjoint operator `θ_J(X) = - J Xᵀ J⁻¹` for `J ∈ GL_n(K)`. -/
def polarizedAdjoint {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  -(J.val * X.transpose * J.inv)

/-- `polarizedAdjoint` maps the zero matrix to zero. -/
@[scoped simp]
theorem polarizedAdjoint_zero {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) :
    polarizedAdjoint J (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  simp [polarizedAdjoint]

/-- Linearity of `polarizedAdjoint` with respect to addition, scalars, and negation. -/
theorem polarizedAdjoint_linear {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) (c : K) (X Y : Matrix (Fin n) (Fin n) K) :
    polarizedAdjoint J (X + Y) = polarizedAdjoint J X + polarizedAdjoint J Y ∧
      polarizedAdjoint J (c • X) = c • polarizedAdjoint J X ∧
      polarizedAdjoint J (-X) = -polarizedAdjoint J X := by
  refine ⟨?_, by simp [polarizedAdjoint, transpose_smul], by simp [polarizedAdjoint]⟩
  simp only [polarizedAdjoint, transpose_add, mul_add, add_mul, neg_add_rev]
  abel

/-- The `K`-linear endomorphism of `Matrix (Fin n) (Fin n) K` induced by `polarizedAdjoint J`. -/
def polarizedEndo {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) : Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun := polarizedAdjoint J
  map_add' X Y := (polarizedAdjoint_linear J 1 X Y).1
  map_smul' c X := (polarizedAdjoint_linear J c X 0).2.1

/-- `polarizedAdjoint J` is a Lie algebra endomorphism for the matrix commutator `[X, Y]`. -/
theorem polarizedAdjoint_lie_commutator {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    polarizedAdjoint J (X * Y - Y * X) =
      polarizedAdjoint J X * polarizedAdjoint J Y -
        polarizedAdjoint J Y * polarizedAdjoint J X := by
  have hpair : ∀ A B : Matrix (Fin n) (Fin n) K,
      polarizedAdjoint J A * polarizedAdjoint J B =
        J.val * (A.transpose * B.transpose) * J.inv := fun A B => by
    simp only [polarizedAdjoint, neg_mul_neg]
    calc
      J.val * A.transpose * J.inv * (J.val * B.transpose * J.inv)
          = J.val * A.transpose * (J.inv * J.val) * B.transpose * J.inv := by
            simp only [Matrix.mul_assoc]
      _ = J.val * (A.transpose * B.transpose) * J.inv := by
            rw [J.inv_val, Matrix.mul_one, Matrix.mul_assoc J.val]
  rw [hpair X Y, hpair Y X, polarizedAdjoint, transpose_sub, transpose_mul, transpose_mul,
    mul_sub, sub_mul]
  abel

/-- Whenever `Jᵀ = ε • J` with `ε ^ 2 = 1`, `polarizedAdjoint J` is an involution. -/
theorem polarizedAdjoint_involutive {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) {ε : K}
    (hJ : J.val.transpose = ε • J.val) (hε : ε ^ 2 = 1) (X : Matrix (Fin n) (Fin n) K) :
    polarizedAdjoint J (polarizedAdjoint J X) = X := by
  have hJinvT : J.inv.transpose = ε • J.inv := by
    have h1 : J.inv.transpose * J.val.transpose = 1 := by
      rw [← transpose_mul, J.val_inv, transpose_one]
    rw [hJ, mul_smul_comm] at h1
    have h2 : ε • (J.inv.transpose * J.val) * J.inv = J.inv := by rw [h1, Matrix.one_mul]
    rw [smul_mul_assoc, Matrix.mul_assoc, J.val_inv, Matrix.mul_one] at h2
    rw [← one_smul K J.inv.transpose, ← hε, sq, mul_smul, h2]
  simp only [polarizedAdjoint, transpose_neg, mul_neg, neg_mul, neg_neg, transpose_mul,
    transpose_transpose, hJ, hJinvT, mul_smul_comm, smul_mul_assoc, smul_smul, ← sq, hε, one_smul]
  calc
    J.val * (J.inv * (X * J.val)) * J.inv
        = (J.val * J.inv) * X * (J.val * J.inv) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [J.val_inv, Matrix.one_mul, Matrix.mul_one]

/-- The `K`-bilinear trace pairing `(X, Y) ↦ Tr(X Y)` on `n × n` matrices. -/
def tracePairing (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun X :=
    { toFun := fun Y => Matrix.trace (X * Y)
      map_add' := fun Y₁ Y₂ => by rw [mul_add, trace_add]
      map_smul' := fun c Y => by simp [trace_smul] }
  map_add' X₁ X₂ := LinearMap.ext fun Y => by simp [add_mul, trace_add]
  map_smul' c X := LinearMap.ext fun Y => by simp [trace_smul]

/-- Symmetry of `tracePairing` and negation of trace under `polarizedAdjoint J`. -/
theorem trace_polarizedAdjoint_and_symm {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    tracePairing K n X Y = tracePairing K n Y X ∧
      Matrix.trace (polarizedAdjoint J X) = -Matrix.trace X := by
  refine ⟨Matrix.trace_mul_comm X Y, ?_⟩
  simp only [polarizedAdjoint, trace_neg, neg_inj]
  rw [Matrix.trace_mul_comm (J.val * X.transpose) J.inv, ← Matrix.mul_assoc, J.inv_val,
    Matrix.one_mul, trace_transpose]

/-- Invariance of `tracePairing` under simultaneous application of `polarizedAdjoint J`. -/
theorem tracePairing_polarizedAdjoint {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    tracePairing K n (polarizedAdjoint J X) (polarizedAdjoint J Y) = tracePairing K n X Y := by
  dsimp only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk]
  have hprod : polarizedAdjoint J X * polarizedAdjoint J Y =
      J.val * (X.transpose * Y.transpose) * J.inv := by
    simp only [polarizedAdjoint, neg_mul_neg]
    calc
      J.val * X.transpose * J.inv * (J.val * Y.transpose * J.inv)
          = J.val * X.transpose * (J.inv * J.val) * Y.transpose * J.inv := by
            simp only [Matrix.mul_assoc]
      _ = J.val * (X.transpose * Y.transpose) * J.inv := by
            rw [J.inv_val, Matrix.mul_one, Matrix.mul_assoc J.val]
  rw [hprod, Matrix.trace_mul_comm (J.val * (X.transpose * Y.transpose)) J.inv]
  rw [← Matrix.mul_assoc, J.inv_val, Matrix.one_mul, ← transpose_mul, trace_transpose]
  exact Matrix.trace_mul_comm Y X

/-- Trace pairing against an elementary matrix unit `Matrix.single i j 1` extracts entry `X j i`. -/
@[scoped simp]
theorem trace_mul_single {K : Type*} [CommRing K] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    Matrix.trace (X * Matrix.single i j (1 : K)) = X j i := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- Non-degeneracy of the matrix trace pairing and triviality of `ker (tracePairing K n)`. -/
theorem tracePairing_eq_zero_iff {K : Type*} [CommRing K] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) K) :
    ((∀ Y : Matrix (Fin n) (Fin n) K, tracePairing K n X Y = 0) ↔ X = 0) ∧
      LinearMap.ker (tracePairing K n) = ⊥ := by
  have hiff : ∀ M : Matrix (Fin n) (Fin n) K,
      (∀ Y : Matrix (Fin n) (Fin n) K, tracePairing K n M Y = 0) ↔ M = 0 := fun M => by
    refine ⟨fun h => ?_, fun hM Y => by rw [hM, map_zero, LinearMap.zero_apply]⟩
    ext i j
    have hij := h (Matrix.single j i 1)
    dsimp only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk] at hij
    rwa [trace_mul_single] at hij
  refine ⟨hiff X, (Submodule.eq_bot_iff _).mpr fun M hM => ?_⟩
  rw [LinearMap.mem_ker] at hM
  exact (hiff M).mp fun Y => LinearMap.congr_fun hM Y

/-- Over a field `K`, `tracePairing` induces a `K`-linear equivalence onto the dual space. -/
noncomputable def traceDualEquiv (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K ≃ₗ[K] Module.Dual K (Matrix (Fin n) (Fin n) K) := by
  have hker := (tracePairing_eq_zero_iff (0 : Matrix (Fin n) (Fin n) K)).2
  refine LinearEquiv.ofBijective (tracePairing K n) ⟨LinearMap.ker_eq_bot.mp hker, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).mp (LinearMap.ker_eq_bot.mp hker)

/-- The `(+1)`-eigenspace `{X | θ_J(X) = X}` of `polarizedAdjoint J` (`H⁰(⟨c_v⟩, ad r̄)`). -/
def polarizedPlusSubmodule {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (polarizedEndo J - LinearMap.id)

/-- The `(-1)`-eigenspace `{X | θ_J(X) = -X}` of `polarizedAdjoint J` (symmetric tangent space). -/
def polarizedMinusSubmodule {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (polarizedEndo J + LinearMap.id)

/-- Characteristic-zero projection `X ↦ 2⁻¹ • (X + θ_J(X))` onto `(+1)`-polarized matrices. -/
noncomputable def polarizedPlusProj {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  (Units.mk0 (2 : K) two_ne_zero).inv • (X + polarizedAdjoint J X)

/-- Characteristic-zero projection `X ↦ 2⁻¹ • (X - θ_J(X))` onto `(-1)`-polarized matrices. -/
noncomputable def polarizedMinusProj {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  (Units.mk0 (2 : K) two_ne_zero).inv • (X - polarizedAdjoint J X)

/-- Membership and additive decomposition of `polarizedPlusProj` and `polarizedMinusProj`. -/
theorem polarizedProj_mem_and_sum {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) {ε : K}
    (hJ : J.val.transpose = ε • J.val) (hε : ε ^ 2 = 1) (X : Matrix (Fin n) (Fin n) K) :
    polarizedPlusProj J X ∈ polarizedPlusSubmodule J ∧
      polarizedMinusProj J X ∈ polarizedMinusSubmodule J ∧
      polarizedPlusProj J X + polarizedMinusProj J X = X := by
  let u2 : Kˣ := Units.mk0 (2 : K) two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [polarizedPlusSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
    change polarizedAdjoint J (u2.inv • (X + polarizedAdjoint J X)) =
      u2.inv • (X + polarizedAdjoint J X)
    rw [(polarizedAdjoint_linear J u2.inv _ 0).2.1, (polarizedAdjoint_linear J 1 X _).1,
      polarizedAdjoint_involutive J hJ hε X, add_comm]
  · rw [polarizedMinusSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    change polarizedAdjoint J (u2.inv • (X - polarizedAdjoint J X)) +
      u2.inv • (X - polarizedAdjoint J X) = 0
    have hsub : polarizedAdjoint J (X - polarizedAdjoint J X) = polarizedAdjoint J X - X := by
      rw [sub_eq_add_neg, (polarizedAdjoint_linear J 1 X _).1,
        (polarizedAdjoint_linear J 1 _ 0).2.2, polarizedAdjoint_involutive J hJ hε X,
        sub_eq_add_neg, add_comm]
    rw [(polarizedAdjoint_linear J u2.inv _ 0).2.1, hsub, ← smul_add,
      sub_add_sub_cancel, sub_self, smul_zero]
  · change u2.inv • (X + polarizedAdjoint J X) + u2.inv • (X - polarizedAdjoint J X) = X
    rw [← smul_add]
    have hsum : X + polarizedAdjoint J X + (X - polarizedAdjoint J X) = u2.val • X := by
      change _ = (2 : K) • X
      rw [two_smul]
      abel
    rw [hsum, smul_smul, u2.inv_val, one_smul]

/-- Direct-sum splitting `Mat_n(K) = polarizedPlus ⊕ polarizedMinus` and trace orthogonality. -/
theorem isCompl_and_orthog_polarized {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) {ε : K}
    (hJ : J.val.transpose = ε • J.val) (hε : ε ^ 2 = 1) :
    IsCompl (polarizedPlusSubmodule J) (polarizedMinusSubmodule J) ∧
      ∀ X ∈ polarizedPlusSubmodule J, ∀ Y ∈ polarizedMinusSubmodule J,
        tracePairing K n X Y = 0 := by
  refine ⟨IsCompl.of_eq ?_ ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro X hX
    have hp : polarizedAdjoint J X - X = 0 := LinearMap.mem_ker.mp hX.1
    have hm : polarizedAdjoint J X + X = 0 := LinearMap.mem_ker.mp hX.2
    have htwo : (2 : K) • X = 0 := by
      rw [two_smul]
      calc
        X + X = (polarizedAdjoint J X + X) - (polarizedAdjoint J X - X) := by abel
        _ = 0 := by rw [hm, hp, sub_zero]
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  · rw [eq_top_iff]
    intro X _
    obtain ⟨hp, hm, hsum⟩ := polarizedProj_mem_and_sum J hJ hε X
    rw [← hsum]
    exact Submodule.add_mem_sup hp hm
  · intro X hX Y hY
    have hp : polarizedAdjoint J X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp hX)
    have hm : polarizedAdjoint J Y = -Y := add_eq_zero_iff_eq_neg.mp (LinearMap.mem_ker.mp hY)
    have hinv := tracePairing_polarizedAdjoint J X Y
    rw [hp, hm, map_neg] at hinv
    have htwo : (2 : K) * tracePairing K n X Y = 0 := by linear_combination -hinv
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private def strictUpperEntry {K : Type*} [CommRing K] {n : ℕ}
    (f : {p : Fin n × Fin n // p.1 < p.2} → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if hij : i < j then f ⟨(i, j), hij⟩ else if hji : j < i then -f ⟨(j, i), hji⟩ else 0

private theorem strictUpperEntry_mem_polarizedPlus {K : Type*} [CommRing K] {n : ℕ}
    (f : {p : Fin n × Fin n // p.1 < p.2} → K) :
    strictUpperEntry f ∈ polarizedPlusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K) := by
  rw [polarizedPlusSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  ext i j
  have h1val : (1 : Matrix.GeneralLinearGroup (Fin n) K).val = 1 := rfl
  have h1inv : (1 : Matrix.GeneralLinearGroup (Fin n) K).inv = 1 := rfl
  change polarizedAdjoint 1 (strictUpperEntry f) i j = strictUpperEntry f i j
  simp only [polarizedAdjoint, h1val, h1inv, Matrix.one_mul, Matrix.mul_one,
    strictUpperEntry, of_apply]
  change -(if hij : j < i then f ⟨(j, i), hij⟩ else if hji : i < j then -f ⟨(i, j), hji⟩ else 0) =
    if hij : i < j then f ⟨(i, j), hij⟩ else if hji : j < i then -f ⟨(j, i), hji⟩ else 0
  by_cases hij : i < j
  · simp [hij, lt_asymm hij]
  · by_cases hji : j < i
    · simp [hij, hji]
    · simp [hij, hji]

private noncomputable def polarizedPlusIdLinearEquiv {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    polarizedPlusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K) ≃ₗ[K]
      ({p : Fin n × Fin n // p.1 < p.2} → K) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨strictUpperEntry f, strictUpperEntry_mem_polarizedPlus f⟩
  left_inv X := by
    rcases X with ⟨M, hM⟩
    have hM0 : polarizedAdjoint 1 M = M := sub_eq_zero.mp (LinearMap.mem_ker.mp hM)
    apply Subtype.ext
    ext i j
    have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j) hM0
    have h1val : (1 : Matrix.GeneralLinearGroup (Fin n) K).val = 1 := rfl
    have h1inv : (1 : Matrix.GeneralLinearGroup (Fin n) K).inv = 1 := rfl
    simp only [polarizedAdjoint, h1val, h1inv, Matrix.one_mul, Matrix.mul_one] at hentry
    change -M j i = M i j at hentry
    change strictUpperEntry (fun p : {p : Fin n × Fin n // p.1 < p.2} => M p.1.1 p.1.2) i j = M i j
    by_cases hij : i < j
    · simp [strictUpperEntry, hij]
    · by_cases hji : j < i
      · simp only [strictUpperEntry, of_apply, hij, hji, dite_false, dite_true]
        exact hentry
      · simp only [strictUpperEntry, of_apply, hij, hji, dite_false]
        have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst heq
        have htwo : (2 : K) • M i i = 0 := by
          rw [two_smul]
          nth_rw 1 [← hentry]
          exact neg_add_cancel (M i i)
        exact ((smul_eq_zero.mp htwo).resolve_left two_ne_zero).symm
  right_inv f := funext fun ⟨⟨i, j⟩, hij⟩ => by simp [strictUpperEntry, hij]

private theorem two_mul_card_strictUpper_add_eq_sq (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} + n = n ^ 2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 = p.2)
  have hcardU : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = U.card :=
    Fintype.card_of_subtype U (fun p => by simp [U])
  have hUL : L.card = U.card :=
    Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simpa [L, U] using hp)
      (fun p₁ _ p₂ _ heq => Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun p hp => ⟨(p.2, p.1), by simpa [L, U] using hp, rfl⟩)
  have hD : D.card = n := by
    rw [Finset.card_bij (fun p _ => p.1) (fun p _ => Finset.mem_univ p.1)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext heq (hp₁.symm.trans (heq.trans hp₂)))
      (fun i _ => ⟨(i, i), by simp [D], rfl⟩), Finset.card_fin]
  have hdisjUL : Disjoint U L := Finset.disjoint_left.mpr fun p hpU hpL => by
    simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hpU hpL
    exact Nat.lt_asymm hpU hpL
  have hdisjULD : Disjoint (U ∪ L) D := Finset.disjoint_left.mpr fun p hpUL hpD => by
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hpUL hpD
    exact hpUL.elim (fun hlt => ne_of_lt hlt hpD) (fun hgt => ne_of_gt hgt hpD)
  have hunion : U ∪ L ∪ D = Finset.univ := by
    ext p
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have htot : (U ∪ L ∪ D).card = n ^ 2 := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  rw [Finset.card_union_of_disjoint hdisjULD, Finset.card_union_of_disjoint hdisjUL] at htot
  rw [hUL, hD] at htot
  rw [hcardU]
  omega

/-- Division-free dimension identity `2 * dim + n = n ^ 2` for `polarizedPlusSubmodule 1`. -/
theorem two_mul_finrank_polarizedPlus_id (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    2 * finrank K (polarizedPlusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K)) + n =
      n ^ 2 := by
  rw [LinearEquiv.finrank_eq (polarizedPlusIdLinearEquiv (K := K) n), Module.finrank_pi]
  exact two_mul_card_strictUpper_add_eq_sq n

/-- Exact Clozel-Harris-Taylor / Thorne archimedean invariant dimension `n * (n - 1) / 2` for
`polarizedPlusSubmodule 1` under odd complex-conjugation multiplier `ν(c_v) = -1`. -/
theorem finrank_polarizedPlus_id_eq_div_two (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) (heven : Even (n * (n - 1))) :
    finrank K (polarizedPlusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K)) =
      n * (n - 1) / 2 := by
  have hlin := two_mul_finrank_polarizedPlus_id K n
  rcases heven with ⟨m, hm⟩
  have hmul : n * (n - 1) + n = n ^ 2 := by
    zify [show 1 ≤ n by omega]
    ring
  omega

/-- Division-free dimension identity `2 * dim = n * (n + 1)` for `polarizedMinusSubmodule 1`. -/
theorem two_mul_finrank_polarizedMinus_id (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    2 * finrank K (polarizedMinusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K)) =
      n * (n + 1) := by
  have h1T : (1 : Matrix.GeneralLinearGroup (Fin n) K).val.transpose =
      (1 : K) • (1 : Matrix.GeneralLinearGroup (Fin n) K).val := by simp
  have hcompl := (isCompl_and_orthog_polarized
    (1 : Matrix.GeneralLinearGroup (Fin n) K) h1T (one_pow 2)).1
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (polarizedPlusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K))
    (polarizedMinusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K))
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_bot, add_zero, finrank_top] at hsum
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hsum
  have hplus := two_mul_finrank_polarizedPlus_id K n
  have hsq : n * n = n ^ 2 := (sq n).symm
  have hquad : n ^ 2 + n = n * (n + 1) := by ring
  omega

/-! ### 2. Simple-Eigenvalue Frobenius Root Projections and Split Auxiliary Primes -/

/-- Rank-one simple Frobenius eigenprojector predicate at eigenvalue `α` (Thorne §4). -/
def IsSimpleEigenprojector {K : Type*} [CommRing K] {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) K) (α : K) : Prop :=
  P * P = P ∧ Matrix.trace P = 1 ∧ A * P = α • P ∧ P * A = α • P

/-- Simple characteristic-polynomial root predicate `rootMultiplicity α A.charpoly = 1`. -/
def IsSimpleEigenroot {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (α : K) : Prop :=
  Polynomial.rootMultiplicity α A.charpoly = 1

/-- Every simple characteristic root of `A` is a root of `A.charpoly`. -/
theorem isRoot_of_isSimpleEigenroot {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {α : K} (h : IsSimpleEigenroot A α) :
    Polynomial.IsRoot A.charpoly α := by
  unfold IsSimpleEigenroot at h
  exact (Polynomial.rootMultiplicity_pos'.mp (by omega : 0 < rootMultiplicity α A.charpoly)).2

/-- Every diagonal entry of `Matrix.diagonal v` with distinct entries is a simple root. -/
theorem isSimpleEigenroot_diagonal {K : Type*} [Field K] {n : ℕ}
    {v : Fin n → K} (hv : Function.Injective v) (i : Fin n) :
    IsSimpleEigenroot (Matrix.diagonal v) (v i) := by
  unfold IsSimpleEigenroot
  rw [Matrix.charpoly_diagonal, ← Finset.mul_prod_erase Finset.univ
    (fun j => Polynomial.X - Polynomial.C (v j)) (Finset.mem_univ i)]
  have hnotdvd : ¬ (Polynomial.X - Polynomial.C (v i)) ∣
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (v j)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    rintro ⟨j, hj, hzero⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzero
    exact (Finset.ne_of_mem_erase hj) (hv hzero.symm)
  have hne : (Polynomial.X - Polynomial.C (v i)) *
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (v j))) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero (v i))
      (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero (v j))
  rw [Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C_self]
  rw [Polynomial.rootMultiplicity_eq_zero (mt Polynomial.dvd_iff_isRoot.mpr hnotdvd)]

/-- `IsSimpleEigenroot` is invariant under `GL_n(K)` conjugation. -/
theorem isSimpleEigenroot_units_conj {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (A : Matrix (Fin n) (Fin n) K) (α : K) :
    IsSimpleEigenroot (g.val * A * g.inv) α ↔ IsSimpleEigenroot A α := by
  unfold IsSimpleEigenroot
  have hcomm : (g.val * A * g.inv) * g.val = g.val * A := by
    rw [Matrix.mul_assoc (g.val * A), g.inv_val, Matrix.mul_one]
  rw [Matrix.charpoly_eq_of_mul_eq_mul (Matrix.GeneralLinearGroup.det_ne_zero g) hcomm]

/-- Elementary transvection unit `1 - single a b 1 ∈ GL_n(K)` for distinct indices `a ≠ b`. -/
def transvectionUnit {K : Type*} [CommRing K] {n : ℕ}
    {a b : Fin n} (hab : a ≠ b) : Matrix.GeneralLinearGroup (Fin n) K where
  val := 1 - Matrix.single a b 1
  inv := 1 + Matrix.single a b 1
  val_inv := by
    have hsq : Matrix.single a b (1 : K) * Matrix.single a b 1 = 0 :=
      Matrix.single_mul_single_of_ne 1 a b a hab.symm 1
    rw [sub_mul, Matrix.one_mul, mul_add, Matrix.mul_one, hsq, add_zero, add_sub_cancel_right]
  inv_val := by
    have hsq : Matrix.single a b (1 : K) * Matrix.single a b 1 = 0 :=
      Matrix.single_mul_single_of_ne 1 a b a hab.symm 1
    rw [add_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hsq, sub_zero, sub_add_cancel]

/-- Conjugating `single a a 1` by `transvectionUnit hab` gives `single a a 1 + single a b 1`. -/
theorem transvectionUnit_conj_single {K : Type*} [CommRing K] {n : ℕ}
    {a b : Fin n} (hab : a ≠ b) :
    (transvectionUnit (K := K) hab).val * Matrix.single a a 1 *
        (transvectionUnit (K := K) hab).inv =
      Matrix.single a a 1 + Matrix.single a b 1 := by
  change (1 - Matrix.single a b (1 : K)) * Matrix.single a a 1 *
      (1 + Matrix.single a b (1 : K)) = _
  have h1 : Matrix.single a b (1 : K) * Matrix.single a a 1 = 0 :=
    Matrix.single_mul_single_of_ne 1 a b a hab.symm 1
  have h2 : Matrix.single a a (1 : K) * Matrix.single a b 1 = Matrix.single a b 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  rw [sub_mul, Matrix.one_mul, h1, sub_zero, mul_add, Matrix.mul_one, h2]

/-- On `Matrix.diagonal v`, each `Matrix.single i i 1` satisfies `IsSimpleEigenprojector`. -/
theorem isSimpleEigenprojector_single_diagonal {K : Type*} [CommRing K] {n : ℕ}
    (v : Fin n → K) (i : Fin n) :
    IsSimpleEigenprojector (Matrix.diagonal v) (Matrix.single i i (1 : K)) (v i) := by
  have hidem : Matrix.single i i (1 : K) * Matrix.single i i 1 = Matrix.single i i 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  refine ⟨hidem, ?_, ?_, ?_⟩
  · have h1 := trace_mul_single (1 : Matrix (Fin n) (Fin n) K) i i
    rwa [Matrix.one_mul, Matrix.one_apply_eq] at h1
  · ext a b
    by_cases h : i = a ∧ i = b
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [Matrix.diagonal_mul, h]
  · ext a b
    by_cases h : i = a ∧ i = b
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [Matrix.mul_diagonal, h]

/-- `IsSimpleEigenprojector` is covariant under simultaneous `GL_n(K)` conjugation. -/
theorem isSimpleEigenprojector_units_conj {K : Type*} [CommRing K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) {A P : Matrix (Fin n) (Fin n) K} {α : K}
    (h : IsSimpleEigenprojector A P α) :
    IsSimpleEigenprojector (g.val * A * g.inv) (g.val * P * g.inv) α := by
  rcases h with ⟨hidem, htr, hAP, hPA⟩
  have hmul : ∀ B C : Matrix (Fin n) (Fin n) K,
      (g.val * B * g.inv) * (g.val * C * g.inv) = g.val * (B * C) * g.inv := fun B C => by
    calc
      g.val * B * g.inv * (g.val * C * g.inv)
          = g.val * B * (g.inv * g.val) * C * g.inv := by simp only [Matrix.mul_assoc]
      _ = g.val * (B * C) * g.inv := by rw [g.inv_val, Matrix.mul_one, Matrix.mul_assoc g.val]
  refine ⟨by rw [hmul, hidem], ?_,
    by rw [hmul, hAP, mul_smul_comm, smul_mul_assoc],
    by rw [hmul, hPA, mul_smul_comm, smul_mul_assoc]⟩
  rw [Matrix.trace_mul_comm (g.val * P) g.inv, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul, htr]

/-- Polarized conjugate-duality: `-θ_J(P)` is a simple eigenprojector for `θ_J(A)` at `-α`. -/
theorem isSimpleEigenprojector_polarized {K : Type*} [CommRing K] {n : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin n) K) {A P : Matrix (Fin n) (Fin n) K} {α : K}
    (h : IsSimpleEigenprojector A P α) :
    IsSimpleEigenprojector (polarizedAdjoint J A) (-polarizedAdjoint J P) (-α) := by
  rcases h with ⟨hidem, htr, hAP, hPA⟩
  have hmul : ∀ B C : Matrix (Fin n) (Fin n) K,
      (J.val * B.transpose * J.inv) * (J.val * C.transpose * J.inv) =
        J.val * (C * B).transpose * J.inv := fun B C => by
    calc
      J.val * B.transpose * J.inv * (J.val * C.transpose * J.inv)
          = J.val * B.transpose * (J.inv * J.val) * C.transpose * J.inv := by
            simp only [Matrix.mul_assoc]
      _ = J.val * (C * B).transpose * J.inv := by
            rw [J.inv_val, Matrix.mul_one, Matrix.mul_assoc J.val, ← transpose_mul]
  refine ⟨?_, by rw [trace_neg, (trace_polarizedAdjoint_and_symm J P 0).2, neg_neg, htr], ?_, ?_⟩
  · simp only [polarizedAdjoint, neg_neg, hmul P P, hidem]
  · simp only [polarizedAdjoint, neg_neg, neg_mul, neg_smul, hmul A P, hPA, transpose_smul,
      mul_smul_comm, smul_mul_assoc]
  · simp only [polarizedAdjoint, neg_neg, mul_neg, neg_smul, hmul P A, hAP, transpose_smul,
      mul_smul_comm, smul_mul_assoc]

/-- Polynomial Lagrange spectral projector `aeval A (Lagrange.basis Finset.univ v i)`. -/
noncomputable def lagrangeProj {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (i : Fin n) : Matrix (Fin n) (Fin n) K :=
  Polynomial.aeval A (Lagrange.basis Finset.univ v i)

/-- Commutativity with `A` and cleared-denominator product formula for `lagrangeProj A v i`. -/
theorem lagrangeProj_comm_and_prod {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {v : Fin n → K} (hv : Function.Injective v) (i : Fin n) :
    A * lagrangeProj A v i = lagrangeProj A v i * A ∧
      (∏ j ∈ Finset.univ.erase i, (v i - v j)) ≠ 0 ∧
      (∏ j ∈ Finset.univ.erase i, (v i - v j)) • lagrangeProj A v i =
        Polynomial.aeval A (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (v j))) := by
  have hne : ∀ j ∈ Finset.univ.erase i, v i - v j ≠ 0 :=
    fun j hj => sub_ne_zero.mpr (hv.ne (Finset.ne_of_mem_erase hj).symm)
  refine ⟨?_, Finset.prod_ne_zero_iff.mpr hne, ?_⟩
  · unfold lagrangeProj
    calc
      A * Polynomial.aeval A (Lagrange.basis Finset.univ v i)
          = Polynomial.aeval A (Polynomial.X * Lagrange.basis Finset.univ v i) := by
            rw [map_mul, Polynomial.aeval_X]
      _ = Polynomial.aeval A (Lagrange.basis Finset.univ v i * Polynomial.X) := by rw [mul_comm]
      _ = Polynomial.aeval A (Lagrange.basis Finset.univ v i) * A := by
            rw [map_mul, Polynomial.aeval_X]
  · unfold lagrangeProj Lagrange.basis
    rw [← map_smul, Polynomial.smul_eq_C_mul, map_prod, ← Finset.prod_mul_distrib]
    refine congrArg (Polynomial.aeval A) (Finset.prod_congr rfl fun j hj => ?_)
    rw [Lagrange.basisDivisor, ← mul_assoc, ← Polynomial.C.map_mul,
      mul_inv_cancel₀ (hne j hj), Polynomial.C_1, one_mul]

/-- Two-sided eigenvalue equations for `lagrangeProj A v i` when `aeval A (nodal univ v) = 0`. -/
theorem lagrangeProj_eigen_eq {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {v : Fin n → K} (hv : Function.Injective v)
    (hsplit : Polynomial.aeval A (Lagrange.nodal Finset.univ v) = 0) (i : Fin n) :
    A * lagrangeProj A v i = v i • lagrangeProj A v i ∧
      lagrangeProj A v i * A = v i • lagrangeProj A v i := by
  have hpoly : (Polynomial.X - Polynomial.C (v i)) * Lagrange.basis Finset.univ v i =
      Polynomial.C (Lagrange.nodalWeight Finset.univ v i) * Lagrange.nodal Finset.univ v := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i)]
    calc
      (Polynomial.X - Polynomial.C (v i)) *
          (Polynomial.C (Lagrange.nodalWeight Finset.univ v i) *
            (Lagrange.nodal Finset.univ v / (Polynomial.X - Polynomial.C (v i))))
          = Polynomial.C (Lagrange.nodalWeight Finset.univ v i) *
              ((Polynomial.X - Polynomial.C (v i)) *
                (Lagrange.nodal Finset.univ v / (Polynomial.X - Polynomial.C (v i)))) := by ring
      _ = Polynomial.C (Lagrange.nodalWeight Finset.univ v i) * Lagrange.nodal Finset.univ v := by
            rw [Polynomial.mul_div_eq_iff_isRoot.mpr
              (Lagrange.eval_nodal_at_node (Finset.mem_univ i))]
  have haeval := congrArg (Polynomial.aeval A) hpoly
  rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_mul, hsplit, mul_zero] at haeval
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul] at haeval
  have hleft : A * lagrangeProj A v i = v i • lagrangeProj A v i := sub_eq_zero.mp haeval
  exact ⟨hleft, by rw [← (lagrangeProj_comm_and_prod A hv i).1, hleft]⟩

/-- Completeness, mutual orthogonality, and idempotence of Lagrange spectral projectors. -/
theorem lagrangeProj_partition_idempotent {K : Type*} [Field K] {n : ℕ}
    (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) K} {v : Fin n → K} (hv : Function.Injective v)
    (hsplit : Polynomial.aeval A (Lagrange.nodal Finset.univ v) = 0) :
    (∑ i : Fin n, lagrangeProj A v i = 1) ∧
      (∀ i j : Fin n, i ≠ j → lagrangeProj A v i * lagrangeProj A v j = 0) ∧
      (∀ i : Fin n, lagrangeProj A v i * lagrangeProj A v i = lagrangeProj A v i) := by
  have hsum : ∑ i : Fin n, lagrangeProj A v i = 1 := by
    unfold lagrangeProj
    rw [← map_sum, Lagrange.sum_basis hv.injOn ⟨⟨0, by omega⟩, Finset.mem_univ _⟩, map_one]
  have horth : ∀ i j : Fin n, i ≠ j → lagrangeProj A v i * lagrangeProj A v j = 0 := by
    intro i j hij
    have hleft : lagrangeProj A v i * A * lagrangeProj A v j =
        v i • (lagrangeProj A v i * lagrangeProj A v j) := by
      rw [(lagrangeProj_eigen_eq hv hsplit i).2, smul_mul_assoc]
    have hright : lagrangeProj A v i * (A * lagrangeProj A v j) =
        v j • (lagrangeProj A v i * lagrangeProj A v j) := by
      rw [(lagrangeProj_eigen_eq hv hsplit j).1, mul_smul_comm]
    rw [Matrix.mul_assoc] at hleft
    have hdiff : (v i - v j) • (lagrangeProj A v i * lagrangeProj A v j) = 0 := by
      rw [sub_smul, ← hleft, ← hright, sub_self]
    exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hv.ne hij))
  refine ⟨hsum, horth, fun i => ?_⟩
  have hsingle : (∑ j : Fin n, lagrangeProj A v i * lagrangeProj A v j) =
      lagrangeProj A v i * lagrangeProj A v i := by
    rw [Finset.sum_eq_single i]
    · exact fun j _ hji => horth i j (Ne.symm hji)
    · exact fun hi => False.elim (hi (Finset.mem_univ i))
  rw [← hsingle, ← Finset.mul_sum, hsum, Matrix.mul_one]

/-- On `Matrix.diagonal v` with distinct entries, `lagrangeProj` recovers `Matrix.single i i 1`. -/
theorem lagrangeProj_diagonal_eq_single {K : Type*} [Field K] {n : ℕ}
    {v : Fin n → K} (hv : Function.Injective v) (i : Fin n) :
    lagrangeProj (Matrix.diagonal v) v i = Matrix.single i i (1 : K) := by
  let diagEval : Polynomial K →+* Matrix (Fin n) (Fin n) K :=
    (Matrix.diagonalRingHom (Fin n) K).comp (RingHom.pi fun j => Polynomial.evalRingHom (v j))
  have hring : (Polynomial.aeval (Matrix.diagonal v)).toRingHom = diagEval := by
    apply Polynomial.ringHom_ext'
    · ext c a b
      by_cases hab : a = b
      · simp [hab, diagEval, Algebra.algebraMap_eq_smul_one, RingHom.pi_apply]
      · simp [diagEval, Algebra.algebraMap_eq_smul_one, hab]
    · ext a b
      by_cases hab : a = b
      · simp [hab, diagEval, RingHom.pi_apply]
      · simp [diagEval, hab]
  unfold lagrangeProj
  change (Polynomial.aeval (Matrix.diagonal v)).toRingHom (Lagrange.basis Finset.univ v i) = _
  rw [RingHom.congr_fun hring (Lagrange.basis Finset.univ v i)]
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [show diagEval (Lagrange.basis Finset.univ v i) a a =
      Polynomial.eval (v a) (Lagrange.basis Finset.univ v i) by simp [diagEval, RingHom.pi_apply]]
    by_cases hia : i = a
    · simp [hia, Lagrange.eval_basis_self hv.injOn (Finset.mem_univ a)]
    · simp [hia, Lagrange.eval_basis_of_ne hia (Finset.mem_univ a)]
  · simp [diagEval, hab, show ¬ (i = a ∧ i = b) from fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)]

/-- `lagrangeProj` is `GL_n(K)`-equivariant and yields simple eigenprojectors and roots. -/
theorem lagrangeProj_units_conj_and_spectral {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) {v : Fin n → K} (hv : Function.Injective v) (i : Fin n) :
    lagrangeProj (g.val * A * g.inv) v i = g.val * lagrangeProj A v i * g.inv ∧
      IsSimpleEigenprojector (g.val * Matrix.diagonal v * g.inv)
        (lagrangeProj (g.val * Matrix.diagonal v * g.inv) v i) (v i) ∧
      IsSimpleEigenroot (g.val * Matrix.diagonal v * g.inv) (v i) := by
  let conjAlg : Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun M => g.val * M * g.inv
      map_one' := by rw [Matrix.mul_one, g.val_inv]
      map_mul' := fun M₁ M₂ => by
        calc
          g.val * (M₁ * M₂) * g.inv
              = g.val * M₁ * (g.inv * g.val) * M₂ * g.inv := by
                rw [g.inv_val, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = (g.val * M₁ * g.inv) * (g.val * M₂ * g.inv) := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun M₁ M₂ => by rw [mul_add, add_mul]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
          g.val_inv] }
  have hconj : ∀ B : Matrix (Fin n) (Fin n) K,
      lagrangeProj (g.val * B * g.inv) v i = g.val * lagrangeProj B v i * g.inv :=
    fun B => Polynomial.aeval_algHom_apply conjAlg B (Lagrange.basis Finset.univ v i)
  refine ⟨hconj A, ?_, (isSimpleEigenroot_units_conj g (Matrix.diagonal v) (v i)).mpr
    (isSimpleEigenroot_diagonal hv i)⟩
  rw [hconj (Matrix.diagonal v), lagrangeProj_diagonal_eq_single hv i]
  exact isSimpleEigenprojector_units_conj g (isSimpleEigenprojector_single_diagonal v i)

/-- Arithmetic predicate for a Taylor-Wiles congruence prime `q ≡ 1 [MOD l ^ N]` (`1 ≤ N`). -/
def IsAuxiliaryPrime (l N q : ℕ) : Prop :=
  Nat.Prime l ∧ Nat.Prime q ∧ 1 ≤ N ∧ q ≡ 1 [MOD l ^ N]

private theorem modEq_one_iff_dvd_sub_one {m q : ℕ} (hq : 2 ≤ q) :
    q ≡ 1 [MOD m] ↔ m ∣ (q - 1) :=
  Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' (by omega : 1 ≤ q))

/-- Every Taylor-Wiles prime satisfies `2 ≤ q`, `2 ≤ l`, `l ^ N ∣ (q - 1)`, and `q.Coprime l`. -/
theorem isAuxiliaryPrime_dvd_pred {l N q : ℕ} (hq : IsAuxiliaryPrime l N q) :
    2 ≤ q ∧ 2 ≤ l ∧ l ^ N ∣ (q - 1) ∧ Nat.Coprime q l := by
  rcases hq with ⟨hlp, hqp, hN, hmod⟩
  have hq2 : 2 ≤ q := hqp.two_le
  have hdvd : l ^ N ∣ (q - 1) := (modEq_one_iff_dvd_sub_one hq2).mp hmod
  refine ⟨hq2, hlp.two_le, hdvd, (Nat.coprime_primes hqp hlp).mpr fun heq => ?_⟩
  subst heq
  have hl1 : q ^ 1 ∣ q ^ N := Nat.pow_dvd_pow q hN
  rw [pow_one] at hl1
  have hle : q ≤ q - 1 := Nat.le_of_dvd (by omega) (dvd_trans hl1 hdvd)
  omega

/-- Monotonicity of `IsAuxiliaryPrime` across Taylor-Wiles levels `1 ≤ N' ≤ N`. -/
theorem isAuxiliaryPrime_mono {l N' N q : ℕ}
    (hN' : 1 ≤ N') (hle : N' ≤ N) (hq : IsAuxiliaryPrime l N q) :
    IsAuxiliaryPrime l N' q :=
  ⟨hq.1, hq.2.1, hN', Nat.ModEq.of_dvd (Nat.pow_dvd_pow l hle) hq.2.2.2⟩

/-- At any Taylor-Wiles prime `q ≡ 1 [MOD l ^ N]`, `(ZMod q)ˣ` contains a tame inertia element of
order `l ^ N` and every Sylow `l`-subgroup has nontrivial cardinality divisible by `l ^ N`. -/
theorem tameInertia_and_sylow_of_auxiliaryPrime {l N q : ℕ}
    [Fact l.Prime] [Fact q.Prime]
    (hq : IsAuxiliaryPrime l N q) (S : Sylow l (ZMod q)ˣ) :
    (∃ u : (ZMod q)ˣ, orderOf u = l ^ N) ∧ l ^ N ∣ Nat.card S ∧ 1 < Nat.card S := by
  obtain ⟨hq2, _, hdvd, _⟩ := isAuxiliaryPrime_dvd_pred hq
  rcases hq with ⟨hlp, _, hN, _⟩
  have hex : ∃ u : (ZMod q)ˣ, orderOf u = l ^ N := by
    rcases hdvd with ⟨m, hm⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units q] at hg
    have hm_ne : m ≠ 0 := fun hm0 => by
      rw [hm0, mul_zero] at hm
      have hgt0 : 1 < l ^ N := one_lt_pow₀ hlp.one_lt (by omega)
      omega
    have hdvd_ord : m ∣ orderOf g := by
      rw [hg, hm]
      exact dvd_mul_left m (l ^ N)
    exact ⟨g ^ m, by
      rw [orderOf_pow_of_dvd hm_ne hdvd_ord, hg, hm]
      exact Nat.mul_div_cancel (l ^ N) (Nat.pos_of_ne_zero hm_ne)⟩
  have hmul : S.index * Nat.card S = q - 1 := by
    rw [mul_comm, ← ZMod.card_units q, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_mul_index S.toSubgroup
  have hcop : Nat.Coprime (l ^ N) S.index :=
    (hlp.coprime_iff_not_dvd.mpr S.not_dvd_index).pow_left N
  have hdvdS : l ^ N ∣ Nat.card S :=
    hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hdvd)
  have hgt : 1 < l ^ N := one_lt_pow₀ hlp.one_lt (by omega : N ≠ 0)
  exact ⟨hex, hdvdS, lt_of_lt_of_le hgt (Nat.le_of_dvd Nat.card_pos hdvdS)⟩

/-! ### 3. Thorne's Dual Selmer Annihilation and Greenberg-Wiles Patching Balance -/

/-- A family of `r` auxiliary Frobenius matrices, eigenvalues, and spectral root projectors. -/
structure AuxiliaryFrame (K : Type*) (n r : ℕ) where
  /-- Residual Frobenius matrices `r̄(Frob_{w_j})` at the chosen split CM auxiliary places. -/
  frobMat : Fin r → Matrix (Fin n) (Fin n) K
  /-- Selected Frobenius eigenvalues `α_j ∈ K` at the auxiliary places. -/
  eigenval : Fin r → K
  /-- Frobenius spectral root projectors `P_j ∈ Mat_n(K)` onto the `α_j`-eigenlines. -/
  rootProj : Fin r → Matrix (Fin n) (Fin n) K

/-- `F` is a spectral Frobenius root-projector frame when each `rootProj j` is a simple
eigenprojector of `frobMat j` at `eigenval j`. -/
def IsSpectralFrame {K : Type*} [CommRing K] {n r : ℕ} (F : AuxiliaryFrame K n r) : Prop :=
  ∀ j : Fin r, IsSimpleEigenprojector (F.frobMat j) (F.rootProj j) (F.eigenval j)

/-- The `K`-submodule of `Matrix (Fin n) (Fin n) K` spanned by the root projectors of `F`. -/
def projSpan {K : Type*} [CommRing K] {n r : ℕ}
    (F : AuxiliaryFrame K n r) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  Submodule.span K (Set.range F.rootProj)

/-- Thorne's adequacy spectral-spanning hypothesis: the root projectors of `F` span `Mat_n(K)`. -/
def IsAdequateSpan {K : Type*} [CommRing K] {n r : ℕ} (F : AuxiliaryFrame K n r) : Prop :=
  projSpan F = ⊤

/-- The local Taylor-Wiles dual-Selmer trace evaluation map `X ↦ (Tr(X * P_j))_{j < r}`. -/
def localTraceEval {K : Type*} [CommRing K] {n r : ℕ} (F : AuxiliaryFrame K n r) :
    Matrix (Fin n) (Fin n) K →ₗ[K] (Fin r → K) where
  toFun X j := Matrix.trace (X * F.rootProj j)
  map_add' X₁ X₂ := funext fun j => by simp [add_mul, trace_add]
  map_smul' c X := funext fun j => by simp [trace_smul]

/-- Evaluation of `localTraceEval` at index `j`. -/
@[scoped simp]
theorem localTraceEval_apply {K : Type*} [CommRing K] {n r : ℕ}
    (F : AuxiliaryFrame K n r) (X : Matrix (Fin n) (Fin n) K) (j : Fin r) :
    localTraceEval F X j = Matrix.trace (X * F.rootProj j) := rfl

/-- Kernel characterization via `projSpan F` and unconditional vanishing under `IsAdequateSpan`. -/
theorem mem_ker_and_vanish_localTraceEval {K : Type*} [CommRing K] {n r : ℕ}
    (F : AuxiliaryFrame K n r) (X : Matrix (Fin n) (Fin n) K) :
    (X ∈ LinearMap.ker (localTraceEval F) ↔ ∀ Y ∈ projSpan F, Matrix.trace (X * Y) = 0) ∧
      (IsAdequateSpan F → LinearMap.ker (localTraceEval F) = ⊥) := by
  have hmem : ∀ M : Matrix (Fin n) (Fin n) K,
      M ∈ LinearMap.ker (localTraceEval F) ↔ ∀ Y ∈ projSpan F, Matrix.trace (M * Y) = 0 := by
    intro M
    rw [LinearMap.mem_ker]
    refine ⟨fun hM Y hY => ?_, fun horth => funext fun j =>
      horth (F.rootProj j) (Submodule.subset_span ⟨j, rfl⟩)⟩
    have hle : projSpan F ≤ LinearMap.ker (tracePairing K n M) := by
      unfold projSpan
      rw [Submodule.span_le]
      rintro Z ⟨j, rfl⟩
      exact congrFun hM j
    exact hle hY
  refine ⟨hmem X, fun hspan => (Submodule.eq_bot_iff _).mpr fun M hM => ?_⟩
  rw [hmem M] at hM
  refine (tracePairing_eq_zero_iff M).1.mp fun Y => hM Y ?_
  rw [hspan]
  trivial

/-- Exact rank-orthogonality formula and spanning equivalence over a field `K`:
`finrank K (projSpan F) + finrank K (ker (localTraceEval F)) = n * n`. -/
theorem finrank_and_ker_localTraceEval_iff {K : Type*} [Field K] {n r : ℕ}
    (F : AuxiliaryFrame K n r) :
    finrank K (projSpan F) + finrank K (LinearMap.ker (localTraceEval F)) = n * n ∧
      (LinearMap.ker (localTraceEval F) = ⊥ ↔ IsAdequateSpan F) := by
  let Φ : Matrix (Fin n) (Fin n) K →ₗ[K] Module.Dual K (projSpan F) :=
    (projSpan F).dualRestrict.comp (traceDualEquiv K n).toLinearMap
  have hΦ_eval : ∀ (X Y : Matrix (Fin n) (Fin n) K) (hY : Y ∈ projSpan F),
      Φ X ⟨Y, hY⟩ = Matrix.trace (X * Y) := fun _ _ _ => rfl
  have hker : LinearMap.ker Φ = LinearMap.ker (localTraceEval F) := by
    ext X
    rw [LinearMap.mem_ker, (mem_ker_and_vanish_localTraceEval F X).1]
    exact ⟨fun hΦ Y hY => (hΦ_eval X Y hY).symm.trans (LinearMap.congr_fun hΦ ⟨Y, hY⟩),
      fun horth => LinearMap.ext fun ⟨Y, hY⟩ => (hΦ_eval X Y hY).trans (horth Y hY)⟩
  have hsurj : Function.Surjective Φ :=
    (Subspace.dualRestrict_surjective).comp (traceDualEquiv K n).surjective
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrk
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrk
  refine ⟨hrk, ⟨fun hbot => ?_, (mem_ker_and_vanish_localTraceEval F 0).2⟩⟩
  rw [hbot, finrank_bot, add_zero] at hrk
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  exact hrk

/-- Global-to-local cocycle trace evaluation map `v ↦ (Tr(resEval v (σ j) * P_j))_{j < r}`. -/
def cocycleTraceMap {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V] {n r : ℕ}
    (resEval : V →ₗ[K] (I → Matrix (Fin n) (Fin n) K))
    (σ : Fin r → I) (F : AuxiliaryFrame K n r) : V →ₗ[K] (Fin r → K) where
  toFun v j := Matrix.trace (resEval v (σ j) * F.rootProj j)
  map_add' v₁ v₂ := funext fun j => by simp [add_mul, trace_add]
  map_smul' c v := funext fun j => by simp [trace_smul]

/-- The Taylor-Wiles augmented dual Selmer subspace cut out inside `S ≤ V`. -/
def augmentedSelmer {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V] {n r : ℕ}
    (S : Submodule K V) (resEval : V →ₗ[K] (I → Matrix (Fin n) (Fin n) K))
    (σ : Fin r → I) (F : AuxiliaryFrame K n r) : Submodule K V :=
  S ⊓ LinearMap.ker (cocycleTraceMap resEval σ F)

/-- **Thorne's Dual Selmer Vanishing Theorem (Fiberwise Form, Prop. 4.4)**: fiberwise adequate
spanning of `{P_j | σ j = i}` and injectivity of `resEval` on `S` kill `augmentedSelmer`. -/
theorem thorne_dual_selmer_fiber_vanish {K V I : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] {n r : ℕ}
    (S : Submodule K V) (resEval : V →ₗ[K] (I → Matrix (Fin n) (Fin n) K))
    (σ : Fin r → I) (F : AuxiliaryFrame K n r) (hinj : S ⊓ LinearMap.ker resEval = ⊥)
    (hspan : ∀ i : I, (∃ v ∈ S, resEval v i ≠ 0) →
      Submodule.span K
        {P : Matrix (Fin n) (Fin n) K | ∃ j : Fin r, σ j = i ∧ F.rootProj j = P} = ⊤) :
    augmentedSelmer S resEval σ F = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v ⟨hvS, hvker⟩
  have hvk : cocycleTraceMap resEval σ F v = 0 := LinearMap.mem_ker.mp hvker
  suffices hvres : v ∈ S ⊓ LinearMap.ker resEval by rwa [hinj, Submodule.mem_bot] at hvres
  refine ⟨hvS, LinearMap.mem_ker.mpr (funext fun i => ?_)⟩
  by_cases hne : resEval v i = 0
  · exact hne
  · have hle : Submodule.span K {P : Matrix (Fin n) (Fin n) K |
        ∃ j : Fin r, σ j = i ∧ F.rootProj j = P} ≤
        LinearMap.ker (tracePairing K n (resEval v i)) := by
      rw [Submodule.span_le]
      rintro P ⟨j, rfl, rfl⟩
      exact congrFun hvk j
    rw [hspan i ⟨v, hvS, hne⟩] at hle
    exact False.elim (hne ((tracePairing_eq_zero_iff (resEval v i)).1.mp fun Y => hle trivial))

/-- Single local trace linear functional `v ↦ Tr(resEval v i * proj)` attached to `(i, proj)`. -/
def cocycleTraceForm {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V] {n : ℕ}
    (resEval : V →ₗ[K] (I → Matrix (Fin n) (Fin n) K))
    (i : I) (proj : Matrix (Fin n) (Fin n) K) : V →ₗ[K] K where
  toFun v := Matrix.trace (resEval v i * proj)
  map_add' v₁ v₂ := by simp [add_mul, trace_add]
  map_smul' c v := by simp [trace_smul]

/-- Sequential dual Selmer subspace cut out by a finite list `L` of local pairs `(i, proj)`. -/
def sequentialCut {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V] {n : ℕ}
    (S : Submodule K V) (resEval : V →ₗ[K] (I → Matrix (Fin n) (Fin n) K))
    (L : List (I × Matrix (Fin n) (Fin n) K)) : Submodule K V :=
  match L with
  | [] => S
  | p :: rest => sequentialCut (S ⊓ LinearMap.ker (cocycleTraceForm resEval p.1 p.2)) resEval rest

/-- **Single Chebotarev Killing Step of Thorne Prop. 4.4**: for `0 < finrank K S` with injective
`resEval` on `S` and spanning pools `P i`, some `(i, proj)` drops `finrank K S` by `1`. -/
theorem exists_single_projector_finrank_drop {K V I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    {S : Submodule K V} (hpos : 0 < finrank K S)
    (resEval : V →ₗ[K] (I → Matrix (Fin n) (Fin n) K)) (hinj : S ⊓ LinearMap.ker resEval = ⊥)
    {P : I → Set (Matrix (Fin n) (Fin n) K)} (hspan : ∀ i : I, Submodule.span K (P i) = ⊤) :
    ∃ (i : I) (proj : Matrix (Fin n) (Fin n) K),
      proj ∈ P i ∧
        finrank K (S ⊓ LinearMap.ker (cocycleTraceForm resEval i proj) : Submodule K V) + 1 =
          finrank K S := by
  have hSne : S ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨v, hvS, hvne⟩ := S.ne_bot_iff.mp hSne
  have hvres : resEval v ≠ 0 := fun h0 => by
    have hmem : v ∈ S ⊓ LinearMap.ker resEval := ⟨hvS, LinearMap.mem_ker.mpr h0⟩
    rw [hinj, Submodule.mem_bot] at hmem
    exact hvne hmem
  have hex_i : ∃ i : I, resEval v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvres (funext hall)
  rcases hex_i with ⟨i, hvi⟩
  have hex_proj : ∃ proj ∈ P i, Matrix.trace (resEval v i * proj) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle : Submodule.span K (P i) ≤ LinearMap.ker (tracePairing K n (resEval v i)) := by
      rw [Submodule.span_le]
      exact fun proj hproj => hall proj hproj
    rw [hspan i] at hle
    exact hvi ((tracePairing_eq_zero_iff (resEval v i)).1.mp fun Y => hle trivial)
  rcases hex_proj with ⟨proj, hprojP, htr_ne⟩
  let φ : S →ₗ[K] K := (cocycleTraceForm resEval i proj).comp S.subtype
  have hφv : φ ⟨v, hvS⟩ ≠ 0 := htr_ne
  have hφ_surj : Function.Surjective φ := fun c =>
    ⟨(c * (φ ⟨v, hvS⟩)⁻¹) • ⟨v, hvS⟩, by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφv, mul_one]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at hrk
  let ψ : LinearMap.ker φ →ₗ[K]
      (S ⊓ LinearMap.ker (cocycleTraceForm resEval i proj) : Submodule K V) :=
    LinearMap.codRestrict (S ⊓ LinearMap.ker (cocycleTraceForm resEval i proj))
      (S.subtype.comp (LinearMap.ker φ).subtype) (fun x => ⟨x.1.2, x.2⟩)
  let e : LinearMap.ker φ ≃ₗ[K]
      (S ⊓ LinearMap.ker (cocycleTraceForm resEval i proj) : Submodule K V) :=
    LinearEquiv.ofBijective ψ
      ⟨fun x y hxy => Subtype.ext (Subtype.ext
        (congrArg (fun z : (S ⊓ LinearMap.ker (cocycleTraceForm resEval i proj) :
          Submodule K V) => z.val) hxy)),
       fun y => ⟨⟨⟨y.1, y.2.1⟩, y.2.2⟩, rfl⟩⟩
  rw [LinearEquiv.finrank_eq e] at hrk
  exact ⟨i, proj, hprojP, by omega⟩

/-- **Thorne's Inductive Dual Selmer Annihilation Theorem (2012, Prop. 4.4)**: there exists a list
`L` of length `finrank K S` drawn from adequate pools `P i` with `sequentialCut S resEval L = ⊥`. -/
theorem thorne_inductive_selmer_annihilation {K V I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (S : Submodule K V) (resEval : V →ₗ[K] (I → Matrix (Fin n) (Fin n) K))
    (hinj : S ⊓ LinearMap.ker resEval = ⊥)
    {P : I → Set (Matrix (Fin n) (Fin n) K)} (hspan : ∀ i : I, Submodule.span K (P i) = ⊤) :
    ∃ L : List (I × Matrix (Fin n) (Fin n) K),
      L.length = finrank K S ∧ (∀ p ∈ L, p.2 ∈ P p.1) ∧ sequentialCut S resEval L = ⊥ := by
  suffices hgen : ∀ (k : ℕ) (W : Submodule K V), finrank K W = k → W ⊓ LinearMap.ker resEval = ⊥ →
      ∃ L : List (I × Matrix (Fin n) (Fin n) K),
        L.length = k ∧ (∀ p ∈ L, p.2 ∈ P p.1) ∧ sequentialCut W resEval L = ⊥ from
    hgen (finrank K S) S rfl hinj
  intro k
  induction k with
  | zero =>
    intro W hW _
    exact ⟨[], rfl, fun _ hp => (List.not_mem_nil hp).elim, Submodule.finrank_eq_zero.mp hW⟩
  | succ k ih =>
    intro W hW hinjW
    obtain ⟨i, proj, hprojP, hdrop⟩ :=
      exists_single_projector_finrank_drop (by omega : 0 < finrank K W) resEval hinjW hspan
    let W' : Submodule K V := W ⊓ LinearMap.ker (cocycleTraceForm resEval i proj)
    have hW' : finrank K W' = k := by
      change finrank K W' + 1 = finrank K W at hdrop
      omega
    have hinjW' : W' ⊓ LinearMap.ker resEval = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx => by
      have hxW : x ∈ W ⊓ LinearMap.ker resEval := ⟨hx.1.1, hx.2⟩
      rwa [hinjW, Submodule.mem_bot] at hxW
    obtain ⟨L', hlen', hmem', hcut'⟩ := ih W' hW' hinjW'
    refine ⟨(i, proj) :: L', by simp [hlen'], ?_, by simpa [sequentialCut] using hcut'⟩
    intro p hp
    exact (List.mem_cons.mp hp).elim (fun h => h ▸ hprojP) (hmem' p)

/-- Global archimedean-versus-crystalline polarized dimension balance across `dF` real places. -/
theorem cht_polarized_archimedean_balance (K : Type*) [Field K] [CharZero K] (dF n : ℕ) :
    dF * finrank K (polarizedMinusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K)) +
      dF * finrank K (polarizedPlusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K)) =
      dF * (n ^ 2) := by
  have hplus := two_mul_finrank_polarizedPlus_id K n
  have hminus := two_mul_finrank_polarizedMinus_id K n
  have hquad : n * (n + 1) + (n ^ 2 - n) = 2 * n ^ 2 := by
    have hnle : n ≤ n ^ 2 := by
      rw [sq]
      exact Nat.le_mul_self n
    zify [hnle]
    ring
  have hsum :
      finrank K (polarizedMinusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K)) +
        finrank K (polarizedPlusSubmodule (1 : Matrix.GeneralLinearGroup (Fin n) K)) = n ^ 2 := by
    omega
  rw [← mul_add, hsum]

/-- **Greenberg-Wiles / Taylor-Wiles Patching Generator Balance (Thorne §7 Thm. 7.1)** across all
Taylor-Wiles congruence levels `N ≥ 1`. -/
theorem greenberg_wiles_patching_balance {l n t r N dSel dDual dSelQ dDualQ : ℕ}
    (hl : 2 ≤ l) (hN : 1 ≤ N) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hbal : dSel = dDual) (hvan : dDualQ = 0) (hgw : dSelQ + dDual = dSel + r + dDualQ) :
    1 < l ^ N ∧ 1 ≤ n ^ 2 * t ∧ dSelQ = r ∧ dSelQ + (n ^ 2 * t - 1) = r + (n ^ 2 * t - 1) := by
  have hpow : 1 < l ^ N := one_lt_pow₀ (by omega : 1 < l) (by omega : N ≠ 0)
  have hsq1 : 1 ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hn hn
  have hnt : 1 ≤ n ^ 2 * t := Nat.mul_le_mul hsq1 ht
  have heq : dSelQ = r := by omega
  exact ⟨hpow, hnt, heq, by rw [heq]⟩

/-! ### 4. Closed Dihedral / Small-Image Polarized CM Realizations -/

private theorem span_eq_top_of_mem_single {K : Type*} [CommRing K] {n : ℕ}
    {S : Submodule K (Matrix (Fin n) (Fin n) K)}
    (h : ∀ i j : Fin n, Matrix.single i j (1 : K) ∈ S) : S = ⊤ :=
  eq_top_iff.mpr fun M _ => by
    rw [Matrix.matrix_eq_sum_single M]
    refine Submodule.sum_mem S fun i _ => Submodule.sum_mem S fun j _ => ?_
    have hsmul : M i j • Matrix.single i j (1 : K) = Matrix.single i j (M i j) := by
      ext a b
      simp [Matrix.single_apply]
    rw [← hsmul]
    exact Submodule.smul_mem S (M i j) (h i j)

/-- Explicit `4`-element dihedral / small-image Frobenius root-projector frame in
`Matrix (Fin 2) (Fin 2) (ZMod 11)` from `D_{20} ≤ GL_2(ZMod 11)` at eigenvalues `2, 3, 1, 10`. -/
def dihedralFrame11 : AuxiliaryFrame (ZMod 11) 2 4 where
  frobMat := ![Matrix.of ![![2, 0], ![0, 6]], Matrix.of ![![4, 0], ![0, 3]],
    Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 2], ![6, 0]]]
  eigenval := ![2, 3, 1, 10]
  rootProj := ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![0, 1]],
    Matrix.of ![![6, 6], ![6, 6]], Matrix.of ![![6, 10], ![8, 6]]]

/-- `dihedralFrame11` is a valid spectral Frobenius frame with pairwise distinct eigenvalues. -/
theorem dihedralFrame11_isSpectralFrame :
    IsSpectralFrame dihedralFrame11 ∧ Function.Injective dihedralFrame11.eigenval := by
  unfold IsSpectralFrame IsSimpleEigenprojector
  exact ⟨by decide, by decide⟩

/-- `dihedralFrame11` spans `Mat_2(ZMod 11)` and kills `ker (localTraceEval dihedralFrame11)`. -/
theorem dihedralFrame11_adequate_and_vanish :
    IsAdequateSpan dihedralFrame11 ∧
      LinearMap.ker (localTraceEval dihedralFrame11) = ⊥ ∧
      localTraceEval dihedralFrame11 (Matrix.single 0 0 1) 0 = 1 := by
  have hP : ∀ j : Fin 4, dihedralFrame11.rootProj j ∈ projSpan dihedralFrame11 :=
    fun j => Submodule.subset_span ⟨j, rfl⟩
  have hE00 : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) (ZMod 11)) ∈ projSpan dihedralFrame11 :=
    (show Matrix.single 0 0 1 = dihedralFrame11.rootProj 0 by decide) ▸ hP 0
  have hE11 : (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) (ZMod 11)) ∈ projSpan dihedralFrame11 :=
    (show Matrix.single 1 1 1 = dihedralFrame11.rootProj 1 by decide) ▸ hP 1
  have hE10 : (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) (ZMod 11)) ∈
      projSpan dihedralFrame11 := by
    rw [show (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) (ZMod 11)) =
      (9 : ZMod 11) • dihedralFrame11.rootProj 0 + (9 : ZMod 11) • dihedralFrame11.rootProj 1 +
        (10 : ZMod 11) • dihedralFrame11.rootProj 2 +
        (5 : ZMod 11) • dihedralFrame11.rootProj 3 by decide]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hP 0))
      (Submodule.smul_mem _ _ (hP 1))) (Submodule.smul_mem _ _ (hP 2)))
      (Submodule.smul_mem _ _ (hP 3))
  have hE01 : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) (ZMod 11)) ∈
      projSpan dihedralFrame11 := by
    rw [show (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) (ZMod 11)) =
      (1 : ZMod 11) • dihedralFrame11.rootProj 0 + (1 : ZMod 11) • dihedralFrame11.rootProj 1 +
        (3 : ZMod 11) • dihedralFrame11.rootProj 2 +
        (6 : ZMod 11) • dihedralFrame11.rootProj 3 by decide]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hP 0))
      (Submodule.smul_mem _ _ (hP 1))) (Submodule.smul_mem _ _ (hP 2)))
      (Submodule.smul_mem _ _ (hP 3))
  have hspan : IsAdequateSpan dihedralFrame11 := span_eq_top_of_mem_single fun i j => by
    fin_cases i
    · fin_cases j
      · exact hE00
      · exact hE01
    · fin_cases j
      · exact hE10
      · exact hE11
  exact ⟨hspan, (mem_ker_and_vanish_localTraceEval dihedralFrame11 0).2 hspan, by decide⟩

/-- Ground realization of `cocycleTraceMap`, `augmentedSelmer`, `cocycleTraceForm`, and
`sequentialCut` on `dihedralFrame11`. -/
theorem dihedralFrame11_cocycle_vanish :
    cocycleTraceMap
        (LinearMap.id : (Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 11)) →ₗ[ZMod 11] _)
        (fun _ => (0 : Fin 2)) dihedralFrame11 (fun _ => Matrix.single 0 0 1) 0 = 1 ∧
      augmentedSelmer (⊥ : Submodule (ZMod 11) (Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 11)))
        LinearMap.id (fun _ => (0 : Fin 2)) dihedralFrame11 = ⊥ ∧
      cocycleTraceForm
        (LinearMap.id : (Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 11)) →ₗ[ZMod 11] _)
        (0 : Fin 2) (Matrix.single 0 0 1) (fun _ => Matrix.single 0 0 1) = 1 ∧
      sequentialCut (⊥ : Submodule (ZMod 11) (Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 11)))
        LinearMap.id [((0 : Fin 2), Matrix.single 0 0 1)] = ⊥ := by
  refine ⟨?_, by simp [augmentedSelmer], by simp [cocycleTraceForm], by simp [sequentialCut]⟩
  change Matrix.trace (Matrix.single 0 0 (1 : ZMod 11) * dihedralFrame11.rootProj 0) = 1
  decide

/-- Explicit triple of split Taylor-Wiles primes `(23, 67, 89)` congruent to `1` modulo `11`. -/
def splitPrimes11 : Fin 3 → ℕ := ![23, 67, 89]

/-- Explicit computable tame inertia unit `2 ∈ (ZMod 23)ˣ` (`2 * 12 = 24 ≡ 1 mod 23`). -/
def tameGen23 : (ZMod 23)ˣ := ⟨2, 12, by decide, by decide⟩

/-- Explicit computable tame inertia unit `2 ∈ (ZMod 89)ˣ` (`2 * 45 = 90 ≡ 1 mod 89`). -/
def tameGen89 : (ZMod 89)ˣ := ⟨2, 45, by decide, by decide⟩

/-- Verification of `IsAuxiliaryPrime 11 1` at `23, 67, 89` and exact order `11` of tame units. -/
theorem splitPrimes11_auxiliary_and_orders :
    IsAuxiliaryPrime 11 1 (splitPrimes11 0) ∧
      IsAuxiliaryPrime 11 1 (splitPrimes11 1) ∧
      IsAuxiliaryPrime 11 1 (splitPrimes11 2) ∧
      (orderOf tameGen23 = 11 ∧ orderOf tameGen89 = 11) := by
  have hp11 : Nat.Prime 11 := by decide
  refine ⟨⟨hp11, by decide, le_rfl, by decide⟩, ⟨hp11, by decide, le_rfl, by decide⟩,
    ⟨hp11, by decide, le_rfl, by decide⟩, ?_, ?_⟩
  · rcases hp11.eq_one_or_self_of_dvd (orderOf tameGen23)
      (orderOf_dvd_of_pow_eq_one (by decide : tameGen23 ^ 11 = 1)) with h1 | h11
    · exact False.elim ((by decide : tameGen23 ≠ 1) (orderOf_eq_one_iff.mp h1))
    · exact h11
  · rcases hp11.eq_one_or_self_of_dvd (orderOf tameGen89)
      (orderOf_dvd_of_pow_eq_one (by decide : tameGen89 ^ 11 = 1)) with h1 | h11
    · exact False.elim ((by decide : tameGen89 ≠ 1) (orderOf_eq_one_iff.mp h1))
    · exact h11

/-- Characteristic-zero polarized Frobenius root-projector frame in `Matrix (Fin 2) (Fin 2) ℚ`. -/
def polarizedFrameRat : AuxiliaryFrame ℚ 2 4 where
  frobMat :=
    ![Matrix.diagonal ![(2 : ℚ), -2], Matrix.diagonal ![(5 : ℚ), 3],
      (transvectionUnit (K := ℚ) Fin.zero_ne_one).val * Matrix.diagonal ![(1 : ℚ), -3] *
        (transvectionUnit (K := ℚ) Fin.zero_ne_one).inv,
      (transvectionUnit (K := ℚ) Fin.zero_ne_one.symm).val * Matrix.diagonal ![(4 : ℚ), -1] *
        (transvectionUnit (K := ℚ) Fin.zero_ne_one.symm).inv]
  eigenval := ![2, 3, 1, -1]
  rootProj := ![Matrix.single 0 0 1, Matrix.single 1 1 1,
    Matrix.single 0 0 1 + Matrix.single 0 1 1, Matrix.single 1 1 1 + Matrix.single 1 0 1]

/-- Ground verification of `IsSpectralFrame`, `IsAdequateSpan`, and kernel vanishing over `ℚ`. -/
theorem polarizedFrameRat_spectral_and_span :
    IsSpectralFrame polarizedFrameRat ∧
      IsAdequateSpan polarizedFrameRat ∧
      LinearMap.ker (localTraceEval polarizedFrameRat) = ⊥ := by
  have hspec : IsSpectralFrame polarizedFrameRat := by
    intro j
    fin_cases j
    · exact isSimpleEigenprojector_single_diagonal ![(2 : ℚ), -2] 0
    · exact isSimpleEigenprojector_single_diagonal ![(5 : ℚ), 3] 1
    · dsimp only [polarizedFrameRat, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
      rw [← transvectionUnit_conj_single (K := ℚ) Fin.zero_ne_one]
      exact isSimpleEigenprojector_units_conj _
        (isSimpleEigenprojector_single_diagonal ![(1 : ℚ), -3] 0)
    · dsimp only [polarizedFrameRat]
      change IsSimpleEigenprojector
        ((transvectionUnit (K := ℚ) Fin.zero_ne_one.symm).val * Matrix.diagonal ![(4 : ℚ), -1] *
          (transvectionUnit (K := ℚ) Fin.zero_ne_one.symm).inv)
        (Matrix.single 1 1 1 + Matrix.single 1 0 1) (![(2 : ℚ), 3, 1, -1] 3)
      rw [show (![(2 : ℚ), 3, 1, -1] : Fin 4 → ℚ) 3 = (![(4 : ℚ), -1] : Fin 2 → ℚ) 1 by rfl,
        ← transvectionUnit_conj_single (K := ℚ) Fin.zero_ne_one.symm]
      exact isSimpleEigenprojector_units_conj _
        (isSimpleEigenprojector_single_diagonal ![(4 : ℚ), -1] 1)
  have hP : ∀ j : Fin 4, polarizedFrameRat.rootProj j ∈ projSpan polarizedFrameRat :=
    fun j => Submodule.subset_span ⟨j, rfl⟩
  have hE01 : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ projSpan polarizedFrameRat := by
    rw [← add_sub_cancel_left (Matrix.single 0 0 (1 : ℚ)) (Matrix.single 0 1 1)]
    exact sub_mem (hP 2) (hP 0)
  have hE10 : (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ projSpan polarizedFrameRat := by
    rw [← add_sub_cancel_left (Matrix.single 1 1 (1 : ℚ)) (Matrix.single 1 0 1)]
    exact sub_mem (hP 3) (hP 1)
  have hspan : IsAdequateSpan polarizedFrameRat := span_eq_top_of_mem_single fun i j => by
    fin_cases i
    · fin_cases j
      · exact hP 0
      · exact hE01
    · fin_cases j
      · exact hE10
      · exact hP 1
  exact ⟨hspec, hspan, (mem_ker_and_vanish_localTraceEval polarizedFrameRat 0).2 hspan⟩

/-- Closed `0`-binder characteristic-zero ground realization over `ℚ`. -/
theorem polarizedRat_lagrange_ground :
    (polarizedEndo (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) (Matrix.single 0 0 1) =
        -Matrix.single 0 0 1 ∧
      traceDualEquiv ℚ 2 (Matrix.single 0 0 1) (Matrix.single 0 0 1) = 1) ∧
    (polarizedPlusProj (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) (Matrix.single 0 1 1) ∈
        polarizedPlusSubmodule (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) ∧
      polarizedMinusProj (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) (Matrix.single 0 0 1) ∈
        polarizedMinusSubmodule (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ)) ∧
    lagrangeProj (Matrix.diagonal ![(2 : ℚ), -2]) ![(2 : ℚ), -2] 0 = Matrix.single 0 0 1 ∧
    IsSimpleEigenroot (Matrix.diagonal ![(2 : ℚ), -2]) 2 := by
  have hinj : Function.Injective ![(2 : ℚ), -2] := by decide
  have h1T : (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ).val.transpose =
      (1 : ℚ) • (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ).val := by simp
  have htr : traceDualEquiv ℚ 2 (Matrix.single 0 0 1) (Matrix.single 0 0 1) = 1 := by
    change Matrix.trace (Matrix.single (0 : Fin 2) 0 (1 : ℚ) * Matrix.single 0 0 1) = 1
    rw [trace_mul_single, Matrix.single_apply_same]
  refine ⟨⟨?_, htr⟩,
    ⟨(polarizedProj_mem_and_sum 1 h1T (one_pow 2) (Matrix.single 0 1 1)).1,
     (polarizedProj_mem_and_sum 1 h1T (one_pow 2) (Matrix.single 0 0 1)).2.1⟩,
    lagrangeProj_diagonal_eq_single hinj 0, isSimpleEigenroot_diagonal hinj 0⟩
  ext i j
  change polarizedAdjoint 1 (Matrix.single 0 0 1) i j =
    (-Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) i j
  simp [polarizedAdjoint]

/-- Explicit `9`-element rank-`3` Frobenius root-projector frame over `ZMod 13` (`l = 13 ≥ 2(3+3)`)
with distinct eigenvalues `1, 2, ..., 9 ∈ ZMod 13`. -/
def ternaryFrame13 : AuxiliaryFrame (ZMod 13) 3 9 where
  frobMat k :=
    let r : Fin 3 := (![0, 1, 2, 0, 1, 0, 2, 1, 2] : Fin 9 → Fin 3) k
    let c : Fin 3 := (![0, 1, 2, 1, 0, 2, 0, 2, 1] : Fin 9 → Fin 3) k
    let d : Fin 3 → ZMod 13 := fun x =>
      if x = r then (k.val + 1 : ZMod 13) else (k.val + 4 : ZMod 13)
    if hab : r = c then Matrix.diagonal d
    else (transvectionUnit (K := ZMod 13) hab).val * Matrix.diagonal d *
      (transvectionUnit (K := ZMod 13) hab).inv
  eigenval k := (k.val + 1 : ZMod 13)
  rootProj k :=
    let r : Fin 3 := (![0, 1, 2, 0, 1, 0, 2, 1, 2] : Fin 9 → Fin 3) k
    let c : Fin 3 := (![0, 1, 2, 1, 0, 2, 0, 2, 1] : Fin 9 → Fin 3) k
    if r = c then Matrix.single r r 1 else Matrix.single r r 1 + Matrix.single r c 1

/-- `ternaryFrame13` is a spectral rank-`3` Frobenius frame over `ZMod 13` whose `9` projectors
span `Matrix (Fin 3) (Fin 3) (ZMod 13)` and annihilate `ker (localTraceEval ternaryFrame13)`. -/
theorem ternaryFrame13_spectral_and_span :
    IsSpectralFrame ternaryFrame13 ∧
      IsAdequateSpan ternaryFrame13 ∧
      LinearMap.ker (localTraceEval ternaryFrame13) = ⊥ := by
  let rowAt : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 0, 2, 1, 2]
  let colAt : Fin 9 → Fin 3 := ![0, 1, 2, 1, 0, 2, 0, 2, 1]
  have hP : ∀ k : Fin 9, ternaryFrame13.rootProj k ∈ projSpan ternaryFrame13 :=
    fun k => Submodule.subset_span ⟨k, rfl⟩
  have hdiag : ∀ i : Fin 3,
      (Matrix.single i i 1 : Matrix (Fin 3) (Fin 3) (ZMod 13)) ∈ projSpan ternaryFrame13 := by
    intro i
    fin_cases i
    · exact hP 0
    · exact hP 1
    · exact hP 2
  have hoff : ∀ k : Fin 9, rowAt k ≠ colAt k →
      (Matrix.single (rowAt k) (colAt k) 1 : Matrix (Fin 3) (Fin 3) (ZMod 13)) ∈
        projSpan ternaryFrame13 := fun k hne => by
    have hproj : ternaryFrame13.rootProj k =
        Matrix.single (rowAt k) (rowAt k) 1 + Matrix.single (rowAt k) (colAt k) 1 := by
      simp [ternaryFrame13, rowAt, colAt, hne]
    rw [show (Matrix.single (rowAt k) (colAt k) 1 : Matrix (Fin 3) (Fin 3) (ZMod 13)) =
      ternaryFrame13.rootProj k - Matrix.single (rowAt k) (rowAt k) 1 by
      rw [hproj, add_sub_cancel_left]]
    exact sub_mem (hP k) (hdiag (rowAt k))
  have hspan : IsAdequateSpan ternaryFrame13 := span_eq_top_of_mem_single fun a b => by
    fin_cases a
    · fin_cases b
      · exact hdiag 0
      · exact hoff 3 (by decide)
      · exact hoff 5 (by decide)
    · fin_cases b
      · exact hoff 4 (by decide)
      · exact hdiag 1
      · exact hoff 7 (by decide)
    · fin_cases b
      · exact hoff 6 (by decide)
      · exact hoff 8 (by decide)
      · exact hdiag 2
  have hspec : IsSpectralFrame ternaryFrame13 := by
    unfold IsSpectralFrame IsSimpleEigenprojector
    decide
  exact ⟨hspec, hspan, (mem_ker_and_vanish_localTraceEval ternaryFrame13 0).2 hspan⟩

/-! ### 5. Sharpness Counterexamples -/

/-- Reducible diagonal-only Frobenius root-projector frame `{E_{00}, E_{11}}` over `ZMod 11`. -/
def deficientFrame11 : AuxiliaryFrame (ZMod 11) 2 2 where
  frobMat := ![Matrix.of ![![2, 0], ![0, 6]], Matrix.of ![![4, 0], ![0, 3]]]
  eigenval := ![2, 3]
  rootProj := ![Matrix.single 0 0 1, Matrix.single 1 1 1]

/-- Ground spectral properties and off-diagonal vanishing on `deficientFrame11`. -/
theorem deficientFrame11_spectral_and_offDiag :
    IsSpectralFrame deficientFrame11 ∧
      localTraceEval deficientFrame11 (Matrix.single 0 0 1) 0 = 1 ∧
      deficientFrame11.eigenval 0 = 2 ∧
      (∀ Y ∈ projSpan deficientFrame11, Y 0 1 = 0 ∧ Y 1 0 = 0) := by
  have hspec : IsSpectralFrame deficientFrame11 := by
    unfold IsSpectralFrame IsSimpleEigenprojector
    decide
  refine ⟨hspec, by decide, rfl, fun Y hY => Submodule.span_induction ?_ ⟨rfl, rfl⟩ ?_ ?_ hY⟩
  · rintro Z ⟨j, rfl⟩
    fin_cases j
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  · exact fun A B _ _ hA hB => ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  · exact fun c A _ hA => ⟨by simp [hA.1], by simp [hA.2]⟩

/-- **Sharpness (A) — Deficient Non-Adequate Reducible Frame**: `deficientFrame11` fails
`IsAdequateSpan` and leaves both off-diagonal units `E_{01}, E_{10}` in `ker ≠ ⊥`. -/
theorem sharpness_deficient_non_adequate_mod11 :
    ¬ IsAdequateSpan deficientFrame11 ∧
      Matrix.single 0 1 (1 : ZMod 11) ∈ LinearMap.ker (localTraceEval deficientFrame11) ∧
      Matrix.single 1 0 (1 : ZMod 11) ∈ LinearMap.ker (localTraceEval deficientFrame11) ∧
      LinearMap.ker (localTraceEval deficientFrame11) ≠ ⊥ := by
  have hmem01 : Matrix.single 0 1 (1 : ZMod 11) ∈
      LinearMap.ker (localTraceEval deficientFrame11) := LinearMap.mem_ker.mpr (by decide)
  refine ⟨fun hspan => ?_, hmem01, LinearMap.mem_ker.mpr (by decide), fun hbot => ?_⟩
  · have hmem_top : Matrix.single 0 1 (1 : ZMod 11) ∈ projSpan deficientFrame11 := by
      rw [hspan]
      trivial
    exact (by decide : (Matrix.single 0 1 (1 : ZMod 11)) 0 1 ≠ 0)
      (deficientFrame11_spectral_and_offDiag.2.2.2 _ hmem_top).1
  · rw [hbot, Submodule.mem_bot] at hmem01
    exact (by decide : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 11)) ≠ 0) hmem01

/-- **Sharpness (B) — Repeated Frobenius Eigenvalue Degeneracy**: on `α • 1 ∈ Mat_2(K)`, `α` is
not a simple root, no polynomial `aeval (α • 1) f` is a simple eigenprojector, yet distinct
non-polynomial projectors `single 0 0 1 ≠ single 1 1 1` satisfy `IsSimpleEigenprojector`. -/
theorem sharpness_scalar_frobenius_degeneracy {K : Type*} [Field K] (α : K) :
    ¬ IsSimpleEigenroot (α • (1 : Matrix (Fin 2) (Fin 2) K)) α ∧
      (∀ f : Polynomial K,
        ¬ IsSimpleEigenprojector (α • (1 : Matrix (Fin 2) (Fin 2) K))
          (Polynomial.aeval (α • (1 : Matrix (Fin 2) (Fin 2) K)) f) α) ∧
      IsSimpleEigenprojector (α • (1 : Matrix (Fin 2) (Fin 2) K)) (Matrix.single 0 0 1) α ∧
      (Matrix.single 0 0 (1 : K) : Matrix (Fin 2) (Fin 2) K) ≠ Matrix.single 1 1 1 := by
  have hdiag : (α • (1 : Matrix (Fin 2) (Fin 2) K)) = Matrix.diagonal (fun _ : Fin 2 => α) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  refine ⟨fun hsimple => ?_, fun f hf => ?_, ?_, fun heq => ?_⟩
  · unfold IsSimpleEigenroot at hsimple
    rw [hdiag, Matrix.charpoly_diagonal, show (∏ _i : Fin 2, (Polynomial.X - Polynomial.C α)) =
      (Polynomial.X - Polynomial.C α) ^ 2 by simp [sq]] at hsimple
    have hne : (Polynomial.X - Polynomial.C α) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero α)
    exact ((Polynomial.rootMultiplicity_le_iff hne α 1).mp (le_of_eq hsimple)) dvd_rfl
  · set c : K := Polynomial.aeval α f
    have haeval : Polynomial.aeval (α • (1 : Matrix (Fin 2) (Fin 2) K)) f =
        c • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [← Algebra.algebraMap_eq_smul_one, Polynomial.aeval_algebraMap_apply,
        Algebra.algebraMap_eq_smul_one]
    rw [haeval] at hf
    rcases hf with ⟨hidem, htr, _, _⟩
    have hc2 : c * c = c := by
      simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hidem
    have htr2 : 2 * c = 1 := by
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
      simpa [mul_comm] using htr
    rcases mul_eq_zero.mp (by linear_combination hc2 : c * (c - 1) = 0) with hc0 | hc1
    · rw [hc0, mul_zero] at htr2
      exact zero_ne_one htr2
    · rw [sub_eq_zero.mp hc1, mul_one] at htr2
      exact one_ne_zero (by linear_combination htr2 : (1 : K) = 0)
  · rw [hdiag]
    exact isSimpleEigenprojector_single_diagonal (fun _ : Fin 2 => α) 0
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) heq
    simp at h00

/-- **Sharpness (C) — Failure of Taylor-Wiles Congruence at `q = 29`, `l = 11`**: `29` fails
`IsAuxiliaryPrime 11 1`, `11` is coprime to `|(ZMod 29)ˣ| = 28`, every Sylow `11`-subgroup of
`(ZMod 29)ˣ` has order `1`, and `(ZMod 29)ˣ` contains no element of order `11`. -/
theorem sharpness_non_auxiliary_prime_29 :
    ¬ IsAuxiliaryPrime 11 1 29 ∧
      Nat.Coprime 11 (Fintype.card (ZMod 29)ˣ) ∧
      (∀ S : Sylow 11 (ZMod 29)ˣ, Nat.card S = 1) ∧
      (∀ u : (ZMod 29)ˣ, orderOf u ≠ 11) := by
  have hcard : Fintype.card (ZMod 29)ˣ = 28 := by decide
  refine ⟨fun ⟨_, _, _, hmod⟩ => (by decide : ¬ (29 ≡ 1 [MOD 11 ^ 1])) hmod,
    hcard.symm ▸ (by decide : Nat.Coprime 11 28), fun S => ?_, fun u hu => ?_⟩
  · refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun x => ?_⟩
    obtain ⟨k, hk⟩ := S.isPGroup x
    have hdvd1 : orderOf (x : (ZMod 29)ˣ) ∣ 11 ^ k :=
      Subgroup.orderOf_coe x ▸ orderOf_dvd_of_pow_eq_one hk
    have hdvd2 : orderOf (x : (ZMod 29)ˣ) ∣ 28 := hcard ▸ orderOf_dvd_card
    have hg : orderOf (x : (ZMod 29)ˣ) ∣ 1 :=
      ((by decide : Nat.Coprime 11 28).pow_left k).gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2
    exact orderOf_eq_one_iff.mp (Subgroup.orderOf_coe x ▸ Nat.dvd_one.mp hg)
  · exact (by decide : ¬ (11 ∣ 28)) (hu ▸ hcard ▸ orderOf_dvd_card)

end NumberTheory.GaloisDeformation.ThorneDualVanish
