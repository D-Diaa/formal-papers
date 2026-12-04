module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local-Global Weil-Deligne Compatibility and Bad-Prime Monodromy for Polarized `GL_3`

This module develops the concrete algebraic theory of `3 × 3` Frobenius-semisimple Weil-Deligne
representations over `[Field K] [CharZero K]` at residue cardinality `2 ≤ q`, formalizing the
algebraic core of Caraiani's local-global monodromy purity and full `(Φ, N)` compatibility theorem
(*Duke Math. J.* 161, 2012, Theorem 1.1) upgrading Harris-Taylor semisimplified compatibility
(*Ann. of Math. Stud.* 151, 2001, Theorem VII.1.9) at bad primes `w ∤ ℓ`.

## Main declarations

* **Weil-Deligne pairs and `GL_3`-conjugation**: `qCast_ne_zero`, `qCast_ne_one`,
  `qCast_sq_ne_one`, `qUnit`, `WeilDelignePair`, `IsWDComm`, `IsWeilDelignePair`,
  `IsFrobSemisimple`, `conjFrob`, `conjMonodromy`, `conjWD`, `AreWDIso`, `conjMonodromy_pow`,
  `isWeilDelignePair_conjWD`, `trace_conjFrob`, `det_conjFrob`, `charpoly_conjFrob`,
  `invariants_of_areWDIso`.
* **Eigenvalue scaling and diagonal vanishing**: `wdComm_mulVec`,
  `weilDeligne_monodromy_eigenvector`, `weilDeligne_monodromy_sq_eigenvector`,
  `weilDeligne_eigenvalue_scale`, `diagGL_wdComm_diag_zero`, `monodromy_eq_zero_of_no_q_ratio`.
* **Bernstein-Zelevinsky Jordan classes and Tate `|det|⁻¹` twist**: `jordanPartitionVec`,
  `jordanPartitionVec_sum`, `subregularMonodromy`, `steinbergMonodromy`, `canonicalMonodromy`,
  `unramifiedPair`, `subregularEig`, `subregularPair`, `steinbergEig`, `steinbergPair`,
  `canonicalPair`, `IsUnramifiedClass`, `IsSubregularClass`, `IsSteinbergClass`,
  `weilDeligne_nilpotency_trichotomy`, `tateTwistFrob`, `tateTwistPair`, `det_tateTwistFrob`,
  `eigenvector_tateTwistFrob`.
* **Polarized conjugate-self-dual symmetry**: `IsRingInvolution`, `conjDualFrob`, `dualMonodromy`,
  `conjDualPair`, `IsPolarizedSelfDual`, `sesqPairing`, `sesqPairing_dualMonodromy_skew`,
  `dualMonodromy_unique_of_skew`, `sesqPairing_conjDualFrob_similitude`, `conjDualPair_involutive`,
  `isWeilDelignePair_conjDualPair`, `antiDiagInvolutionGL`, `isPolarizedSelfDual_steinbergPair`.
* **Caraiani monodromy filtration purity and `(Φ, N)` intertwining**: `monodromyWeightVec`,
  `weightSpreadSq`, `monodromyWeightVec_perm_inj`, `monodromyWeightVec_ramified_injective`,
  `WeightedWD3Triple`, `IsQWeightMap`, `IsPureWDTriple`, `perm_of_cubic_charpoly_eq`,
  `caraiani_monodromy_index_determined`, `caraiani_monodromy_rank_match`,
  `caraiani_pure_wd_areWDIso`, `caraiani_pure_wd_intertwining`.
* **Ground realizations (`q = 5, 7, 11` over `ℚ`) and sharpness**: `ratWeightAt`,
  `sharp_semisimple_only_ambiguous_without_purity`, `sharp_subregular_also_shares_steinberg_frob`,
  `sharp_nonRatio_eigenvalues_force_zero_monodromy`, `sharp_degenerate_q_eq_one_breaks_separation`,
  `sharp_unsigned_transpose_breaks_wd_commutation`.
-/

@[expose] public section

open Matrix Polynomial

namespace NumberTheory.Automorphic.LocalMonodromUn3

private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem fin3_forall2 {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) : ∀ i j : Fin 3, P i j :=
  fin3_forall (fin3_forall h00 h01 h02) (fin3_forall h10 h11 h12) (fin3_forall h20 h21 h22)

/-! ### 1. Residue cardinality units, `WeilDelignePair`, and `GL_3`-conjugation invariants -/

/-- For `q ≥ 2`, `(q : K) ≠ 0` in any characteristic-zero field. -/
theorem qCast_ne_zero {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) : (q : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)
/-- For `q ≥ 2`, `(q : K) ≠ 1` in any characteristic-zero field. -/
theorem qCast_ne_one {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) : (q : K) ≠ 1 :=
  Nat.cast_ne_one.mpr (by omega)

/-- For `q ≥ 2`, `(q : K) ^ 2 ≠ 1` in any characteristic-zero field. -/
theorem qCast_sq_ne_one {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) :
    (q : K) ^ 2 ≠ 1 := by
  have hmul : q * q ≠ 1 := by nlinarith
  intro hsq
  have hcast : ((q * q : ℕ) : K) = (1 : ℕ) := by
    push_cast
    simpa [sq] using hsq
  exact hmul (Nat.cast_injective hcast)

/-- The residue cardinality `q ≥ 2` bundled as an invertible unit in `Kˣ` via `Units.mk0`. -/
def qUnit (K : Type*) [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) : Kˣ :=
  Units.mk0 (q : K) (qCast_ne_zero hq)
/-- Coercing `qUnit K q hq` to `K` recovers `(q : K)`. -/
@[scoped simp] theorem coe_qUnit {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) :
    ((qUnit K q hq : Kˣ) : K) = (q : K) := rfl
/-- Coercing `(qUnit K q hq)⁻¹` to `K` recovers `(q : K)⁻¹`. -/
@[scoped simp] theorem coe_qUnit_inv {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) :
    (((qUnit K q hq)⁻¹ : Kˣ) : K) = (q : K)⁻¹ := by simp [qUnit]

/-- Concrete `3 × 3` Weil-Deligne operator pair `(Φ, N)` over a commutative ring `K`. -/
structure WeilDelignePair (K : Type*) [CommRing K] where
  /-- Invertible `3 × 3` Frobenius operator in `GL (Fin 3) K`. -/
  frob : GL (Fin 3) K
  /-- `3 × 3` nilpotent monodromy operator candidate in `Matrix (Fin 3) (Fin 3) K`. -/
  monodromy : Matrix (Fin 3) (Fin 3) K

/-- Extensionality for `WeilDelignePair` when Frobenius and monodromy operators agree. -/
theorem weilDelignePair_ext {K : Type*} [CommRing K] {W₁ W₂ : WeilDelignePair K}
    (hf : W₁.frob = W₂.frob) (hm : W₁.monodromy = W₂.monodromy) : W₁ = W₂ := by
  cases W₁
  cases W₂
  simp only [WeilDelignePair.mk.injEq]
  exact ⟨hf, hm⟩

/-- The Weil-Deligne commutation relation `Φ * N = (q : K) • (N * Φ)` at `q : ℕ`. -/
def IsWDComm {K : Type*} [CommRing K] (q : ℕ) (W : WeilDelignePair K) : Prop :=
  W.frob.val * W.monodromy = (q : K) • (W.monodromy * W.frob.val)
/-- Well-formedness predicate for a `3 × 3` Weil-Deligne pair: `N ^ 3 = 0` and `IsWDComm q W`. -/
def IsWeilDelignePair {K : Type*} [CommRing K] (q : ℕ) (W : WeilDelignePair K) : Prop :=
  W.monodromy ^ 3 = 0 ∧ IsWDComm q W
/-- Frobenius-semisimplicity predicate: `W.frob` is `GL_3(K)`-conjugate to `TauCeti.diagGL eig`. -/
def IsFrobSemisimple {K : Type*} [CommRing K] (W : WeilDelignePair K) : Prop :=
  ∃ (P : GL (Fin 3) K) (eig : Fin 3 → Kˣ), P * W.frob * P⁻¹ = TauCeti.diagGL eig
/-- Conjugation of `Φ ∈ GL (Fin 3) K` by `P ∈ GL (Fin 3) K`. -/
def conjFrob {K : Type*} [CommRing K] (P Φ : GL (Fin 3) K) : GL (Fin 3) K := P * Φ * P⁻¹
/-- Conjugation of `N : Matrix (Fin 3) (Fin 3) K` by `P ∈ GL (Fin 3) K` via `(P⁻¹).val`. -/
def conjMonodromy {K : Type*} [CommRing K] (P : GL (Fin 3) K)
    (N : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  P.val * N * (P⁻¹ : GL (Fin 3) K).val
/-- Simultaneous `GL (Fin 3) K`-conjugation `(Φ, N) ↦ (P Φ P⁻¹, P N P⁻¹)` on `WeilDelignePair K`. -/
def conjWD {K : Type*} [CommRing K] (P : GL (Fin 3) K) (W : WeilDelignePair K) :
    WeilDelignePair K := ⟨conjFrob P W.frob, conjMonodromy P W.monodromy⟩
/-- Isomorphism predicate for `3 × 3` Weil-Deligne pairs via `GL (Fin 3) K`-conjugation. -/
def AreWDIso {K : Type*} [CommRing K] (W₁ W₂ : WeilDelignePair K) : Prop :=
  ∃ P : GL (Fin 3) K, conjWD P W₁ = W₂

/-- Conjugating the zero monodromy matrix yields zero. -/
@[scoped simp] theorem conjMonodromy_zero {K : Type*} [CommRing K] (P : GL (Fin 3) K) :
    conjMonodromy P (0 : Matrix (Fin 3) (Fin 3) K) = 0 := by simp [conjMonodromy]
/-- Group action law `conjMonodromy (P * Q) N = conjMonodromy P (conjMonodromy Q N)`. -/
theorem conjMonodromy_mul {K : Type*} [CommRing K] (P Q : GL (Fin 3) K)
    (N : Matrix (Fin 3) (Fin 3) K) :
    conjMonodromy (P * Q) N = conjMonodromy P (conjMonodromy Q N) := by
  simp [conjMonodromy, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
/-- Identity action law `conjWD 1 W = W`. -/
@[scoped simp] theorem conjWD_one {K : Type*} [CommRing K] (W : WeilDelignePair K) :
    conjWD 1 W = W := by
  refine weilDelignePair_ext ?_ ?_
  · simp [conjWD, conjFrob]
  · simp [conjWD, conjMonodromy]
/-- Composition law `conjWD (P * Q) W = conjWD P (conjWD Q W)`. -/
theorem conjWD_mul {K : Type*} [CommRing K] (P Q : GL (Fin 3) K) (W : WeilDelignePair K) :
    conjWD (P * Q) W = conjWD P (conjWD Q W) := by
  refine weilDelignePair_ext ?_ (conjMonodromy_mul P Q W.monodromy)
  simp [conjWD, conjFrob, _root_.mul_inv_rev, mul_assoc]
/-- Reflexivity of `AreWDIso`. -/
theorem areWDIso_refl {K : Type*} [CommRing K] (W : WeilDelignePair K) : AreWDIso W W :=
  ⟨1, conjWD_one W⟩
/-- Symmetry of `AreWDIso`. -/
theorem areWDIso_symm {K : Type*} [CommRing K] {W₁ W₂ : WeilDelignePair K}
    (h : AreWDIso W₁ W₂) : AreWDIso W₂ W₁ := by
  rcases h with ⟨P, rfl⟩
  refine ⟨P⁻¹, ?_⟩
  rw [← conjWD_mul, inv_mul_cancel, conjWD_one]
/-- Transitivity of `AreWDIso`. -/
theorem areWDIso_trans {K : Type*} [CommRing K] {W₁ W₂ W₃ : WeilDelignePair K}
    (h₁₂ : AreWDIso W₁ W₂) (h₂₃ : AreWDIso W₂ W₃) : AreWDIso W₁ W₃ := by
  rcases h₁₂ with ⟨P, rfl⟩
  rcases h₂₃ with ⟨Q, rfl⟩
  exact ⟨Q * P, conjWD_mul Q P W₁⟩

/-- Matrix powers commute with `GL (Fin 3) K`-conjugation: `(P N P⁻¹)^r = P N^r P⁻¹`. -/
theorem conjMonodromy_pow {K : Type*} [CommRing K] (P : GL (Fin 3) K)
    (N : Matrix (Fin 3) (Fin 3) K) (r : ℕ) :
    (conjMonodromy P N) ^ r = conjMonodromy P (N ^ r) := by
  induction r with
  | zero => simp [conjMonodromy]
  | succ r ih =>
    have hinv : (P⁻¹ : GL (Fin 3) K).val * P.val = 1 := by
      simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (inv_mul_cancel P)
    rw [pow_succ, ih, pow_succ]
    unfold conjMonodromy
    calc
      (P.val * N ^ r * (P⁻¹ : GL (Fin 3) K).val) * (P.val * N * (P⁻¹ : GL (Fin 3) K).val)
          = P.val * N ^ r * ((P⁻¹ : GL (Fin 3) K).val * P.val) * N * (P⁻¹ : GL (Fin 3) K).val := by
            simp only [Matrix.mul_assoc]
      _ = P.val * (N ^ r * N) * (P⁻¹ : GL (Fin 3) K).val := by
            rw [hinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]

/-- Conjugation by `P ∈ GL (Fin 3) K` preserves vanishing of `N ^ r = 0`. -/
theorem conjMonodromy_pow_eq_zero_iff {K : Type*} [CommRing K] (P : GL (Fin 3) K)
    (N : Matrix (Fin 3) (Fin 3) K) (r : ℕ) : (conjMonodromy P N) ^ r = 0 ↔ N ^ r = 0 := by
  rw [conjMonodromy_pow]
  refine ⟨fun h => ?_, fun h => by rw [h, conjMonodromy_zero]⟩
  have h2 : conjMonodromy P⁻¹ (conjMonodromy P (N ^ r)) = 0 := by rw [h, conjMonodromy_zero]
  rw [← conjMonodromy_mul, inv_mul_cancel] at h2
  simpa [conjMonodromy] using h2
/-- Conjugation by `P ∈ GL (Fin 3) K` preserves vanishing of `N`. -/
@[scoped simp] theorem conjMonodromy_eq_zero_iff {K : Type*} [CommRing K] (P : GL (Fin 3) K)
    (N : Matrix (Fin 3) (Fin 3) K) : conjMonodromy P N = 0 ↔ N = 0 := by
  simpa using conjMonodromy_pow_eq_zero_iff P N 1

/-- Closure of `IsWDComm q` under `GL_3(K)`-conjugation. -/
theorem isWDComm_conjWD {K : Type*} [CommRing K] {q : ℕ} (P : GL (Fin 3) K)
    {W : WeilDelignePair K} (hW : IsWDComm q W) : IsWDComm q (conjWD P W) := by
  have hinv : (P⁻¹ : GL (Fin 3) K).val * P.val = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (inv_mul_cancel P)
  have hmid : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      P.val * A * (P⁻¹ : GL (Fin 3) K).val * (P.val * B * (P⁻¹ : GL (Fin 3) K).val) =
        P.val * (A * B) * (P⁻¹ : GL (Fin 3) K).val := fun A B =>
    calc
      P.val * A * (P⁻¹ : GL (Fin 3) K).val * (P.val * B * (P⁻¹ : GL (Fin 3) K).val)
          = P.val * A * ((P⁻¹ : GL (Fin 3) K).val * P.val) * B * (P⁻¹ : GL (Fin 3) K).val := by
            simp only [Matrix.mul_assoc]
      _ = P.val * (A * B) * (P⁻¹ : GL (Fin 3) K).val := by
            rw [hinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  unfold IsWDComm at hW ⊢
  simp only [conjWD, conjFrob, conjMonodromy, Units.val_mul]
  rw [hmid, hmid, hW, Matrix.mul_smul, Matrix.smul_mul]

/-- Closure of `IsWeilDelignePair q` under `conjWD P`. -/
theorem isWeilDelignePair_conjWD {K : Type*} [CommRing K] {q : ℕ} (P : GL (Fin 3) K)
    {W : WeilDelignePair K} (hW : IsWeilDelignePair q W) : IsWeilDelignePair q (conjWD P W) :=
  ⟨(conjMonodromy_pow_eq_zero_iff P W.monodromy 3).mpr hW.1, isWDComm_conjWD P hW.2⟩
/-- Closure of `IsFrobSemisimple` under `conjWD`. -/
theorem isFrobSemisimple_conjWD {K : Type*} [CommRing K] (P : GL (Fin 3) K)
    {W : WeilDelignePair K} (hss : IsFrobSemisimple W) : IsFrobSemisimple (conjWD P W) := by
  rcases hss with ⟨Q, eig, hQ⟩
  refine ⟨Q * P⁻¹, eig, ?_⟩
  simp only [conjWD, conjFrob]
  calc
    Q * P⁻¹ * (P * W.frob * P⁻¹) * (Q * P⁻¹)⁻¹ = Q * W.frob * Q⁻¹ := by group
    _ = TauCeti.diagGL eig := hQ

/-- Trace invariance `(P Φ P⁻¹).trace = Φ.trace` for `P, Φ ∈ GL (Fin 3) K`. -/
@[scoped simp] theorem trace_conjFrob {K : Type*} [CommRing K] (P Φ : GL (Fin 3) K) :
    (conjFrob P Φ).val.trace = Φ.val.trace := by
  have hinv : (P⁻¹ : GL (Fin 3) K).val * P.val = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (inv_mul_cancel P)
  simp only [conjFrob, Units.val_mul]
  rw [Matrix.trace_mul_comm (P.val * Φ.val) (P⁻¹ : GL (Fin 3) K).val, ← Matrix.mul_assoc, hinv,
    Matrix.one_mul]
/-- Matrix-determinant invariance `(P Φ P⁻¹).val.det = Φ.val.det` in `K`. -/
@[scoped simp] theorem det_conjFrob {K : Type*} [CommRing K] (P Φ : GL (Fin 3) K) :
    (conjFrob P Φ).val.det = Φ.val.det := by
  have hu : Matrix.GeneralLinearGroup.det (conjFrob P Φ) = Matrix.GeneralLinearGroup.det Φ := by
    simp only [conjFrob, map_mul, map_inv]
    rw [mul_comm (Matrix.GeneralLinearGroup.det P), mul_assoc, mul_inv_cancel, mul_one]
  exact congrArg Units.val hu
/-- Characteristic polynomial invariance `(P Φ P⁻¹).val.charpoly = Φ.val.charpoly`. -/
@[scoped simp] theorem charpoly_conjFrob {K : Type*} [CommRing K] (P Φ : GL (Fin 3) K) :
    (conjFrob P Φ).val.charpoly = Φ.val.charpoly := by
  have hinv : (P⁻¹ : GL (Fin 3) K).val * P.val = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (inv_mul_cancel P)
  simp only [conjFrob, Units.val_mul]
  rw [Matrix.charpoly_mul_comm (P.val * Φ.val) (P⁻¹ : GL (Fin 3) K).val, ← Matrix.mul_assoc,
    hinv, Matrix.one_mul]
/-- Isomorphic Weil-Deligne pairs share Frobenius characteristic polynomial, trace, and `det`. -/
theorem invariants_of_areWDIso {K : Type*} [CommRing K] {W₁ W₂ : WeilDelignePair K}
    (hiso : AreWDIso W₁ W₂) : W₁.frob.val.charpoly = W₂.frob.val.charpoly ∧
      W₁.frob.val.trace = W₂.frob.val.trace ∧ W₁.frob.val.det = W₂.frob.val.det := by
  rcases hiso with ⟨P, rfl⟩
  exact ⟨(charpoly_conjFrob P W₁.frob).symm, (trace_conjFrob P W₁.frob).symm,
    (det_conjFrob P W₁.frob).symm⟩

/-! ### 2. Jordan-chain eigenvalue scaling and diagonal vanishing -/

/-- Action of `Φ * N = q • (N * Φ)` on a column vector `v : Fin 3 → K`. -/
theorem wdComm_mulVec {K : Type*} [CommRing K] {q : ℕ} {W : WeilDelignePair K}
    (hW : IsWDComm q W) (v : Fin 3 → K) :
    W.frob.val *ᵥ (W.monodromy *ᵥ v) = (q : K) • (W.monodromy *ᵥ (W.frob.val *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, hW, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
/-- Applying `N` to a `Φ`-eigenvector of eigenvalue `lam` yields a `(q * lam)`-eigenvector. -/
theorem weilDeligne_monodromy_eigenvector {K : Type*} [CommRing K] {q : ℕ}
    {W : WeilDelignePair K} (hW : IsWDComm q W) {v : Fin 3 → K} {lam : K}
    (hv : W.frob.val *ᵥ v = lam • v) :
    W.frob.val *ᵥ (W.monodromy *ᵥ v) = ((q : K) * lam) • (W.monodromy *ᵥ v) := by
  rw [wdComm_mulVec hW v, hv, Matrix.mulVec_smul, smul_smul]
/-- Applying `N ^ 2` to a `Φ`-eigenvector of eigenvalue `lam` yields a `(q² * lam)`-eigenvector. -/
theorem weilDeligne_monodromy_sq_eigenvector {K : Type*} [CommRing K] {q : ℕ}
    {W : WeilDelignePair K} (hW : IsWDComm q W) {v : Fin 3 → K} {lam : K}
    (hv : W.frob.val *ᵥ v = lam • v) :
    W.frob.val *ᵥ ((W.monodromy ^ 2) *ᵥ v) =
      ((q : K) ^ 2 * lam) • ((W.monodromy ^ 2) *ᵥ v) := by
  have h1 := weilDeligne_monodromy_eigenvector hW hv
  have h2 := weilDeligne_monodromy_eigenvector hW h1
  rw [sq W.monodromy, ← Matrix.mulVec_mulVec, h2, sq (q : K), mul_assoc]

/-- **Jordan-chain eigenvalue scaling theorem**: if `Φ v = lam • v`, `Φ (N v) = mu • (N v)`, and
`N v ≠ 0` under `IsWDComm q W` over `[Field K]`, then `mu = (q : K) * lam`. -/
theorem weilDeligne_eigenvalue_scale {K : Type*} [Field K] {q : ℕ} {W : WeilDelignePair K}
    (hW : IsWDComm q W) {v : Fin 3 → K} {lam mu : K} (hv : W.frob.val *ᵥ v = lam • v)
    (hNv : W.frob.val *ᵥ (W.monodromy *ᵥ v) = mu • (W.monodromy *ᵥ v))
    (hne : W.monodromy *ᵥ v ≠ 0) : mu = (q : K) * lam := by
  have hscale := weilDeligne_monodromy_eigenvector hW hv
  have hsub : (mu - (q : K) * lam) • (W.monodromy *ᵥ v) = 0 := by
    rw [sub_smul, ← hNv, ← hscale, sub_self]
  rcases smul_eq_zero.mp hsub with hzero | hcontra
  · exact sub_eq_zero.mp hzero
  · exact False.elim (hne hcontra)

/-- Over `[Field K]`, any nonzero `(i, j)` entry of `N` satisfying
`(diagGL eig) * N = q • (N * diagGL eig)` forces `(eig i : K) = (q : K) * (eig j : K)`. -/
theorem diagGL_wdComm_ratio_of_entry_ne_zero {K : Type*} [Field K] {q : ℕ} (eig : Fin 3 → Kˣ)
    {N : Matrix (Fin 3) (Fin 3) K}
    (hcomm : (TauCeti.diagGL eig).val * N = (q : K) • (N * (TauCeti.diagGL eig).val))
    {i j : Fin 3} (hne : N i j ≠ 0) : (eig i : K) = (q : K) * (eig j : K) := by
  have hij := congrFun (congrFun hcomm i) j
  rw [TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
    smul_eq_mul] at hij
  have hprod : ((eig i : K) - (q : K) * (eig j : K)) * N i j = 0 := by
    calc
      ((eig i : K) - (q : K) * (eig j : K)) * N i j
          = (eig i : K) * N i j - (q : K) * (N i j * (eig j : K)) := by ring
      _ = 0 := sub_eq_zero.mpr hij
  rcases mul_eq_zero.mp hprod with hdiff | hzero
  · exact sub_eq_zero.mp hdiff
  · exact False.elim (hne hzero)

/-- Over `[Field K] [CharZero K]` at `2 ≤ q`, every diagonal entry `N i i` vanishes. -/
theorem diagGL_wdComm_diag_zero {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q)
    (eig : Fin 3 → Kˣ) {N : Matrix (Fin 3) (Fin 3) K}
    (hcomm : (TauCeti.diagGL eig).val * N = (q : K) • (N * (TauCeti.diagGL eig).val))
    (i : Fin 3) : N i i = 0 := by
  by_contra hne
  have h1 : (1 : K) = (q : K) := by
    apply mul_right_cancel₀ (eig i).ne_zero
    simpa [one_mul] using diagGL_wdComm_ratio_of_entry_ne_zero eig hcomm hne
  exact qCast_ne_one hq h1.symm

/-- **Diagonal no-`q`-ratio monodromy vanishing**: if `(eig i : K) ≠ (q : K) * (eig j : K)` for all
`(i, j)`, then `(diagGL eig) * N = q • (N * diagGL eig)` forces `N = 0`. -/
theorem monodromy_eq_zero_of_no_q_ratio {K : Type*} [Field K] {q : ℕ} (eig : Fin 3 → Kˣ)
    (hnoratio : ∀ i j : Fin 3, (eig i : K) ≠ (q : K) * (eig j : K))
    {N : Matrix (Fin 3) (Fin 3) K}
    (hcomm : (TauCeti.diagGL eig).val * N = (q : K) • (N * (TauCeti.diagGL eig).val)) : N = 0 := by
  ext i j
  by_contra hne
  exact hnoratio i j (diagGL_wdComm_ratio_of_entry_ne_zero eig hcomm hne)

/-! ### 3. Bernstein-Zelevinsky Jordan classification and Tate `|det|⁻¹` twist -/

/-- Ordered Jordan block-size partition vector `(1, 1, 1)`, `(2, 1, 0)`, or `(3, 0, 0)` of `3`. -/
def jordanPartitionVec (idx : Fin 3) : Fin 3 → ℕ :=
  match idx with
  | 0 => ![1, 1, 1]
  | 1 => ![2, 1, 0]
  | 2 => ![3, 0, 0]
/-- Every `jordanPartitionVec idx` sums to `3` with leading block size `idx.val + 1`. -/
theorem jordanPartitionVec_sum (idx : Fin 3) :
    (∑ i : Fin 3, jordanPartitionVec idx i) = 3 ∧ jordanPartitionVec idx 0 = idx.val + 1 := by
  fin_cases idx
  · simp [jordanPartitionVec, Fin.sum_univ_three]
  · simp [jordanPartitionVec, Fin.sum_univ_three]
  · simp [jordanPartitionVec, Fin.sum_univ_three]

/-- Subregular nilpotent `3 × 3` Jordan matrix `E_{0,1} = Matrix.single 0 1 1`. -/
def subregularMonodromy (K : Type*) [Zero K] [One K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : K)
/-- Regular Steinberg nilpotent `3 × 3` Jordan matrix `E_{0,1} + E_{1,2}`. -/
def steinbergMonodromy (K : Type*) [AddZeroClass K] [One K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : K) + Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : K)
/-- Canonical `3 × 3` nilpotent Jordan matrix indexed by `idx : Fin 3`. -/
def canonicalMonodromy (K : Type*) [CommRing K] (idx : Fin 3) : Matrix (Fin 3) (Fin 3) K :=
  match idx with
  | 0 => 0
  | 1 => subregularMonodromy K
  | 2 => steinbergMonodromy K

/-- Over any nontrivial ring, `subregularMonodromy K` (`E_{0,1}`) is nonzero. -/
theorem subregularMonodromy_ne_zero {K : Type*} [CommRing K] [Nontrivial K] :
    subregularMonodromy K ≠ 0 := by
  intro h
  have h01 : subregularMonodromy K 0 1 = 0 := by rw [h, Matrix.zero_apply]
  simp [subregularMonodromy] at h01
/-- The square of `subregularMonodromy K` vanishes (`E_{0,1}^2 = 0`). -/
@[scoped simp] theorem subregularMonodromy_sq (K : Type*) [CommRing K] :
    (subregularMonodromy K) ^ 2 = 0 := by simp [sq, subregularMonodromy]
/-- The cube of `subregularMonodromy K` vanishes (`E_{0,1}^3 = 0`). -/
@[scoped simp] theorem subregularMonodromy_cubed (K : Type*) [CommRing K] :
    (subregularMonodromy K) ^ 3 = 0 := by rw [pow_succ, subregularMonodromy_sq, Matrix.zero_mul]
/-- Over any nontrivial ring, `steinbergMonodromy K` (`E_{0,1} + E_{1,2}`) is nonzero. -/
theorem steinbergMonodromy_ne_zero {K : Type*} [CommRing K] [Nontrivial K] :
    steinbergMonodromy K ≠ 0 := by
  intro h
  have h01 : steinbergMonodromy K 0 1 = 0 := by rw [h, Matrix.zero_apply]
  simp [steinbergMonodromy] at h01
/-- The square of `steinbergMonodromy K` equals `E_{0,2} = Matrix.single 0 2 1`. -/
@[scoped simp] theorem steinbergMonodromy_sq (K : Type*) [CommRing K] :
    (steinbergMonodromy K) ^ 2 = Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : K) := by
  simp [sq, steinbergMonodromy, add_mul, mul_add]
/-- Over any nontrivial ring, `(steinbergMonodromy K) ^ 2 = E_{0,2}` is nonzero. -/
theorem steinbergMonodromy_sq_ne_zero {K : Type*} [CommRing K] [Nontrivial K] :
    (steinbergMonodromy K) ^ 2 ≠ 0 := by
  rw [steinbergMonodromy_sq]
  intro h
  have h02 : Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : K) 0 2 = 0 := by rw [h, Matrix.zero_apply]
  simp at h02
/-- The cube of `steinbergMonodromy K` vanishes (`(E_{0,1} + E_{1,2})^3 = 0`). -/
@[scoped simp] theorem steinbergMonodromy_cubed (K : Type*) [CommRing K] :
    (steinbergMonodromy K) ^ 3 = 0 := by
  rw [pow_succ, steinbergMonodromy_sq]
  simp [steinbergMonodromy, Matrix.mul_add]

/-- Unramified / principal-series `3 × 3` Weil-Deligne pair `(diag(eig₀, eig₁, eig₂), 0)`. -/
def unramifiedPair {K : Type*} [CommRing K] (eig : Fin 3 → Kˣ) : WeilDelignePair K :=
  ⟨TauCeti.diagGL eig, 0⟩
/-- Eigenvalue triple `(q α, α, β)` of a subregular `GL_3` Weil-Deligne pair. -/
def subregularEig {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (α β : Kˣ) :
    Fin 3 → Kˣ := ![qUnit K q hq * α, α, β]
/-- Subregular / Klingen-parabolic `3 × 3` Weil-Deligne pair `(diag(q α, α, β), E_{0,1})`. -/
def subregularPair {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (α β : Kˣ) :
    WeilDelignePair K := ⟨TauCeti.diagGL (subregularEig q hq α β), subregularMonodromy K⟩
/-- Eigenvalue triple `(q² α, q α, α)` of a regular `GL_3`-Steinberg representation `St_3(α)`. -/
def steinbergEig {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (α : Kˣ) : Fin 3 → Kˣ :=
  ![(qUnit K q hq) ^ 2 * α, qUnit K q hq * α, α]
/-- Regular `GL_3`-Steinberg `3 × 3` Weil-Deligne pair `(diag(q² α, q α, α), E_{0,1} + E_{1,2})`. -/
def steinbergPair {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (α : Kˣ) :
    WeilDelignePair K := ⟨TauCeti.diagGL (steinbergEig q hq α), steinbergMonodromy K⟩
/-- Standard Jordan-basis Weil-Deligne candidate `(diagGL eig, canonicalMonodromy K idx)`. -/
def canonicalPair (K : Type*) [CommRing K] (idx : Fin 3) (eig : Fin 3 → Kˣ) : WeilDelignePair K :=
  ⟨TauCeti.diagGL eig, canonicalMonodromy K idx⟩

/-- Adjacent eigenvalue ratio `(subregularEig)₀ = q * (subregularEig)₁` in `subregularEig`. -/
theorem subregularEig_ratio {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (α β : Kˣ) :
    (subregularEig q hq α β 0 : K) = (q : K) * (subregularEig q hq α β 1 : K) := by
  simp [subregularEig]
/-- Adjacent `q`-ratios `(steinbergEig)₀ = q * (steinbergEig)₁` and `(steinbergEig)₁ = q * α`. -/
theorem steinbergEig_ratios {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (α : Kˣ) :
    (steinbergEig q hq α 0 : K) = (q : K) * (steinbergEig q hq α 1 : K) ∧
      (steinbergEig q hq α 1 : K) = (q : K) * (steinbergEig q hq α 2 : K) :=
  ⟨by simp [steinbergEig, sq, mul_assoc], by simp [steinbergEig]⟩
/-- Every `canonicalPair K idx eig` is Frobenius-semisimple and has `monodromy ^ 3 = 0`. -/
theorem isFrobSemisimple_canonicalPair {K : Type*} [CommRing K] (idx : Fin 3) (eig : Fin 3 → Kˣ) :
    IsFrobSemisimple (canonicalPair K idx eig) ∧ (canonicalMonodromy K idx) ^ 3 = 0 := by
  refine ⟨⟨1, eig, by simp [canonicalPair]⟩, ?_⟩
  fin_cases idx
  · simp [canonicalMonodromy]
  · exact subregularMonodromy_cubed K
  · exact steinbergMonodromy_cubed K
/-- Every `unramifiedPair eig` satisfies `IsWDComm q` and `IsWeilDelignePair q`. -/
theorem isWeilDelignePair_unramifiedPair {K : Type*} [CommRing K] (q : ℕ) (eig : Fin 3 → Kˣ) :
    IsWDComm q (unramifiedPair eig) ∧ IsWeilDelignePair q (unramifiedPair eig) :=
  ⟨by simp [IsWDComm, unramifiedPair],
    ⟨by simp [unramifiedPair], by simp [IsWDComm, unramifiedPair]⟩⟩

/-- Every `subregularPair q hq α β` satisfies `IsWeilDelignePair q` and `IsFrobSemisimple`. -/
theorem isWeilDelignePair_subregularPair {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 2 ≤ q) (α β : Kˣ) : IsWeilDelignePair q (subregularPair q hq α β) ∧
      IsFrobSemisimple (subregularPair q hq α β) := by
  refine ⟨⟨subregularMonodromy_cubed K, ?_⟩, ⟨1, subregularEig q hq α β, by simp [subregularPair]⟩⟩
  unfold IsWDComm subregularPair
  apply Matrix.ext
  simp_rw [TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
    smul_eq_mul]
  exact fin3_forall2 (by simp [subregularMonodromy, subregularEig])
    (by simp [subregularMonodromy, subregularEig]) (by simp [subregularMonodromy, subregularEig])
    (by simp [subregularMonodromy, subregularEig]) (by simp [subregularMonodromy, subregularEig])
    (by simp [subregularMonodromy, subregularEig]) (by simp [subregularMonodromy, subregularEig])
    (by simp [subregularMonodromy, subregularEig]) (by simp [subregularMonodromy, subregularEig])

/-- Every `steinbergPair q hq α` satisfies `IsWeilDelignePair q` and `IsFrobSemisimple`. -/
theorem isWeilDelignePair_steinbergPair {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 2 ≤ q) (α : Kˣ) :
    IsWeilDelignePair q (steinbergPair q hq α) ∧ IsFrobSemisimple (steinbergPair q hq α) := by
  refine ⟨⟨steinbergMonodromy_cubed K, ?_⟩, ⟨1, steinbergEig q hq α, by simp [steinbergPair]⟩⟩
  unfold IsWDComm steinbergPair
  apply Matrix.ext
  simp_rw [TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
    smul_eq_mul]
  exact fin3_forall2 (by simp [steinbergMonodromy, steinbergEig])
    (by simp [steinbergMonodromy, steinbergEig, sq, mul_assoc])
    (by simp [steinbergMonodromy, steinbergEig]) (by simp [steinbergMonodromy, steinbergEig])
    (by simp [steinbergMonodromy, steinbergEig]) (by simp [steinbergMonodromy, steinbergEig])
    (by simp [steinbergMonodromy, steinbergEig]) (by simp [steinbergMonodromy, steinbergEig])
    (by simp [steinbergMonodromy, steinbergEig])

private theorem charpoly_diagGL_three {K : Type*} [CommRing K] (d : Fin 3 → Kˣ) :
    (TauCeti.diagGL d).val.charpoly =
      (X - C (d 0 : K)) * (X - C (d 1 : K)) * (X - C (d 2 : K)) := by
  rw [TauCeti.diagGL_coe, Matrix.charpoly_diagonal, Fin.prod_univ_three]
/-- Explicit characteristic polynomial and determinant of `subregularPair q hq α β`. -/
theorem charpoly_and_det_subregularPair {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 2 ≤ q) (α β : Kˣ) :
    (subregularPair q hq α β).frob.val.charpoly =
        (X - C ((q : K) * (α : K))) * (X - C (α : K)) * (X - C (β : K)) ∧
      (subregularPair q hq α β).frob.val.det = (q : K) * (α : K) ^ 2 * (β : K) := by
  refine ⟨by simpa [subregularPair, subregularEig] using
    charpoly_diagGL_three (subregularEig q hq α β), ?_⟩
  simp only [subregularPair, TauCeti.diagGL_coe, Matrix.det_diagonal, Fin.prod_univ_three,
    subregularEig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Units.val_mul, coe_qUnit]
  ring
/-- Explicit characteristic polynomial and determinant of `steinbergPair q hq α`. -/
theorem charpoly_and_det_steinbergPair {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 2 ≤ q) (α : Kˣ) :
    (steinbergPair q hq α).frob.val.charpoly =
        (X - C ((q : K) ^ 2 * (α : K))) * (X - C ((q : K) * (α : K))) * (X - C (α : K)) ∧
      (steinbergPair q hq α).frob.val.det = (q : K) ^ 3 * (α : K) ^ 3 := by
  refine ⟨by simpa [steinbergPair, steinbergEig, Units.val_pow_eq_pow_val] using
    charpoly_diagGL_three (steinbergEig q hq α), ?_⟩
  simp only [steinbergPair, TauCeti.diagGL_coe, Matrix.det_diagonal, Fin.prod_univ_three,
    steinbergEig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Units.val_mul, Units.val_pow_eq_pow_val, coe_qUnit]
  ring

/-- Unramified nilpotency class `(1, 1, 1)`: `N = 0`. -/
def IsUnramifiedClass {K : Type*} [CommRing K] (W : WeilDelignePair K) : Prop := W.monodromy = 0
/-- Subregular / Klingen nilpotency class `(2, 1)`: `N ≠ 0` and `N ^ 2 = 0`. -/
def IsSubregularClass {K : Type*} [CommRing K] (W : WeilDelignePair K) : Prop :=
  W.monodromy ≠ 0 ∧ W.monodromy ^ 2 = 0
/-- Regular Steinberg nilpotency class `(3)`: `N ^ 2 ≠ 0` and `N ^ 3 = 0`. -/
def IsSteinbergClass {K : Type*} [CommRing K] (W : WeilDelignePair K) : Prop :=
  W.monodromy ^ 2 ≠ 0 ∧ W.monodromy ^ 3 = 0

/-- **Bernstein-Zelevinsky Jordan trichotomy**: every `3 × 3` Weil-Deligne pair is unramified,
subregular, or Steinberg. -/
theorem weilDeligne_nilpotency_trichotomy {K : Type*} [CommRing K] {q : ℕ}
    {W : WeilDelignePair K} (hW : IsWeilDelignePair q W) :
    IsUnramifiedClass W ∨ IsSubregularClass W ∨ IsSteinbergClass W := by
  by_cases h0 : W.monodromy = 0
  · exact Or.inl h0
  · by_cases h2 : W.monodromy ^ 2 = 0
    · exact Or.inr (Or.inl ⟨h0, h2⟩)
    · exact Or.inr (Or.inr ⟨h2, hW.1⟩)
/-- Canonical classification of the three model families into Jordan nilpotency classes. -/
theorem canonical_models_jordan_classes {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 2 ≤ q) (eig : Fin 3 → Kˣ) (α β : Kˣ) :
    IsUnramifiedClass (unramifiedPair eig) ∧ IsSubregularClass (subregularPair q hq α β) ∧
      IsSteinbergClass (steinbergPair q hq α) :=
  ⟨rfl, ⟨subregularMonodromy_ne_zero, subregularMonodromy_sq K⟩,
    ⟨steinbergMonodromy_sq_ne_zero, steinbergMonodromy_cubed K⟩⟩
/-- Invariance of all three Jordan nilpotency classes under `AreWDIso`. -/
theorem jordan_classes_invariant_of_areWDIso {K : Type*} [CommRing K]
    {W₁ W₂ : WeilDelignePair K} (hiso : AreWDIso W₁ W₂) :
    (IsUnramifiedClass W₁ ↔ IsUnramifiedClass W₂) ∧
      (IsSubregularClass W₁ ↔ IsSubregularClass W₂) ∧
      (IsSteinbergClass W₁ ↔ IsSteinbergClass W₂) := by
  rcases hiso with ⟨P, rfl⟩
  have h0 := conjMonodromy_eq_zero_iff P W₁.monodromy
  have h2 := conjMonodromy_pow_eq_zero_iff P W₁.monodromy 2
  have h3 := conjMonodromy_pow_eq_zero_iff P W₁.monodromy 3
  exact ⟨h0.symm,
    ⟨fun ⟨hn, hs⟩ => ⟨mt h0.mp hn, h2.mpr hs⟩, fun ⟨hn, hs⟩ => ⟨mt h0.mpr hn, h2.mp hs⟩⟩,
    ⟨fun ⟨hn, hc⟩ => ⟨mt h2.mp hn, h3.mpr hc⟩, fun ⟨hn, hc⟩ => ⟨mt h2.mpr hn, h3.mp hc⟩⟩⟩
/-- Pairwise non-isomorphism across distinct Jordan nilpotency classes. -/
theorem not_areWDIso_across_jordan_classes {K : Type*} [CommRing K] {W₀ W₁ W₂ : WeilDelignePair K}
    (h0 : IsUnramifiedClass W₀) (h1 : IsSubregularClass W₁) (h2 : IsSteinbergClass W₂) :
    ¬ AreWDIso W₀ W₁ ∧ ¬ AreWDIso W₀ W₂ ∧ ¬ AreWDIso W₁ W₂ := by
  refine ⟨fun hiso => h1.1 ((jordan_classes_invariant_of_areWDIso hiso).1.mp h0), ?_,
    fun hiso => h2.1 ((jordan_classes_invariant_of_areWDIso hiso).2.1.mp h1).2⟩
  intro hiso
  have hz : W₂.monodromy = 0 := (jordan_classes_invariant_of_areWDIso hiso).1.mp h0
  apply h2.1
  rw [hz, sq, Matrix.zero_mul]

/-- Harris-Taylor `|det|⁻¹` local Langlands Frobenius twist `Φ ↦ q⁻¹ • Φ` in `GL (Fin 3) K`. -/
def tateTwistFrob {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (Φ : GL (Fin 3) K) :
    GL (Fin 3) K := Matrix.GeneralLinearGroup.scalar (Fin 3) (qUnit K q hq)⁻¹ * Φ
/-- Harris-Taylor `|det|⁻¹` local Langlands twist `(Φ, N) ↦ (q⁻¹ Φ, N)` on `WeilDelignePair K`. -/
def tateTwistPair {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q)
    (W : WeilDelignePair K) : WeilDelignePair K := ⟨tateTwistFrob q hq W.frob, W.monodromy⟩
/-- Underlying matrix of `tateTwistFrob q hq Φ` is `(q : K)⁻¹ • Φ.val`. -/
@[scoped simp] theorem coe_tateTwistFrob {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q)
    (Φ : GL (Fin 3) K) : (tateTwistFrob q hq Φ).val = (q : K)⁻¹ • Φ.val := by
  rw [tateTwistFrob, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, coe_qUnit_inv,
    Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
/-- Preservation of `IsWeilDelignePair q` under `tateTwistPair q hq`. -/
theorem isWeilDelignePair_tateTwistPair {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q)
    {W : WeilDelignePair K} (hW : IsWeilDelignePair q W) :
    IsWeilDelignePair q (tateTwistPair q hq W) := by
  refine ⟨hW.1, ?_⟩
  unfold IsWDComm tateTwistPair
  dsimp only
  rw [coe_tateTwistFrob, Matrix.smul_mul, Matrix.mul_smul, hW.2, smul_comm]
/-- Determinant shift `det (q⁻¹ Φ) = (q⁻¹)³ * det Φ` under the `|det|⁻¹` twist in dimension `3`. -/
theorem det_tateTwistFrob {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q)
    (Φ : GL (Fin 3) K) : (tateTwistFrob q hq Φ).val.det = ((q : K)⁻¹) ^ 3 * Φ.val.det := by
  have hunit : Matrix.GeneralLinearGroup.det (tateTwistFrob q hq Φ) =
      (qUnit K q hq)⁻¹ ^ 3 * Matrix.GeneralLinearGroup.det Φ := by simp [tateTwistFrob]
  have hval := congrArg Units.val hunit
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, Units.val_pow_eq_pow_val,
    coe_qUnit_inv] at hval
  exact hval
/-- Eigenvalue shift `lam ↦ q⁻¹ * lam` under `tateTwistFrob q hq`. -/
theorem eigenvector_tateTwistFrob {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q)
    (Φ : GL (Fin 3) K) {v : Fin 3 → K} {lam : K} (hv : Φ.val *ᵥ v = lam • v) :
    (tateTwistFrob q hq Φ).val *ᵥ v = ((q : K)⁻¹ * lam) • v := by
  rw [coe_tateTwistFrob, Matrix.smul_mulVec, hv, smul_smul]
/-- Action of `tateTwistFrob q hq` on `TauCeti.diagGL eig`. -/
theorem tateTwistFrob_diagGL {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q)
    (eig : Fin 3 → Kˣ) : tateTwistFrob q hq (TauCeti.diagGL eig) =
      TauCeti.diagGL (fun i => (qUnit K q hq)⁻¹ * eig i) := by
  rw [tateTwistFrob, ← TauCeti.diagGL_const, ← map_mul]
  rfl

/-! ### 4. Polarized conjugate-self-dual symmetry -/

/-- Involutive ring endomorphism predicate `∀ x, τ (τ x) = x` for `τ : K →+* K`. -/
def IsRingInvolution {K : Type*} [CommRing K] (τ : K →+* K) : Prop := ∀ x : K, τ (τ x) = x
/-- The identity ring homomorphism `RingHom.id K` is a ring involution. -/
theorem isRingInvolution_id (K : Type*) [CommRing K] : IsRingInvolution (RingHom.id K) :=
  fun _ => rfl
/-- Polarized `GL_3` conjugate-contragredient Frobenius `Φ^{∨,τ} = q² • τ((Φ⁻¹)ᵀ)`. -/
def conjDualFrob {K : Type*} [Field K] [CharZero K] (τ : K →+* K) (q : ℕ) (hq : 2 ≤ q)
    (Φ : GL (Fin 3) K) : GL (Fin 3) K :=
  Matrix.GeneralLinearGroup.scalar (Fin 3) ((qUnit K q hq) ^ 2) *
    Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.inverseTranspose Φ)
/-- Conjugate-contragredient monodromy operator `N^{∨,τ} = -τ.mapMatrix(Nᵀ)`. -/
def dualMonodromy {K : Type*} [CommRing K] (τ : K →+* K) (N : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K := -τ.mapMatrix (Nᵀ)
/-- Polarized conjugate-contragredient operation `(Φ, N) ↦ (conjDualFrob τ q hq Φ, -τ(Nᵀ))`. -/
def conjDualPair {K : Type*} [Field K] [CharZero K] (τ : K →+* K) (q : ℕ) (hq : 2 ≤ q)
    (W : WeilDelignePair K) : WeilDelignePair K :=
  ⟨conjDualFrob τ q hq W.frob, dualMonodromy τ W.monodromy⟩
/-- Polarized conjugate-self-duality predicate `W^{∨,τ} ≅ W` in `GL (Fin 3) K`. -/
def IsPolarizedSelfDual {K : Type*} [Field K] [CharZero K] (τ : K →+* K) (q : ℕ) (hq : 2 ≤ q)
    (W : WeilDelignePair K) : Prop := AreWDIso (conjDualPair τ q hq W) W
/-- Explicit `τ`-sesquilinear coordinate pairing `⟨v, w⟩_τ = ∑ᵢ vᵢ * τ(wᵢ)` on `K³`. -/
def sesqPairing {K : Type*} [CommRing K] (τ : K →+* K) (v w : Fin 3 → K) : K :=
  v ⬝ᵥ (fun i => τ (w i))

private theorem coe_conjDualFrob {K : Type*} [Field K] [CharZero K] (τ : K →+* K) (q : ℕ)
    (hq : 2 ≤ q) (Φ : GL (Fin 3) K) :
    (conjDualFrob τ q hq Φ).val = ((q : K) ^ 2) • τ.mapMatrix ((Φ⁻¹ : GL (Fin 3) K).valᵀ) := by
  ext i j
  rw [conjDualFrob, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_mul]
  simp [Matrix.GeneralLinearGroup.coe_inverseTranspose]

/-- **Why `-Nᵀ` is algebraically forced**: Lie-derivation skew-symmetry under `sesqPairing τ`. -/
theorem sesqPairing_dualMonodromy_skew {K : Type*} [CommRing K] {τ : K →+* K}
    (hτ : IsRingInvolution τ) (N : Matrix (Fin 3) (Fin 3) K) (v w : Fin 3 → K) :
    sesqPairing τ (N *ᵥ v) w + sesqPairing τ v (dualMonodromy τ N *ᵥ w) = 0 := by
  unfold sesqPairing dualMonodromy
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.neg_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply, map_add, map_mul, map_neg,
    hτ _]
  ring

/-- **Uniqueness of `-τ(Nᵀ)`**: skew-symmetry for `sesqPairing τ` uniquely forces `M = -τ(Nᵀ)`. -/
theorem dualMonodromy_unique_of_skew {K : Type*} [CommRing K] {τ : K →+* K}
    (hτ : IsRingInvolution τ) (N M : Matrix (Fin 3) (Fin 3) K)
    (hskew : ∀ v w : Fin 3 → K, sesqPairing τ (N *ᵥ v) w + sesqPairing τ v (M *ᵥ w) = 0) :
    M = dualMonodromy τ N := by
  ext i j
  have heq : sesqPairing τ (Pi.single i 1) (M *ᵥ Pi.single j 1) =
      sesqPairing τ (Pi.single i 1) (dualMonodromy τ N *ᵥ Pi.single j 1) :=
    add_left_cancel ((hskew (Pi.single i 1) (Pi.single j 1)).trans
      (sesqPairing_dualMonodromy_skew hτ N (Pi.single i 1) (Pi.single j 1)).symm)
  have hL : sesqPairing τ (Pi.single i 1) (M *ᵥ Pi.single j 1) = τ (M i j) := by simp [sesqPairing]
  have hR : sesqPairing τ (Pi.single i 1) (dualMonodromy τ N *ᵥ Pi.single j 1) =
      τ (dualMonodromy τ N i j) := by simp [sesqPairing]
  rw [hL, hR] at heq
  simpa [hτ _] using congrArg τ heq

/-- **Why `(Φ⁻¹)ᵀ` is algebraically forced**: similitude preservation of `sesqPairing τ`. -/
theorem sesqPairing_conjDualFrob_similitude {K : Type*} [Field K] [CharZero K] {τ : K →+* K}
    (hτ : IsRingInvolution τ) (q : ℕ) (hq : 2 ≤ q) (Φ : GL (Fin 3) K) (v w : Fin 3 → K) :
    sesqPairing τ (Φ.val *ᵥ v) ((conjDualFrob τ q hq Φ).val *ᵥ w) =
      (q : K) ^ 2 * sesqPairing τ v w := by
  have hinv : (Φ⁻¹ : GL (Fin 3) K).val * Φ.val = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (inv_mul_cancel Φ)
  unfold sesqPairing
  rw [coe_conjDualFrob]
  have hvec : (fun i => τ (((((q : K) ^ 2) • τ.mapMatrix ((Φ⁻¹ : GL (Fin 3) K).valᵀ)) *ᵥ w) i)) =
      (q : K) ^ 2 • ((Φ⁻¹ : GL (Fin 3) K).valᵀ *ᵥ (fun j => τ (w j))) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply, smul_eq_mul,
      Pi.smul_apply, map_add, map_mul, map_pow, map_natCast, hτ _]
    ring
  rw [hvec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hinv,
    Matrix.one_mulVec]

/-- Involutivity of `dualMonodromy τ` under `IsRingInvolution τ`. -/
@[scoped simp] theorem dualMonodromy_involutive {K : Type*} [CommRing K] {τ : K →+* K}
    (hτ : IsRingInvolution τ) (N : Matrix (Fin 3) (Fin 3) K) :
    dualMonodromy τ (dualMonodromy τ N) = N := by
  ext i j
  simp [dualMonodromy, hτ _]

/-- Involutivity of `conjDualFrob τ q hq` under `IsRingInvolution τ`. -/
@[scoped simp] theorem conjDualFrob_involutive {K : Type*} [Field K] [CharZero K] {τ : K →+* K}
    (hτ : IsRingInvolution τ) (q : ℕ) (hq : 2 ≤ q) (Φ : GL (Fin 3) K) :
    conjDualFrob τ q hq (conjDualFrob τ q hq Φ) = Φ := by
  have hτu : Units.map (τ : K →* K) (qUnit K q hq) = qUnit K q hq := Units.ext (map_natCast τ q)
  have hτu2 : (Units.map (τ : K →* K) ((qUnit K q hq) ^ 2))⁻¹ = ((qUnit K q hq) ^ 2)⁻¹ := by
    rw [map_pow, hτu]
  have hinvT_sc : Matrix.GeneralLinearGroup.inverseTranspose
      (Matrix.GeneralLinearGroup.scalar (Fin 3) ((qUnit K q hq) ^ 2)) =
      Matrix.GeneralLinearGroup.scalar (Fin 3) (((qUnit K q hq) ^ 2)⁻¹) := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_transpose]
  have hmap_invT : ∀ g : GL (Fin 3) K,
      Matrix.GeneralLinearGroup.inverseTranspose (Matrix.GeneralLinearGroup.map τ g) =
        Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.inverseTranspose g) := by
    intro g
    ext i j
    simp [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv]
  have hmap_idem : Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.map τ Φ) = Φ := by
    ext i j
    exact hτ (Φ i j)
  unfold conjDualFrob
  rw [map_mul, hinvT_sc, hmap_invT, Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose,
    map_mul, Matrix.GeneralLinearGroup.map_scalar, hmap_idem, map_inv, hτu2, ← mul_assoc,
    ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- Exact involutivity `(W^{∨,τ})^{∨,τ} = W` on `WeilDelignePair K` under `IsRingInvolution τ`. -/
@[scoped simp] theorem conjDualPair_involutive {K : Type*} [Field K] [CharZero K] {τ : K →+* K}
    (hτ : IsRingInvolution τ) (q : ℕ) (hq : 2 ≤ q) (W : WeilDelignePair K) :
    conjDualPair τ q hq (conjDualPair τ q hq W) = W :=
  weilDelignePair_ext (conjDualFrob_involutive hτ q hq W.frob)
    (dualMonodromy_involutive hτ W.monodromy)
/-- Power formula `(dualMonodromy τ N) ^ r = (-1) ^ r • τ.mapMatrix ((N ^ r)ᵀ)`. -/
theorem dualMonodromy_pow {K : Type*} [CommRing K] (τ : K →+* K)
    (N : Matrix (Fin 3) (Fin 3) K) (r : ℕ) :
    (dualMonodromy τ N) ^ r = (-1 : K) ^ r • τ.mapMatrix ((N ^ r)ᵀ) := by
  induction r with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ r ih =>
    rw [pow_succ, ih, dualMonodromy, Matrix.smul_mul, Matrix.mul_neg, smul_neg, ← neg_smul,
      ← map_mul, ← Matrix.transpose_mul, ← pow_succ', pow_succ (-1 : K), mul_neg_one]

/-- Preservation of `IsWDComm q` under `conjDualPair τ q hq`. -/
theorem isWDComm_conjDualPair {K : Type*} [Field K] [CharZero K] (τ : K →+* K) {q : ℕ}
    (hq : 2 ≤ q) {W : WeilDelignePair K} (hW : IsWDComm q W) :
    IsWDComm q (conjDualPair τ q hq W) := by
  have hinvL : (W.frob⁻¹ : GL (Fin 3) K).val * W.frob.val = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (inv_mul_cancel W.frob)
  have hinvR : W.frob.val * (W.frob⁻¹ : GL (Fin 3) K).val = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (mul_inv_cancel W.frob)
  have hNinv : W.monodromy * (W.frob⁻¹ : GL (Fin 3) K).val =
      (q : K) • ((W.frob⁻¹ : GL (Fin 3) K).val * W.monodromy) :=
    calc
      W.monodromy * (W.frob⁻¹ : GL (Fin 3) K).val
          = (W.frob⁻¹ : GL (Fin 3) K).val * (W.frob.val * W.monodromy) *
              (W.frob⁻¹ : GL (Fin 3) K).val := by
            rw [← Matrix.mul_assoc, hinvL, Matrix.one_mul]
      _ = (q : K) • ((W.frob⁻¹ : GL (Fin 3) K).val * W.monodromy) := by
            rw [hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
              Matrix.mul_assoc W.monodromy, hinvR, Matrix.mul_one]
  have htrans : ((W.frob⁻¹ : GL (Fin 3) K).val)ᵀ * W.monodromyᵀ =
      (q : K) • (W.monodromyᵀ * ((W.frob⁻¹ : GL (Fin 3) K).val)ᵀ) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul] using congrArg Matrix.transpose hNinv
  have hmap : τ.mapMatrix (((W.frob⁻¹ : GL (Fin 3) K).val)ᵀ) * τ.mapMatrix (W.monodromyᵀ) =
      (q : K) • (τ.mapMatrix (W.monodromyᵀ) * τ.mapMatrix (((W.frob⁻¹ : GL (Fin 3) K).val)ᵀ)) := by
    have hm := congrArg (τ.mapMatrix) htrans
    rw [map_mul] at hm
    have hsm : τ.mapMatrix ((q : K) • (W.monodromyᵀ * ((W.frob⁻¹ : GL (Fin 3) K).val)ᵀ)) =
        (q : K) • (τ.mapMatrix (W.monodromyᵀ) *
          τ.mapMatrix (((W.frob⁻¹ : GL (Fin 3) K).val)ᵀ)) := by
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.mul_apply, map_natCast]
    rwa [hsm] at hm
  unfold IsWDComm conjDualPair
  dsimp only
  rw [coe_conjDualFrob, dualMonodromy, Matrix.smul_mul, Matrix.mul_neg, hmap, Matrix.neg_mul,
    Matrix.mul_smul, smul_neg, smul_neg, smul_comm ((q : K) ^ 2) (q : K)]

/-- Preservation of `IsWeilDelignePair q` under `conjDualPair τ q hq`. -/
theorem isWeilDelignePair_conjDualPair {K : Type*} [Field K] [CharZero K] (τ : K →+* K) {q : ℕ}
    (hq : 2 ≤ q) {W : WeilDelignePair K} (hW : IsWeilDelignePair q W) :
    IsWeilDelignePair q (conjDualPair τ q hq W) := by
  refine ⟨?_, isWDComm_conjDualPair τ hq hW.2⟩
  dsimp only [conjDualPair]
  rw [dualMonodromy_pow, hW.1, Matrix.transpose_zero, map_zero, smul_zero]
/-- Vanishing invariance `dualMonodromy τ N = 0 ↔ N = 0` under `IsRingInvolution τ`. -/
@[scoped simp] theorem dualMonodromy_eq_zero_iff {K : Type*} [CommRing K] {τ : K →+* K}
    (hτ : IsRingInvolution τ) (N : Matrix (Fin 3) (Fin 3) K) : dualMonodromy τ N = 0 ↔ N = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h2 : dualMonodromy τ (dualMonodromy τ N) = 0 := by
      rw [h]
      simp [dualMonodromy]
    rwa [dualMonodromy_involutive hτ] at h2
  · rintro rfl
    simp [dualMonodromy]
/-- Square-vanishing invariance `(dualMonodromy τ N) ^ 2 = 0 ↔ N ^ 2 = 0`. -/
@[scoped simp] theorem dualMonodromy_sq_eq_zero_iff {K : Type*} [CommRing K] {τ : K →+* K}
    (hτ : IsRingInvolution τ) (N : Matrix (Fin 3) (Fin 3) K) :
    (dualMonodromy τ N) ^ 2 = 0 ↔ N ^ 2 = 0 := by
  refine ⟨fun h => ?_, fun h => by
    rw [dualMonodromy_pow, h, Matrix.transpose_zero, map_zero, smul_zero]⟩
  rw [dualMonodromy_pow, sq (-1 : K), neg_one_mul, neg_neg, one_smul] at h
  ext i j
  have hij := congrFun (congrFun h j) i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.zero_apply] at hij
  simpa [hτ _] using congrArg τ hij
/-- Action of `conjDualFrob τ q hq` on a diagonal torus element `TauCeti.diagGL d`. -/
theorem conjDualFrob_diagGL {K : Type*} [Field K] [CharZero K] (τ : K →+* K) (q : ℕ)
    (hq : 2 ≤ q) (d : Fin 3 → Kˣ) : conjDualFrob τ q hq (TauCeti.diagGL d) =
      TauCeti.diagGL (fun i => (qUnit K q hq) ^ 2 * (Units.map τ (d i))⁻¹) := by
  unfold conjDualFrob
  rw [TauCeti.inverseTranspose_diagGL, TauCeti.map_diagGL, ← TauCeti.diagGL_const, ← map_mul]
  rfl

/-- Signed anti-diagonal Weyl involution `diagGL ![1, -1, 1] * permutationGL (swap 0 2)`. -/
def antiDiagInvolutionGL (K : Type*) [CommRing K] : GL (Fin 3) K :=
  TauCeti.diagGL ![1, -1, 1] * TauCeti.permutationGL (Equiv.swap (0 : Fin 3) 2)
/-- `antiDiagInvolutionGL K` satisfies `P * P = 1` and reverses `TauCeti.diagGL d`. -/
theorem antiDiagInvolutionGL_conj_diagGL {K : Type*} [CommRing K] (d : Fin 3 → Kˣ) :
    antiDiagInvolutionGL K * antiDiagInvolutionGL K = 1 ∧
      conjFrob (antiDiagInvolutionGL K) (TauCeti.diagGL d) = TauCeti.diagGL ![d 2, d 1, d 0] := by
  have hsq : antiDiagInvolutionGL K * antiDiagInvolutionGL K = 1 := by
    apply Units.ext
    apply Matrix.ext
    simp_rw [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      antiDiagInvolutionGL, TauCeti.coe_mul_permutationGL_apply, TauCeti.diagGL_apply]
    exact fin3_forall2 (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
      (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
      (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
      (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
      (by simp [Equiv.swap_apply_def])
  refine ⟨hsq, ?_⟩
  apply Units.ext
  apply Matrix.ext
  rw [conjFrob, inv_eq_of_mul_eq_one_right hsq]
  simp_rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, antiDiagInvolutionGL,
    TauCeti.coe_mul_permutationGL_apply, TauCeti.diagGL_apply]
  exact fin3_forall2 (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
    (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
    (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
    (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
    (by simp [Equiv.swap_apply_def])

/-- Every norm-`1` regular Steinberg pair `steinbergPair q hq α` (`τ(α) * α = 1`) is polarized
conjugate-self-dual via `antiDiagInvolutionGL K`. -/
theorem isPolarizedSelfDual_steinbergPair {K : Type*} [Field K] [CharZero K]
    (τ : K →+* K) (q : ℕ) (hq : 2 ≤ q) {α : Kˣ} (hnorm : τ (α : K) * (α : K) = 1) :
    IsPolarizedSelfDual τ q hq (steinbergPair q hq α) := by
  have hτu : Units.map τ (qUnit K q hq) = qUnit K q hq := Units.ext (map_natCast τ q)
  have hαinv : (Units.map τ α)⁻¹ = α := inv_eq_of_mul_eq_one_right (Units.ext hnorm)
  have hinv : (antiDiagInvolutionGL K)⁻¹ = antiDiagInvolutionGL K :=
    inv_eq_of_mul_eq_one_right (antiDiagInvolutionGL_conj_diagGL (fun _ => (1 : Kˣ))).1
  refine ⟨antiDiagInvolutionGL K, weilDelignePair_ext ?_ ?_⟩
  · simp only [conjWD, conjDualPair, steinbergPair]
    rw [conjDualFrob_diagGL, (antiDiagInvolutionGL_conj_diagGL _).2]
    congr 1
    apply _root_.funext
    refine fin3_forall (by simp [steinbergEig, hαinv]) ?_
      (by simp [steinbergEig, map_mul, map_pow, _root_.mul_inv_rev, hτu, hαinv])
    simp only [steinbergEig, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
      _root_.mul_inv_rev, hτu, hαinv, sq]
    rw [mul_comm α, ← mul_assoc, mul_assoc (qUnit K q hq), mul_inv_cancel, mul_one]
  · apply Matrix.ext
    dsimp only [conjWD, conjMonodromy, conjDualPair, dualMonodromy, steinbergPair]
    rw [hinv]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three, antiDiagInvolutionGL,
      TauCeti.coe_mul_permutationGL_apply, TauCeti.diagGL_apply, steinbergMonodromy]
    exact fin3_forall2 (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
      (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
      (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
      (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def])
      (by simp [Equiv.swap_apply_def])

/-! ### 5. Caraiani monodromy filtration purity and `(Φ, N)` intertwining upgrade -/

/-- Graded monodromy filtration weight vector centered at `w₀ : ℤ` for index `idx : Fin 3`. -/
def monodromyWeightVec (w₀ : ℤ) (idx : Fin 3) : Fin 3 → ℤ :=
  match idx with
  | 0 => ![w₀, w₀, w₀]
  | 1 => ![w₀ + 1, w₀ - 1, w₀]
  | 2 => ![w₀ + 2, w₀, w₀ - 2]
/-- Sum of the three graded monodromy weights equals `3 * w₀` for every Jordan class. -/
theorem monodromyWeightVec_sum (w₀ : ℤ) (idx : Fin 3) :
    monodromyWeightVec w₀ idx 0 + monodromyWeightVec w₀ idx 1 +
      monodromyWeightVec w₀ idx 2 = 3 * w₀ := by
  fin_cases idx
  · simp only [monodromyWeightVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · simp only [monodromyWeightVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · simp only [monodromyWeightVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Permutation-symmetric quadratic weight-spread invariant on `Fin 3 → ℤ`. -/
def weightSpreadSq (wt : Fin 3 → ℤ) : ℤ :=
  (wt 0 - wt 1) ^ 2 + (wt 1 - wt 2) ^ 2 + (wt 0 - wt 2) ^ 2
/-- `weightSpreadSq` is strictly invariant under all `6` coordinate permutations `σ ∈ S₃`. -/
theorem weightSpreadSq_comp_perm (wt : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    weightSpreadSq (fun i => wt (σ i)) = weightSpreadSq wt := by
  have hsum : ∀ f : Fin 3 → ℤ,
      ∑ i : Fin 3, ∑ j : Fin 3, (f i - f j) ^ 2 = 2 * weightSpreadSq f := fun f => by
    simp only [Fin.sum_univ_three, weightSpreadSq]
    ring
  have hperm : ∑ i : Fin 3, ∑ j : Fin 3, (wt (σ i) - wt (σ j)) ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, (wt i - wt j) ^ 2 :=
    (Equiv.sum_comp σ (fun i => ∑ j : Fin 3, (wt i - wt (σ j)) ^ 2)).trans
      (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => (wt i - wt j) ^ 2))
  have h1 := hsum (fun i => wt (σ i))
  have h2 := hsum wt
  linarith
/-- Exact values `{0, 6, 24}` of `weightSpreadSq (monodromyWeightVec w₀ idx)` on `idx = 0, 1, 2`. -/
theorem weightSpreadSq_monodromyWeightVec (w₀ : ℤ) :
    weightSpreadSq (monodromyWeightVec w₀ 0) = 0 ∧
      weightSpreadSq (monodromyWeightVec w₀ 1) = 6 ∧
      weightSpreadSq (monodromyWeightVec w₀ 2) = 24 := by
  refine ⟨by simp [weightSpreadSq, monodromyWeightVec], ?_, ?_⟩
  · simp only [weightSpreadSq, monodromyWeightVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · simp only [weightSpreadSq, monodromyWeightVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- **Multiset determination of central weight and Jordan index**: if `monodromyWeightVec w₁ idx₁`
is a permutation of `monodromyWeightVec w₂ idx₂`, then `w₁ = w₂` and `idx₁ = idx₂`. -/
theorem monodromyWeightVec_perm_inj {w₁ w₂ : ℤ} {idx₁ idx₂ : Fin 3} {σ : Equiv.Perm (Fin 3)}
    (hperm : ∀ i : Fin 3, monodromyWeightVec w₁ idx₁ (σ i) = monodromyWeightVec w₂ idx₂ i) :
    w₁ = w₂ ∧ idx₁ = idx₂ := by
  have hfun : (fun i => monodromyWeightVec w₁ idx₁ (σ i)) = monodromyWeightVec w₂ idx₂ :=
    _root_.funext hperm
  have hsum_eq : ∑ i : Fin 3, monodromyWeightVec w₁ idx₁ (σ i) =
      ∑ i : Fin 3, monodromyWeightVec w₂ idx₂ i := by rw [hfun]
  rw [Equiv.sum_comp σ (monodromyWeightVec w₁ idx₁)] at hsum_eq
  have hs1 := monodromyWeightVec_sum w₁ idx₁
  have hs2 := monodromyWeightVec_sum w₂ idx₂
  simp only [Fin.sum_univ_three] at hsum_eq
  have hw : w₁ = w₂ := by linarith
  have hsp : weightSpreadSq (monodromyWeightVec w₁ idx₁) =
      weightSpreadSq (monodromyWeightVec w₂ idx₂) := by
    rw [← weightSpreadSq_comp_perm (monodromyWeightVec w₁ idx₁) σ, hfun]
  obtain ⟨v10, v11, v12⟩ := weightSpreadSq_monodromyWeightVec w₁
  obtain ⟨v20, v21, v22⟩ := weightSpreadSq_monodromyWeightVec w₂
  exact ⟨hw, (fin3_forall2 (P := fun i j =>
      weightSpreadSq (monodromyWeightVec w₁ i) = weightSpreadSq (monodromyWeightVec w₂ j) → i = j)
    (fun _ => rfl) (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith)
    (fun _ => rfl) (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith)
    (fun _ => rfl)) idx₁ idx₂ hsp⟩

/-- Crucial `GL_3` rigidity: for `idx ≠ 0`, `monodromyWeightVec w₀ idx` is injective. -/
theorem monodromyWeightVec_ramified_injective (w₀ : ℤ) {idx : Fin 3} (hram : idx ≠ 0) :
    Function.Injective (monodromyWeightVec w₀ idx) := by
  fin_cases idx
  · exact False.elim (hram rfl)
  · change ∀ i j : Fin 3, monodromyWeightVec w₀ 1 i = monodromyWeightVec w₀ 1 j → i = j
    exact fin3_forall2 (fun _ => rfl) (by simp [monodromyWeightVec, sub_eq_add_neg])
      (by simp [monodromyWeightVec, sub_eq_add_neg]) (by simp [monodromyWeightVec, sub_eq_add_neg])
      (fun _ => rfl) (by simp [monodromyWeightVec, sub_eq_add_neg])
      (by simp [monodromyWeightVec, sub_eq_add_neg]) (by simp [monodromyWeightVec, sub_eq_add_neg])
      (fun _ => rfl)
  · change ∀ i j : Fin 3, monodromyWeightVec w₀ 2 i = monodromyWeightVec w₀ 2 j → i = j
    exact fin3_forall2 (fun _ => rfl) (by simp [monodromyWeightVec, sub_eq_add_neg])
      (by simp [monodromyWeightVec, sub_eq_add_neg]) (by simp [monodromyWeightVec, sub_eq_add_neg])
      (fun _ => rfl) (by simp [monodromyWeightVec, sub_eq_add_neg])
      (by simp [monodromyWeightVec, sub_eq_add_neg]) (by simp [monodromyWeightVec, sub_eq_add_neg])
      (fun _ => rfl)

/-- Weight-decorated `3 × 3` Weil-Deligne triple `(pair, eig, weights, nilpIdx)` over `K`. -/
structure WeightedWD3Triple (K : Type*) [CommRing K] where
  /-- Underlying `3 × 3` Weil-Deligne operator pair `(Φ, N)`. -/
  pair : WeilDelignePair K
  /-- Ordered basis eigenvalue triple in `(Kˣ)³`. -/
  eig : Fin 3 → Kˣ
  /-- Ordered integer monodromy-filtration weight triple in `ℤ³`. -/
  weights : Fin 3 → ℤ
  /-- Nilpotency index tag in `Fin 3` (`0` unramified, `1` subregular, `2` Steinberg). -/
  nilpIdx : Fin 3

/-- Multiplicative-to-additive purity weight homomorphism predicate calibrated by `wt(q) = 2`. -/
def IsQWeightMap {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (wt : Kˣ → ℤ) : Prop :=
  (∀ u₁ u₂ : Kˣ, wt (u₁ * u₂) = wt u₁ + wt u₂) ∧ wt (qUnit K q hq) = 2
/-- Monodromy-weight purity predicate at residue cardinality `q` and central weight `w₀ : ℤ`. -/
def IsPureWDTriple {K : Type*} [CommRing K] (q : ℕ) (w₀ : ℤ)
    (wt : Kˣ → ℤ) (T : WeightedWD3Triple K) : Prop :=
  IsWeilDelignePair q T.pair ∧ T.weights = monodromyWeightVec w₀ T.nilpIdx ∧
    (∀ i : Fin 3, wt (T.eig i) = T.weights i) ∧ AreWDIso (canonicalPair K T.nilpIdx T.eig) T.pair
/-- Canonical pure unramified `WeightedWD3Triple` constructor at central weight `w₀`. -/
def pureUnramifiedTriple {K : Type*} [CommRing K] (w₀ : ℤ) (eig : Fin 3 → Kˣ) :
    WeightedWD3Triple K := ⟨unramifiedPair eig, eig, monodromyWeightVec w₀ 0, 0⟩
/-- Canonical pure subregular `WeightedWD3Triple` constructor at central weight `w₀`. -/
def pureSubregularTriple {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q)
    (w₀ : ℤ) (α β : Kˣ) : WeightedWD3Triple K :=
  ⟨subregularPair q hq α β, subregularEig q hq α β, monodromyWeightVec w₀ 1, 1⟩
/-- Canonical pure Steinberg `WeightedWD3Triple` constructor at central weight `w₀`. -/
def pureSteinbergTriple {K : Type*} [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q)
    (w₀ : ℤ) (α : Kˣ) : WeightedWD3Triple K :=
  ⟨steinbergPair q hq α, steinbergEig q hq α, monodromyWeightVec w₀ 2, 2⟩

/-- Criterion for `pureUnramifiedTriple w₀ eig` to satisfy `IsPureWDTriple q w₀ wt`. -/
theorem isPureWDTriple_pureUnramifiedTriple {K : Type*} [CommRing K]
    (q : ℕ) (w₀ : ℤ) (wt : Kˣ → ℤ) (eig : Fin 3 → Kˣ) (hwt : ∀ i : Fin 3, wt (eig i) = w₀) :
    IsPureWDTriple q w₀ wt (pureUnramifiedTriple w₀ eig) :=
  ⟨(isWeilDelignePair_unramifiedPair q eig).2, rfl,
    fin3_forall (by simpa [pureUnramifiedTriple, monodromyWeightVec] using hwt 0)
      (by simpa [pureUnramifiedTriple, monodromyWeightVec] using hwt 1)
      (by simpa [pureUnramifiedTriple, monodromyWeightVec] using hwt 2), areWDIso_refl _⟩
/-- Criterion for `pureSubregularTriple q hq w₀ α β` to satisfy `IsPureWDTriple q w₀ wt`. -/
theorem isPureWDTriple_pureSubregularTriple {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 2 ≤ q) (w₀ : ℤ) {wt : Kˣ → ℤ} (hmap : IsQWeightMap q hq wt)
    {α β : Kˣ} (hα : wt α = w₀ - 1) (hβ : wt β = w₀) :
    IsPureWDTriple q w₀ wt (pureSubregularTriple q hq w₀ α β) := by
  refine ⟨(isWeilDelignePair_subregularPair q hq α β).1, rfl, ?_, areWDIso_refl _⟩
  refine fin3_forall ?_ (by simp [pureSubregularTriple, subregularEig, monodromyWeightVec, hα])
    (by simp [pureSubregularTriple, subregularEig, monodromyWeightVec, hβ])
  simp only [pureSubregularTriple, subregularEig, monodromyWeightVec, Matrix.cons_val_zero,
    hmap.1, hmap.2, hα]
  ring
/-- Criterion for `pureSteinbergTriple q hq w₀ α` to satisfy `IsPureWDTriple q w₀ wt`. -/
theorem isPureWDTriple_pureSteinbergTriple {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 2 ≤ q) (w₀ : ℤ) {wt : Kˣ → ℤ} (hmap : IsQWeightMap q hq wt)
    {α : Kˣ} (hα : wt α = w₀ - 2) : IsPureWDTriple q w₀ wt (pureSteinbergTriple q hq w₀ α) := by
  refine ⟨(isWeilDelignePair_steinbergPair q hq α).1, rfl, ?_, areWDIso_refl _⟩
  refine fin3_forall ?_ ?_ (by simp [pureSteinbergTriple, steinbergEig, monodromyWeightVec, hα])
  · simp only [pureSteinbergTriple, steinbergEig, monodromyWeightVec, Matrix.cons_val_zero, sq,
      hmap.1, hmap.2, hα]
    ring
  · simp only [pureSteinbergTriple, steinbergEig, monodromyWeightVec, Matrix.cons_val_one,
      Matrix.cons_val_zero, hmap.1, hmap.2, hα]
    ring

private theorem linear_pair_eq_or_swap {K : Type*} [Field K] {a₁ a₂ b₁ b₂ : K}
    (h : (X - C a₁) * (X - C a₂) = (X - C b₁) * (X - C b₂)) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  have heval : ((X - C a₁) * (X - C a₂)).eval b₁ = 0 := by
    rw [h]
    simp
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at heval
  have hne : (X - C b₁ : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero b₁
  rcases heval with hb1 | hb2
  · obtain rfl : b₁ = a₁ := sub_eq_zero.mp hb1
    have hc : (X - C a₂).eval b₂ = 0 := by
      rw [mul_left_cancel₀ hne h]
      simp
    simp only [eval_sub, eval_X, eval_C] at hc
    exact Or.inl ⟨rfl, (sub_eq_zero.mp hc).symm⟩
  · obtain rfl : b₁ = a₂ := sub_eq_zero.mp hb2
    have hcomm : (X - C b₁) * (X - C a₁) = (X - C b₁) * (X - C b₂) := by
      simpa only [mul_comm (X - C a₁) (X - C b₁)] using h
    have hc : (X - C a₁).eval b₂ = 0 := by
      rw [mul_left_cancel₀ hne hcomm]
      simp
    simp only [eval_sub, eval_X, eval_C] at hc
    exact Or.inr ⟨(sub_eq_zero.mp hc).symm, rfl⟩

private theorem perm_of_pivoted_cubic {K : Type*} [Field K] {d₁ d₂ : Fin 3 → Kˣ}
    (τ : Equiv.Perm (Fin 3)) (h0 : d₁ (τ 0) = d₂ 0)
    (hfac : (X - C (d₂ 0 : K)) * ((X - C (d₁ (τ 1) : K)) * (X - C (d₁ (τ 2) : K))) =
      (X - C (d₂ 0 : K)) * ((X - C (d₂ 1 : K)) * (X - C (d₂ 2 : K)))) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, d₁ (σ i) = d₂ i := by
  rcases linear_pair_eq_or_swap (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (d₂ 0 : K)) hfac) with
      ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨τ, fin3_forall h0 (Units.ext e1) (Units.ext e2)⟩
  · exact ⟨(Equiv.swap 1 2).trans τ, fin3_forall (by simpa [Equiv.swap_apply_def] using h0)
      (by simpa [Equiv.swap_apply_def] using Units.ext e2)
      (by simpa [Equiv.swap_apply_def] using Units.ext e1)⟩

/-- **Cubic characteristic-polynomial root matching**: equal characteristic polynomials of
`TauCeti.diagGL d₁` and `TauCeti.diagGL d₂` yield `σ ∈ S₃` with `d₁ ∘ σ = d₂`. -/
theorem perm_of_cubic_charpoly_eq {K : Type*} [Field K] {d₁ d₂ : Fin 3 → Kˣ}
    (hchar : (TauCeti.diagGL d₁).val.charpoly = (TauCeti.diagGL d₂).val.charpoly) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, d₁ (σ i) = d₂ i := by
  rw [charpoly_diagGL_three, charpoly_diagGL_three] at hchar
  have heval0 : (((X - C (d₁ 0 : K)) * (X - C (d₁ 1 : K)) * (X - C (d₁ 2 : K)))).eval
      (d₂ 0 : K) = 0 := by
    rw [hchar]
    simp
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at heval0
  rcases heval0 with (h0 | h1) | h2
  · have eq0 : d₁ 0 = d₂ 0 := Units.ext (sub_eq_zero.mp h0).symm
    exact perm_of_pivoted_cubic 1 eq0 (by simpa only [Equiv.Perm.one_apply, eq0, mul_assoc]
      using hchar)
  · have eq1 : d₁ 1 = d₂ 0 := Units.ext (sub_eq_zero.mp h1).symm
    refine perm_of_pivoted_cubic (Equiv.swap 0 1) (by simpa [Equiv.swap_apply_def] using eq1) ?_
    simp only [Equiv.swap_apply_def]
    calc
      (X - C (d₂ 0 : K)) * ((X - C (d₁ 0 : K)) * (X - C (d₁ 2 : K)))
          = (X - C (d₁ 0 : K)) * (X - C (d₁ 1 : K)) * (X - C (d₁ 2 : K)) := by
            rw [← eq1]
            ring
      _ = (X - C (d₂ 0 : K)) * ((X - C (d₂ 1 : K)) * (X - C (d₂ 2 : K))) := by
            rw [hchar, mul_assoc]
  · have eq2 : d₁ 2 = d₂ 0 := Units.ext (sub_eq_zero.mp h2).symm
    refine perm_of_pivoted_cubic (Equiv.swap 0 2) (by simpa [Equiv.swap_apply_def] using eq2) ?_
    simp only [Equiv.swap_apply_def]
    calc
      (X - C (d₂ 0 : K)) * ((X - C (d₁ 1 : K)) * (X - C (d₁ 0 : K)))
          = (X - C (d₁ 0 : K)) * (X - C (d₁ 1 : K)) * (X - C (d₁ 2 : K)) := by
            rw [← eq2]
            ring
      _ = (X - C (d₂ 0 : K)) * ((X - C (d₂ 1 : K)) * (X - C (d₂ 2 : K))) := by
            rw [hchar, mul_assoc]

private theorem pure_perm_and_idx {K : Type*} [Field K] {q : ℕ} {w₁ w₂ : ℤ}
    {wt : Kˣ → ℤ} {T₁ T₂ : WeightedWD3Triple K} (hp₁ : IsPureWDTriple q w₁ wt T₁)
    (hp₂ : IsPureWDTriple q w₂ wt T₂)
    (hchar : T₁.pair.frob.val.charpoly = T₂.pair.frob.val.charpoly) :
    ∃ σ : Equiv.Perm (Fin 3), (w₁ = w₂ ∧ T₁.nilpIdx = T₂.nilpIdx) ∧
      (∀ i : Fin 3, T₁.eig (σ i) = T₂.eig i) ∧
      (∀ i : Fin 3, monodromyWeightVec w₁ T₁.nilpIdx (σ i) = monodromyWeightVec w₂ T₂.nilpIdx i) :=
  by
  have hdiag : (TauCeti.diagGL T₁.eig).val.charpoly = (TauCeti.diagGL T₂.eig).val.charpoly := by
    simpa [canonicalPair] using (invariants_of_areWDIso hp₁.2.2.2).1.trans
      (hchar.trans (invariants_of_areWDIso hp₂.2.2.2).1.symm)
  obtain ⟨σ, hσ⟩ := perm_of_cubic_charpoly_eq hdiag
  have hwt : ∀ i : Fin 3,
      monodromyWeightVec w₁ T₁.nilpIdx (σ i) = monodromyWeightVec w₂ T₂.nilpIdx i := fun i => by
    have hw1 := hp₁.2.2.1 (σ i)
    have hw2 := hp₂.2.2.1 i
    rw [hp₁.2.1] at hw1
    rw [hp₂.2.1] at hw2
    rw [← hw1, ← hw2, hσ i]
  exact ⟨σ, monodromyWeightVec_perm_inj hwt, hσ, hwt⟩

/-- **Caraiani bad-prime monodromy determination (Part a)**: matching Frobenius `charpoly` under
monodromy-weight purity uniquely determines `w₁ = w₂` and `T₁.nilpIdx = T₂.nilpIdx`. -/
theorem caraiani_monodromy_index_determined {K : Type*} [Field K] {q : ℕ}
    {w₁ w₂ : ℤ} {wt : Kˣ → ℤ} {T₁ T₂ : WeightedWD3Triple K}
    (hp₁ : IsPureWDTriple q w₁ wt T₁) (hp₂ : IsPureWDTriple q w₂ wt T₂)
    (hchar : T₁.pair.frob.val.charpoly = T₂.pair.frob.val.charpoly) :
    w₁ = w₂ ∧ T₁.nilpIdx = T₂.nilpIdx := by
  obtain ⟨_, h, _, _⟩ := pure_perm_and_idx hp₁ hp₂ hchar
  exact h

/-- **Caraiani monodromy-rank upgrade**: purity + matching `charpoly` match `N = 0` and `N² = 0`. -/
theorem caraiani_monodromy_rank_match {K : Type*} [Field K] {q : ℕ} {w₁ w₂ : ℤ}
    {wt : Kˣ → ℤ} {T₁ T₂ : WeightedWD3Triple K} (hp₁ : IsPureWDTriple q w₁ wt T₁)
    (hp₂ : IsPureWDTriple q w₂ wt T₂)
    (hchar : T₁.pair.frob.val.charpoly = T₂.pair.frob.val.charpoly) :
    (T₁.pair.monodromy = 0 ↔ T₂.pair.monodromy = 0) ∧
      (T₁.pair.monodromy ^ 2 = 0 ↔ T₂.pair.monodromy ^ 2 = 0) := by
  obtain ⟨_, hidx⟩ := caraiani_monodromy_index_determined hp₁ hp₂ hchar
  rcases hp₁.2.2.2 with ⟨P₁, hP₁⟩
  rcases hp₂.2.2.2 with ⟨P₂, hP₂⟩
  have hm1 : conjMonodromy P₁ (canonicalMonodromy K T₁.nilpIdx) = T₁.pair.monodromy := by
    simpa [conjWD, canonicalPair] using congrArg WeilDelignePair.monodromy hP₁
  have hm2 : conjMonodromy P₂ (canonicalMonodromy K T₂.nilpIdx) = T₂.pair.monodromy := by
    simpa [conjWD, canonicalPair] using congrArg WeilDelignePair.monodromy hP₂
  rw [← hm1, ← hm2, hidx]
  exact ⟨(conjMonodromy_eq_zero_iff P₁ _).trans (conjMonodromy_eq_zero_iff P₂ _).symm,
    (conjMonodromy_pow_eq_zero_iff P₁ _ 2).trans (conjMonodromy_pow_eq_zero_iff P₂ _ 2).symm⟩

/-- **Caraiani full `(Φ, N)` isomorphism theorem (Part b)**: monodromy-pure `3 × 3` Weil-Deligne
triples with equal Frobenius characteristic polynomials satisfy `AreWDIso T₁.pair T₂.pair`. -/
theorem caraiani_pure_wd_areWDIso {K : Type*} [Field K] {q : ℕ} {w₁ w₂ : ℤ}
    {wt : Kˣ → ℤ} {T₁ T₂ : WeightedWD3Triple K} (hp₁ : IsPureWDTriple q w₁ wt T₁)
    (hp₂ : IsPureWDTriple q w₂ wt T₂)
    (hchar : T₁.pair.frob.val.charpoly = T₂.pair.frob.val.charpoly) : AreWDIso T₁.pair T₂.pair := by
  obtain ⟨σ, ⟨rfl, hidx⟩, hσ, hwt_perm⟩ := pure_perm_and_idx hp₁ hp₂ hchar
  have hcanon_iso : AreWDIso (canonicalPair K T₁.nilpIdx T₁.eig)
      (canonicalPair K T₂.nilpIdx T₂.eig) := by
    rw [← hidx]
    by_cases h0 : T₁.nilpIdx = 0
    · rw [h0]
      refine ⟨TauCeti.permutationGL (k := K) σ⁻¹,
        weilDelignePair_ext ?_ (by simp [conjWD, canonicalPair, canonicalMonodromy])⟩
      simp only [conjWD, canonicalPair, conjFrob]
      rw [TauCeti.permutationGL_mul_diagGL_mul_inv, inv_inv]
      exact congrArg TauCeti.diagGL (_root_.funext hσ)
    · have hinj := monodromyWeightVec_ramified_injective w₁ h0
      have hσ_id : ∀ i : Fin 3, σ i = i := fun i => hinj (by simpa [hidx] using hwt_perm i)
      have heig : T₁.eig = T₂.eig := _root_.funext fun i => by rw [← hσ i, hσ_id i]
      rw [heig]
      exact areWDIso_refl _
  exact areWDIso_trans (areWDIso_symm hp₁.2.2.2) (areWDIso_trans hcanon_iso hp₂.2.2.2)

/-- Explicit intertwining-matrix form of Caraiani's upgrade (*Duke Math. J.* 161, Theorem 1.1). -/
theorem caraiani_pure_wd_intertwining {K : Type*} [Field K] {q : ℕ} {w₁ w₂ : ℤ}
    {wt : Kˣ → ℤ} {T₁ T₂ : WeightedWD3Triple K} (hp₁ : IsPureWDTriple q w₁ wt T₁)
    (hp₂ : IsPureWDTriple q w₂ wt T₂)
    (hchar : T₁.pair.frob.val.charpoly = T₂.pair.frob.val.charpoly) :
    ∃ P : GL (Fin 3) K, P * T₁.pair.frob * P⁻¹ = T₂.pair.frob ∧
      P.val * T₁.pair.monodromy * (P⁻¹ : GL (Fin 3) K).val = T₂.pair.monodromy := by
  obtain ⟨P, hP⟩ := caraiani_pure_wd_areWDIso hp₁ hp₂ hchar
  exact ⟨P, congrArg WeilDelignePair.frob hP, congrArg WeilDelignePair.monodromy hP⟩

/-! ### 6. Ground realizations (`q = 5, 7, 11` over `ℚ`) and `sharp_*` counterexamples -/

/-- Odd-prime purity weight map `ratWeightAt q u = 2 * padicValRat q u + padicValRat 2 u`. -/
noncomputable def ratWeightAt (q : ℕ) (u : ℚˣ) : ℤ :=
  2 * padicValRat q (u : ℚ) + padicValRat 2 (u : ℚ)
/-- For any odd prime `q`, `ratWeightAt q` satisfies `IsQWeightMap q hq (ratWeightAt q)`. -/
theorem isQWeightMap_ratWeightAt {q : ℕ} (hq : 2 ≤ q) (hp : Nat.Prime q) (hne2 : q ≠ 2) :
    IsQWeightMap (K := ℚ) q hq (ratWeightAt q) := by
  have : Fact q.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨fun u₁ u₂ => ?_, ?_⟩
  · unfold ratWeightAt
    rw [Units.val_mul, padicValRat.mul u₁.ne_zero u₂.ne_zero,
      padicValRat.mul u₁.ne_zero u₂.ne_zero]
    ring
  · unfold ratWeightAt
    have hndvd : ¬ 2 ∣ q := fun hdvd => hne2 ((hp.dvd_iff_eq (by decide)).mp hdvd)
    rw [coe_qUnit, padicValRat.self hp.one_lt, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hndvd]
    norm_num

/-- Closed `0`-binder unramified ground Weil-Deligne pair at `q = 5` over `ℚ`. -/
def unramifiedGround5 : WeilDelignePair ℚ :=
  unramifiedPair ![Units.mk0 (1 : ℚ) (by norm_num), Units.mk0 (3 : ℚ) (by norm_num),
    Units.mk0 (9 : ℚ) (by norm_num)]
/-- Closed `0`-binder subregular ground Weil-Deligne pair at `q = 5` over `ℚ`. -/
def subregularGround5 : WeilDelignePair ℚ :=
  subregularPair 5 (by decide) (Units.mk0 (1 : ℚ) (by norm_num)) (Units.mk0 (1 : ℚ) (by norm_num))
/-- Closed `0`-binder regular Steinberg ground Weil-Deligne pair at `q = 5` over `ℚ`. -/
def steinbergGround5 : WeilDelignePair ℚ :=
  steinbergPair 5 (by decide) (Units.mk0 (1 : ℚ) (by norm_num))
/-- Closed `0`-binder subregular ground Weil-Deligne pair at `q = 7` over `ℚ`. -/
def subregularGround7 : WeilDelignePair ℚ :=
  subregularPair 7 (by decide) (Units.mk0 (1 / 2 : ℚ) (by norm_num))
    (Units.mk0 (1 : ℚ) (by norm_num))
/-- Closed `0`-binder regular Steinberg ground Weil-Deligne pair at `q = 11` over `ℚ`. -/
def steinbergGround11 : WeilDelignePair ℚ :=
  steinbergPair 11 (by decide) (Units.mk0 (1 / 11 : ℚ) (by norm_num))
/-- Closed `0`-binder pure unramified `WeightedWD3Triple ℚ` at `q = 5`, central weight `0`. -/
def pureUnramifiedGround5 : WeightedWD3Triple ℚ :=
  pureUnramifiedTriple 0 ![Units.mk0 (1 : ℚ) (by norm_num), Units.mk0 (3 : ℚ) (by norm_num),
    Units.mk0 (9 : ℚ) (by norm_num)]
/-- Closed `0`-binder pure subregular `WeightedWD3Triple ℚ` at `q = 7`, central weight `0`. -/
def pureSubregularGround7 : WeightedWD3Triple ℚ :=
  pureSubregularTriple 7 (by decide) 0 (Units.mk0 (1 / 2 : ℚ) (by norm_num))
    (Units.mk0 (1 : ℚ) (by norm_num))
/-- Closed `0`-binder pure Steinberg `WeightedWD3Triple ℚ` at `q = 11`, central weight `0`. -/
def pureSteinbergGround11 : WeightedWD3Triple ℚ :=
  pureSteinbergTriple 11 (by decide) 0 (Units.mk0 (1 / 11 : ℚ) (by norm_num))

/-- Closed `0`-binder verification of the three `q = 5` ground pairs over `ℚ`. -/
theorem ground_q5_realizations_verified :
    IsUnramifiedClass unramifiedGround5 ∧ unramifiedGround5.frob.val.trace = 13 ∧
      (tateTwistPair 5 (by decide) subregularGround5).frob.val.det = 1 / 25 ∧
      IsPolarizedSelfDual (RingHom.id ℚ) 5 (by decide) steinbergGround5 := by
  refine ⟨rfl, ?_, ?_, isPolarizedSelfDual_steinbergPair (RingHom.id ℚ) 5 (by decide) (by norm_num)⟩
  · simp only [unramifiedGround5, unramifiedPair, TauCeti.trace_diagGL, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num
  · rw [tateTwistPair, det_tateTwistFrob, subregularGround5,
      (charpoly_and_det_subregularPair 5 (by decide) _ _).2]
    norm_num

/-- Closed `0`-binder verification of `subregularGround7` (`q = 7`) and `steinbergGround11`. -/
theorem ground_q7_q11_realizations_verified :
    IsSubregularClass subregularGround7 ∧ subregularGround7.frob.val.det = 7 / 4 ∧
      IsSteinbergClass steinbergGround11 ∧ steinbergGround11.frob.val.det = 1 := by
  refine ⟨⟨subregularMonodromy_ne_zero, subregularMonodromy_sq ℚ⟩, ?_,
    ⟨steinbergMonodromy_sq_ne_zero, steinbergMonodromy_cubed ℚ⟩, ?_⟩
  · rw [subregularGround7, (charpoly_and_det_subregularPair 7 (by decide) _ _).2]
    norm_num
  · rw [steinbergGround11, (charpoly_and_det_steinbergPair 11 (by decide) _).2]
    norm_num

/-- Closed `0`-binder purity verification at `q = 5, 7, 11` over `ℚ`. -/
theorem ground_multi_prime_pure_triples_verified :
    IsPureWDTriple 5 0 (ratWeightAt 5) pureUnramifiedGround5 ∧
      IsPureWDTriple 7 0 (ratWeightAt 7) pureSubregularGround7 ∧
      IsPureWDTriple 11 0 (ratWeightAt 11) pureSteinbergGround11 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hm7 : IsQWeightMap (K := ℚ) 7 (by decide) (ratWeightAt 7) :=
    isQWeightMap_ratWeightAt (by decide) (by decide) (by decide)
  have hm11 : IsQWeightMap (K := ℚ) 11 (by decide) (ratWeightAt 11) :=
    isQWeightMap_ratWeightAt (by decide) (by decide) (by decide)
  refine ⟨isPureWDTriple_pureUnramifiedTriple 5 0 (ratWeightAt 5) _
    (fin3_forall (by simp [ratWeightAt]) ?_ ?_), ?_, ?_⟩
  · change 2 * padicValRat 5 ((3 : ℕ) : ℚ) + padicValRat 2 ((3 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    norm_num
  · change 2 * padicValRat 5 ((9 : ℕ) : ℚ) + padicValRat 2 ((9 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 9),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 9)]
    norm_num
  · refine isPureWDTriple_pureSubregularTriple 7 (by decide) 0 hm7 ?_ (by simp [ratWeightAt])
    unfold ratWeightAt
    change 2 * padicValRat 7 (1 / ((2 : ℕ) : ℚ)) + padicValRat 2 (1 / ((2 : ℕ) : ℚ)) = 0 - 1
    rw [one_div, padicValRat.inv, padicValRat.inv, padicValRat.self (by decide : 1 < 2),
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 2)]
    norm_num
  · refine isPureWDTriple_pureSteinbergTriple 11 (by decide) 0 hm11 ?_
    unfold ratWeightAt
    change 2 * padicValRat 11 (1 / ((11 : ℕ) : ℚ)) + padicValRat 2 (1 / ((11 : ℕ) : ℚ)) = 0 - 2
    rw [one_div, padicValRat.inv, padicValRat.inv, padicValRat.self (by decide : 1 < 11),
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 11)]
    norm_num

/-- Unramified companion `(diag(25, 5, 1), 0)` sharing the Frobenius of `steinbergGround5`. -/
def unramifiedAmbig5 : WeilDelignePair ℚ :=
  unramifiedPair (steinbergEig 5 (by decide) (Units.mk0 (1 : ℚ) (by norm_num)))
/-- Subregular companion `(diag(25, 5, 1), E_{0,1})` sharing the Frobenius of `steinbergGround5`. -/
def subregularAmbig5 : WeilDelignePair ℚ :=
  subregularPair 5 (by decide) (Units.mk0 (5 : ℚ) (by norm_num)) (Units.mk0 (1 : ℚ) (by norm_num))
/-- Closed `0`-binder diagonal unit triple `(2, 3, 7)` over `ℚ` having no `5`-ratio pairs. -/
def nonRatioDiag5 : Fin 3 → ℚˣ :=
  ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (3 : ℚ) (by norm_num),
    Units.mk0 (7 : ℚ) (by norm_num)]
/-- Degenerate `q = 1` unramified identity pair `(1, 0)` over `ℚ`. -/
def degenerateIdPair : WeilDelignePair ℚ := ⟨1, 0⟩
/-- Degenerate `q = 1` Steinberg-monodromy identity pair `(1, E_{0,1} + E_{1,2})` over `ℚ`. -/
def degenerateSteinbergPair : WeilDelignePair ℚ := ⟨1, steinbergMonodromy ℚ⟩

/-- Positive invariants of `unramifiedAmbig5`, `subregularAmbig5`, `nonRatioDiag5`, and `q = 1`. -/
theorem ground_ambiguous_companions_verified :
    IsWDComm 5 unramifiedAmbig5 ∧ IsSubregularClass subregularAmbig5 ∧
      (TauCeti.diagGL nonRatioDiag5).val.trace = 12 ∧
      (conjWD 1 degenerateSteinbergPair).monodromy -
          (conjWD 1 degenerateIdPair).monodromy = steinbergMonodromy ℚ := by
  refine ⟨(isWeilDelignePair_unramifiedPair 5 _).1,
    ⟨subregularMonodromy_ne_zero, subregularMonodromy_sq ℚ⟩, ?_, ?_⟩
  · simp only [TauCeti.trace_diagGL, Fin.sum_univ_three, nonRatioDiag5, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  · simp [conjWD_one, degenerateSteinbergPair, degenerateIdPair]

/-- **Sharpness 1 (Semisimple Frobenius data alone is ambiguous without monodromy purity)**:
`unramifiedAmbig5` and `steinbergGround5` share `frob` yet are not `GL_3(ℚ)`-isomorphic. -/
theorem sharp_semisimple_only_ambiguous_without_purity :
    IsWeilDelignePair 5 unramifiedAmbig5 ∧ IsWeilDelignePair 5 steinbergGround5 ∧
      unramifiedAmbig5.frob = steinbergGround5.frob ∧
      ¬ AreWDIso unramifiedAmbig5 steinbergGround5 :=
  ⟨(isWeilDelignePair_unramifiedPair 5 _).2,
    (isWeilDelignePair_steinbergPair 5 (by decide) _).1, rfl,
    (not_areWDIso_across_jordan_classes (W₀ := unramifiedAmbig5) (W₁ := subregularAmbig5)
      (W₂ := steinbergGround5) rfl ⟨subregularMonodromy_ne_zero, subregularMonodromy_sq ℚ⟩
      ⟨steinbergMonodromy_sq_ne_zero, steinbergMonodromy_cubed ℚ⟩).2.1⟩

/-- **Sharpness 2 (All three Jordan classes share one Frobenius matrix without purity)**:
`subregularAmbig5` also shares `steinbergGround5.frob` while being non-isomorphic to both. -/
theorem sharp_subregular_also_shares_steinberg_frob :
    IsWeilDelignePair 5 subregularAmbig5 ∧ subregularAmbig5.frob = steinbergGround5.frob ∧
      ¬ AreWDIso unramifiedAmbig5 subregularAmbig5 ∧
      ¬ AreWDIso subregularAmbig5 steinbergGround5 := by
  have hfrob : subregularAmbig5.frob = steinbergGround5.frob := by
    change TauCeti.diagGL (subregularEig 5 (by decide) _ _) =
      TauCeti.diagGL (steinbergEig 5 (by decide) _)
    congr 1
    apply _root_.funext
    refine fin3_forall ?_ (Units.ext (by norm_num [subregularEig, steinbergEig]))
      (Units.ext (by norm_num [subregularEig, steinbergEig]))
    ext
    simp only [subregularEig, steinbergEig, Matrix.cons_val_zero, Units.val_mul,
      Units.val_pow_eq_pow_val, coe_qUnit]
    norm_num
  have hdisj := not_areWDIso_across_jordan_classes
    (W₀ := unramifiedAmbig5) (W₁ := subregularAmbig5) (W₂ := steinbergGround5) rfl
    ⟨subregularMonodromy_ne_zero, subregularMonodromy_sq ℚ⟩
    ⟨steinbergMonodromy_sq_ne_zero, steinbergMonodromy_cubed ℚ⟩
  exact ⟨(isWeilDelignePair_subregularPair 5 (by decide) _ _).1, hfrob, hdisj.1, hdisj.2.2⟩

/-- **Sharpness 3 (No-`q`-ratio eigenvalues force zero monodromy)**: for `Φ = diag(2, 3, 7)` at
`q = 5` over `ℚ`, every `N ∈ M_3(ℚ)` satisfying `Φ * N = 5 • (N * Φ)` satisfies `N = 0`. -/
theorem sharp_nonRatio_eigenvalues_force_zero_monodromy :
    ∀ N : Matrix (Fin 3) (Fin 3) ℚ,
      (TauCeti.diagGL nonRatioDiag5).val * N =
          (5 : ℚ) • (N * (TauCeti.diagGL nonRatioDiag5).val) →
        N = 0 := fun _ hcomm =>
  monodromy_eq_zero_of_no_q_ratio (q := 5) nonRatioDiag5
    (fin3_forall2 (by norm_num [nonRatioDiag5]) (by norm_num [nonRatioDiag5])
      (by norm_num [nonRatioDiag5]) (by norm_num [nonRatioDiag5]) (by norm_num [nonRatioDiag5])
      (by norm_num [nonRatioDiag5]) (by norm_num [nonRatioDiag5]) (by norm_num [nonRatioDiag5])
      (by norm_num [nonRatioDiag5])) hcomm

/-- **Sharpness 4 (Degenerate `q = 1` breaks eigenvalue-ratio separation)**: at `q = 1`, `Φ = 1`
commutes with both `N = 0` and `N = E_{0,1} + E_{1,2} ≠ 0` despite equal diagonal weights. -/
theorem sharp_degenerate_q_eq_one_breaks_separation :
    IsWeilDelignePair 1 degenerateIdPair ∧ IsWeilDelignePair 1 degenerateSteinbergPair ∧
      degenerateSteinbergPair.monodromy ≠ 0 ∧
      ¬ AreWDIso degenerateIdPair degenerateSteinbergPair := by
  refine ⟨⟨by simp [degenerateIdPair], by simp [IsWDComm, degenerateIdPair]⟩,
    ⟨steinbergMonodromy_cubed ℚ, by simp [IsWDComm, degenerateSteinbergPair]⟩,
    steinbergMonodromy_ne_zero, ?_⟩
  intro ⟨P, hP⟩
  have hm := congrArg WeilDelignePair.monodromy hP
  simp only [conjWD, degenerateIdPair, conjMonodromy_zero, degenerateSteinbergPair] at hm
  exact steinbergMonodromy_ne_zero hm.symm

/-- **Sharpness 5 (Omitting inverse/transpose/minus breaks dual Weil-Deligne commutation and
skew-symmetry)** on `subregularGround5` (`Φ = diag(5, 1, 1)`, `N = E_{0,1}`) at `q = 5`. -/
theorem sharp_unsigned_transpose_breaks_wd_commutation :
    subregularGround5.frob.valᵀ * subregularGround5.monodromyᵀ ≠
        (5 : ℚ) • (subregularGround5.monodromyᵀ * subregularGround5.frob.valᵀ) ∧
      ((subregularGround5.frob⁻¹ : GL (Fin 3) ℚ).val)ᵀ * subregularGround5.monodromy ≠
        (5 : ℚ) • (subregularGround5.monodromy *
          ((subregularGround5.frob⁻¹ : GL (Fin 3) ℚ).val)ᵀ) ∧
      sesqPairing (RingHom.id ℚ) (subregularGround5.monodromy *ᵥ ![0, 1, 0]) ![1, 0, 0] +
          sesqPairing (RingHom.id ℚ) ![0, 1, 0] (subregularGround5.monodromyᵀ *ᵥ ![1, 0, 0]) ≠
        0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    have h10 := congrFun (congrFun h1 1) 0
    simp [subregularGround5, subregularPair, subregularEig, subregularMonodromy] at h10
    norm_num at h10
  · intro h2
    have h01 := congrFun (congrFun h2 0) 1
    simp [subregularGround5, subregularPair, subregularEig, subregularMonodromy, ← map_inv] at h01
    norm_num at h01
  · simp only [sesqPairing, subregularGround5, subregularPair, subregularMonodromy,
      RingHom.id_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.transpose_single,
      Matrix.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

end NumberTheory.Automorphic.LocalMonodromUn3
