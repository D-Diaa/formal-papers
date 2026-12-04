module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Divisors

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Half-Integral Genus-Two Symmetric Matrices and the Maass Saito–Kurokawa Spezialschar

This module develops the arithmetic infrastructure for half-integral genus-two symmetric Fourier
matrices $T = \begin{pmatrix} n & r/2 \\ r/2 & m \end{pmatrix}$ and formalizes the Maass
Saito–Kurokawa *Spezialschar* recurrence, unimodular $\mathrm{GL}_2(\mathbb{Z})$-congruence
invariance, Fourier–Jacobi index-one descent, and the exact $\mathbb{C}$-linear isomorphism between
index-one cusp Fourier coefficient systems and the Maass Spezialschar following Maass (1979),
Zagier (1981), and Eichler–Zagier (1985, Chapter II, §6).

## Main declarations

* `JacobiForm.HalfIntSym2`: half-integral $2 \times 2$ symmetric matrices encoded by integer triples
  $(n, r, m) \in \mathbb{Z}^3$ representing $\begin{pmatrix} n & r/2 \\ r/2 & m \end{pmatrix}$,
  equipped with `AddCommGroup`, `HalfIntSym2.disc`, `HalfIntSym2.content`,
  `HalfIntSym2.IsPosSemidef`, `HalfIntSym2.IsPosDef`, and unimodular congruence
  `HalfIntSym2.congrGL2`.
* `JacobiForm.HalfIntSym2.disc_congrGL2`, `JacobiForm.HalfIntSym2.content_congrGL2`,
  `JacobiForm.HalfIntSym2.isPosDef_congrGL2_iff`,
  `JacobiForm.HalfIntSym2.isPosSemidef_congrGL2_iff`: exact $\mathrm{GL}_2(\mathbb{Z})$-invariance
  of discriminant, content, positive definiteness, and positive semidefiniteness.
* `JacobiForm.IsIndexOneCuspCoeff`, `JacobiForm.maassLiftCoeff`,
  `JacobiForm.IsMaassSpezialschar`, `JacobiForm.fourierJacobiCoeff`: index-one cusp Fourier
  systems, the weight-$k$ Maass lift divisor sum, the Maass Spezialschar predicate, and index-$m$
  Fourier–Jacobi slices.
* `JacobiForm.maassLiftCoeff_index_one`, `JacobiForm.maassLiftCoeff_congrGL2`,
  `JacobiForm.isMaassSpezialschar_maassLiftCoeff`: exact index-one slice identity and unconditional
  $\mathrm{GL}_2(\mathbb{Z})$-invariance and Spezialschar membership of the Maass lift.
* `JacobiForm.isIndexOneCuspCoeff_fourierJacobiCoeff_one`,
  `JacobiForm.maassLiftCoeff_fourierJacobiCoeff_one`,
  `JacobiForm.maassSpezialscharLinearEquiv`: converse Fourier–Jacobi descent and the explicit
  $\mathbb{C}$-linear isomorphism between `indexOneCuspSubmodule` and
  `maassSpezialscharSubmodule k`.
* `JacobiForm.maassLiftCoeff_congrGL2_ne_of_nonDiscInvCoeff`: sharpness of index-one discriminant
  invariance for $\mathrm{GL}_2(\mathbb{Z})$-invariance of `maassLiftCoeff`.
-/

@[expose] public noncomputable section

namespace JacobiForm

/-! ### Half-Integral Genus-Two Symmetric Matrices and $\mathrm{GL}_2(\mathbb{Z})$ Congruence -/

/-- A half-integral $2 \times 2$ symmetric matrix
$T = \begin{pmatrix} n & r/2 \\ r/2 & m \end{pmatrix}$ encoded by its integer coordinates
$(n, r, m) \in \mathbb{Z}^3$ (`\label{def:half-int-sym2}`). -/
@[ext]
structure HalfIntSym2 where
  /-- Upper-left diagonal entry $n \in \mathbb{Z}$. -/
  n : ℤ
  /-- Doubled off-diagonal entry $r \in \mathbb{Z}$ (representing $r / 2$). -/
  r : ℤ
  /-- Lower-right diagonal entry $m \in \mathbb{Z}$. -/
  m : ℤ
  deriving DecidableEq, Repr

namespace HalfIntSym2

instance : Zero HalfIntSym2 := ⟨⟨0, 0, 0⟩⟩

instance : Add HalfIntSym2 := ⟨fun T₁ T₂ ↦ ⟨T₁.n + T₂.n, T₁.r + T₂.r, T₁.m + T₂.m⟩⟩

instance : Neg HalfIntSym2 := ⟨fun T ↦ ⟨-T.n, -T.r, -T.m⟩⟩

instance : Sub HalfIntSym2 := ⟨fun T₁ T₂ ↦ ⟨T₁.n - T₂.n, T₁.r - T₂.r, T₁.m - T₂.m⟩⟩

instance : SMul ℕ HalfIntSym2 := ⟨fun k T ↦ ⟨k • T.n, k • T.r, k • T.m⟩⟩

instance : SMul ℤ HalfIntSym2 := ⟨fun k T ↦ ⟨k • T.n, k • T.r, k • T.m⟩⟩

@[simp]
theorem zero_n : (0 : HalfIntSym2).n = 0 := rfl

@[simp]
theorem zero_r : (0 : HalfIntSym2).r = 0 := rfl

@[simp]
theorem zero_m : (0 : HalfIntSym2).m = 0 := rfl

@[simp]
theorem add_n (T₁ T₂ : HalfIntSym2) : (T₁ + T₂).n = T₁.n + T₂.n := rfl

@[simp]
theorem add_r (T₁ T₂ : HalfIntSym2) : (T₁ + T₂).r = T₁.r + T₂.r := rfl

@[simp]
theorem add_m (T₁ T₂ : HalfIntSym2) : (T₁ + T₂).m = T₁.m + T₂.m := rfl

@[simp]
theorem neg_n (T : HalfIntSym2) : (-T).n = -T.n := rfl

@[simp]
theorem neg_r (T : HalfIntSym2) : (-T).r = -T.r := rfl

@[simp]
theorem neg_m (T : HalfIntSym2) : (-T).m = -T.m := rfl

@[simp]
theorem sub_n (T₁ T₂ : HalfIntSym2) : (T₁ - T₂).n = T₁.n - T₂.n := rfl

@[simp]
theorem sub_r (T₁ T₂ : HalfIntSym2) : (T₁ - T₂).r = T₁.r - T₂.r := rfl

@[simp]
theorem sub_m (T₁ T₂ : HalfIntSym2) : (T₁ - T₂).m = T₁.m - T₂.m := rfl

@[simp]
theorem nsmul_n (k : ℕ) (T : HalfIntSym2) : (k • T).n = k • T.n := rfl

@[simp]
theorem nsmul_r (k : ℕ) (T : HalfIntSym2) : (k • T).r = k • T.r := rfl

@[simp]
theorem nsmul_m (k : ℕ) (T : HalfIntSym2) : (k • T).m = k • T.m := rfl

@[simp]
theorem zsmul_n (k : ℤ) (T : HalfIntSym2) : (k • T).n = k • T.n := rfl

@[simp]
theorem zsmul_r (k : ℤ) (T : HalfIntSym2) : (k • T).r = k • T.r := rfl

@[simp]
theorem zsmul_m (k : ℤ) (T : HalfIntSym2) : (k • T).m = k • T.m := rfl

instance : AddCommGroup HalfIntSym2 where
  add_assoc a b c := by
    ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
  zero_add a := by
    ext
    · exact zero_add _
    · exact zero_add _
    · exact zero_add _
  add_zero a := by
    ext
    · exact add_zero _
    · exact add_zero _
    · exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by
    ext
    · simp
    · simp
    · simp
  nsmul_succ k a := by
    ext
    · exact succ_nsmul _ _
    · exact succ_nsmul _ _
    · exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by
    ext
    · simp
    · simp
    · simp
  zsmul_succ' k a := by
    ext
    · exact SubNegMonoid.zsmul_succ' k a.n
    · exact SubNegMonoid.zsmul_succ' k a.r
    · exact SubNegMonoid.zsmul_succ' k a.m
  zsmul_neg' k a := by
    ext
    · exact SubNegMonoid.zsmul_neg' k a.n
    · exact SubNegMonoid.zsmul_neg' k a.r
    · exact SubNegMonoid.zsmul_neg' k a.m
  neg_add_cancel a := by
    ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · exact neg_add_cancel _
  add_comm a b := by
    ext
    · exact add_comm _ _
    · exact add_comm _ _
    · exact add_comm _ _
  sub_eq_add_neg a b := by
    ext
    · exact sub_eq_add_neg _ _
    · exact sub_eq_add_neg _ _
    · exact sub_eq_add_neg _ _

/-- The primitive unit diagonal matrix $I_2 \leftrightarrow (1, 0, 1)$ of discriminant $4$
(`\label{def:half-int-sym2}`). -/
def unitDiag : HalfIntSym2 := ⟨1, 0, 1⟩

/-- The primitive hexagonal matrix $(1, 1, 1)$ of discriminant $3$
(`\label{def:half-int-sym2}`). -/
def hexagonalForm : HalfIntSym2 := ⟨1, 1, 1⟩

/-- The discriminant $\Delta(T) = \det(2T) = 4 n m - r^2$ of a half-integral symmetric matrix
(`\label{def:half-int-sym2}`). -/
def disc (T : HalfIntSym2) : ℤ :=
  4 * T.n * T.m - T.r ^ 2

/-- The arithmetic content $\gcd(n, \gcd(r, m)) \in \mathbb{N}$ of a half-integral symmetric matrix
(`\label{def:half-int-sym2}`). -/
def content (T : HalfIntSym2) : ℕ :=
  Int.gcd T.n (Int.gcd T.r T.m)

/-- Positive semidefiniteness $n \ge 0 \wedge m \ge 0 \wedge 4 n m - r^2 \ge 0$ of a half-integral
genus-two matrix (`\label{def:half-int-sym2}`). -/
def IsPosSemidef (T : HalfIntSym2) : Prop :=
  0 ≤ T.n ∧ 0 ≤ T.m ∧ 0 ≤ T.disc

/-- Positive definiteness $n > 0 \wedge m > 0 \wedge 4 n m - r^2 > 0$ of a half-integral genus-two
matrix (`\label{def:half-int-sym2}`). -/
def IsPosDef (T : HalfIntSym2) : Prop :=
  0 < T.n ∧ 0 < T.m ∧ 0 < T.disc

instance instDecidableIsPosSemidef (T : HalfIntSym2) : Decidable T.IsPosSemidef :=
  inferInstanceAs (Decidable (0 ≤ T.n ∧ 0 ≤ T.m ∧ 0 ≤ T.disc))

instance instDecidableIsPosDef (T : HalfIntSym2) : Decidable T.IsPosDef :=
  inferInstanceAs (Decidable (0 < T.n ∧ 0 < T.m ∧ 0 < T.disc))

@[simp]
theorem disc_zero : disc (0 : HalfIntSym2) = 0 := by
  decide

@[simp]
theorem content_zero : content (0 : HalfIntSym2) = 0 := by
  decide

/-- Exact discriminant $\Delta(1, 0, 1) = 4$ (`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem disc_unitDiag : disc unitDiag = 4 := by
  decide

/-- Exact discriminant $\Delta(1, 1, 1) = 3$ (`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem disc_hexagonalForm : disc hexagonalForm = 3 := by
  decide

/-- Primitive content $\mathrm{cont}(1, 0, 1) = 1$ (`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem content_unitDiag : content unitDiag = 1 := by
  decide

/-- Primitive content $\mathrm{cont}(1, 1, 1) = 1$ (`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem content_hexagonalForm : content hexagonalForm = 1 := by
  decide

/-- The zero matrix is positive semidefinite (`\label{prop:half-int-sym2-congruence}`). -/
theorem isPosSemidef_zero : IsPosSemidef (0 : HalfIntSym2) := by
  refine ⟨le_rfl, le_rfl, ?_⟩
  simp [disc_zero]

/-- Positive definiteness of the unit diagonal matrix $(1, 0, 1)$
(`\label{prop:half-int-sym2-congruence}`). -/
theorem isPosDef_unitDiag : IsPosDef unitDiag := by
  decide

/-- Positive definiteness of the hexagonal matrix $(1, 1, 1)$
(`\label{prop:half-int-sym2-congruence}`). -/
theorem isPosDef_hexagonalForm : IsPosDef hexagonalForm := by
  decide

/-- Every positive definite matrix in `HalfIntSym2` is positive semidefinite
(`\label{prop:half-int-sym2-congruence}`). -/
theorem IsPosDef.isPosSemidef {T : HalfIntSym2} (h : IsPosDef T) : IsPosSemidef T :=
  ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- Positive semidefiniteness of $(1, 0, 1)$ (`\label{prop:half-int-sym2-congruence}`). -/
theorem isPosSemidef_unitDiag : IsPosSemidef unitDiag :=
  isPosDef_unitDiag.isPosSemidef

/-- Positive semidefiniteness of $(1, 1, 1)$ (`\label{prop:half-int-sym2-congruence}`). -/
theorem isPosSemidef_hexagonalForm : IsPosSemidef hexagonalForm :=
  isPosDef_hexagonalForm.isPosSemidef

/-- Every positive definite matrix in `HalfIntSym2` has strictly positive content
(`\label{prop:half-int-sym2-congruence}`). -/
theorem IsPosDef.content_pos {T : HalfIntSym2} (h : IsPosDef T) : 0 < content T := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hn0 : T.n = 0 := (Int.gcd_eq_zero_iff.mp h0).1
  linarith [h.1]

/-- Characterization of positive definiteness for an index-one matrix $(n, r, 1)$
(`\label{thm:maass-lift-spezialschar}`). -/
theorem isPosDef_index_one_iff (n : ℕ) (r : ℤ) :
    IsPosDef (⟨(n : ℤ), r, 1⟩ : HalfIntSym2) ↔ r ^ 2 < 4 * (n : ℤ) := by
  constructor
  · rintro ⟨_, _, hdisc⟩
    dsimp [disc] at hdisc
    linarith
  · intro hlt
    have hsq : 0 ≤ r ^ 2 := sq_nonneg r
    dsimp [IsPosDef, disc]
    refine ⟨by omega, by omega, by linarith⟩

/-- Sufficient condition $r^2 < 4 n$ for positive definiteness of $(n, r, 1)$
(`\label{thm:maass-lift-spezialschar}`). -/
theorem isPosDef_index_one_of_lt {n : ℕ} {r : ℤ} (hlt : r ^ 2 < 4 * (n : ℤ)) :
    IsPosDef (⟨(n : ℤ), r, 1⟩ : HalfIntSym2) :=
  (isPosDef_index_one_iff n r).mpr hlt

@[simp]
theorem content_index_one (n : ℤ) (r : ℤ) :
    (⟨n, r, 1⟩ : HalfIntSym2).content = 1 := by
  simp [content]

theorem content_dvd_n (T : HalfIntSym2) : (T.content : ℤ) ∣ T.n :=
  Int.gcd_dvd_left T.n (Int.gcd T.r T.m)

theorem content_dvd_r (T : HalfIntSym2) : (T.content : ℤ) ∣ T.r :=
  dvd_trans (Int.gcd_dvd_right T.n (Int.gcd T.r T.m)) (Int.gcd_dvd_left T.r T.m)

theorem content_dvd_m (T : HalfIntSym2) : (T.content : ℤ) ∣ T.m :=
  dvd_trans (Int.gcd_dvd_right T.n (Int.gcd T.r T.m)) (Int.gcd_dvd_right T.r T.m)

/-- Matrix congruence action on `HalfIntSym2` for an arbitrary $2 \times 2$ integer matrix $M$,
used internally to establish divisibility and polynomial determinant identities. -/
private def congrMat (M : Matrix (Fin 2) (Fin 2) ℤ) (T : HalfIntSym2) : HalfIntSym2 where
  n := M 0 0 ^ 2 * T.n + M 0 0 * M 1 0 * T.r + M 1 0 ^ 2 * T.m
  r := 2 * M 0 0 * M 0 1 * T.n + (M 0 0 * M 1 1 + M 0 1 * M 1 0) * T.r +
    2 * M 1 0 * M 1 1 * T.m
  m := M 0 1 ^ 2 * T.n + M 0 1 * M 1 1 * T.r + M 1 1 ^ 2 * T.m

/-- Unimodular right congruence $T[U] \leftrightarrow U^{\mathsf{T}} T U$ of a half-integral
symmetric matrix $T$ by $U \in \mathrm{GL}_2(\mathbb{Z})$ (`\label{def:half-int-sym2}`). -/
def congrGL2 (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) : HalfIntSym2 where
  n := U.1 0 0 ^ 2 * T.n + U.1 0 0 * U.1 1 0 * T.r + U.1 1 0 ^ 2 * T.m
  r := 2 * U.1 0 0 * U.1 0 1 * T.n + (U.1 0 0 * U.1 1 1 + U.1 0 1 * U.1 1 0) * T.r +
    2 * U.1 1 0 * U.1 1 1 * T.m
  m := U.1 0 1 ^ 2 * T.n + U.1 0 1 * U.1 1 1 * T.r + U.1 1 1 ^ 2 * T.m

private lemma congrGL2_eq_congrMat (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    T.congrGL2 U = congrMat U.1 T :=
  rfl

/-- Unimodular congruence by $1 \in \mathrm{GL}_2(\mathbb{Z})$ is the identity
(`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem congrGL2_one (T : HalfIntSym2) : T.congrGL2 1 = T := by
  have h00 : ((1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).1 0 0) = 1 := rfl
  have h01 : ((1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).1 0 1) = 0 := rfl
  have h10 : ((1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).1 1 0) = 0 := rfl
  have h11 : ((1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).1 1 1) = 1 := rfl
  ext
  · simp [congrGL2, h00, h10]
  · simp [congrGL2, h00, h01, h10, h11]
  · simp [congrGL2, h01, h11]

/-- Right action compatibility $T[U_1 U_2] = (T[U_1])[U_2]$ corresponding to
$(U_1 U_2)^{\mathsf{T}} T (U_1 U_2) = U_2^{\mathsf{T}} (U_1^{\mathsf{T}} T U_1) U_2$
(`\label{prop:half-int-sym2-congruence}`). -/
theorem congrGL2_mul (U₁ U₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    T.congrGL2 (U₁ * U₂) = (T.congrGL2 U₁).congrGL2 U₂ := by
  ext
  · dsimp [congrGL2]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · dsimp [congrGL2]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · dsimp [congrGL2]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Unimodular congruence fixes $0 \in \mathcal{S}_2(\tfrac{1}{2}\mathbb{Z})$
(`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem congrGL2_zero (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (0 : HalfIntSym2).congrGL2 U = 0 := by
  ext
  · simp [congrGL2]
  · simp [congrGL2]
  · simp [congrGL2]

/-- Additivity of unimodular congruence in $T$ (`\label{prop:half-int-sym2-congruence}`). -/
theorem congrGL2_add (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T₁ T₂ : HalfIntSym2) :
    (T₁ + T₂).congrGL2 U = T₁.congrGL2 U + T₂.congrGL2 U := by
  ext
  · dsimp [congrGL2]
    ring
  · dsimp [congrGL2]
    ring
  · dsimp [congrGL2]
    ring

private lemma det_sq_eq_one (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0) ^ 2 = 1 := by
  have hdet : (U.det : ℤ) = U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  rw [← hdet]
  rcases Int.units_eq_one_or U.det with hu | hu
  · rw [hu]
    norm_num
  · rw [hu]
    norm_num

private lemma disc_congrMat (M : Matrix (Fin 2) (Fin 2) ℤ) (T : HalfIntSym2) :
    (congrMat M T).disc = (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 * T.disc := by
  dsimp [disc, congrMat]
  ring

/-- Exact $\mathrm{GL}_2(\mathbb{Z})$-invariance of the discriminant $\Delta(T[U]) = \Delta(T)$
(`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem disc_congrGL2 (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    (T.congrGL2 U).disc = T.disc := by
  rw [congrGL2_eq_congrMat, disc_congrMat, det_sq_eq_one, one_mul]

private lemma content_dvd_congrMat (M : Matrix (Fin 2) (Fin 2) ℤ) (T : HalfIntSym2) :
    T.content ∣ (congrMat M T).content := by
  refine Int.ofNat_dvd.mp ?_
  obtain ⟨kn, hkn⟩ := content_dvd_n T
  obtain ⟨kr, hkr⟩ := content_dvd_r T
  obtain ⟨km, hkm⟩ := content_dvd_m T
  have hdn : (T.content : ℤ) ∣ (congrMat M T).n := by
    refine ⟨M 0 0 ^ 2 * kn + M 0 0 * M 1 0 * kr + M 1 0 ^ 2 * km, ?_⟩
    dsimp [congrMat]
    rw [hkn, hkr, hkm]
    ring
  have hdr : (T.content : ℤ) ∣ (congrMat M T).r := by
    refine ⟨2 * M 0 0 * M 0 1 * kn + (M 0 0 * M 1 1 + M 0 1 * M 1 0) * kr +
      2 * M 1 0 * M 1 1 * km, ?_⟩
    dsimp [congrMat]
    rw [hkn, hkr, hkm]
    ring
  have hdm : (T.content : ℤ) ∣ (congrMat M T).m := by
    refine ⟨M 0 1 ^ 2 * kn + M 0 1 * M 1 1 * kr + M 1 1 ^ 2 * km, ?_⟩
    dsimp [congrMat]
    rw [hkn, hkr, hkm]
    ring
  exact Int.dvd_coe_gcd hdn (Int.dvd_coe_gcd hdr hdm)

/-- Exact $\mathrm{GL}_2(\mathbb{Z})$-invariance of the content
$\mathrm{cont}(T[U]) = \mathrm{cont}(T)$ (`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem content_congrGL2 (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    (T.congrGL2 U).content = T.content := by
  apply Nat.dvd_antisymm
  · have h1 := content_dvd_congrMat U⁻¹.1 (T.congrGL2 U)
    rw [← congrGL2_eq_congrMat, ← congrGL2_mul, mul_inv_cancel, congrGL2_one] at h1
    exact h1
  · exact content_dvd_congrMat U.1 T

private lemma four_mul_n_congrGL2_n (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    4 * T.n * (T.congrGL2 U).n =
      (2 * U.1 0 0 * T.n + U.1 1 0 * T.r) ^ 2 + U.1 1 0 ^ 2 * T.disc := by
  dsimp [congrGL2, disc]
  ring

private lemma four_mul_n_congrGL2_m (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    4 * T.n * (T.congrGL2 U).m =
      (2 * U.1 0 1 * T.n + U.1 1 1 * T.r) ^ 2 + U.1 1 1 ^ 2 * T.disc := by
  dsimp [congrGL2, disc]
  ring

private lemma pos_of_four_mul_eq {n r x a c d : ℤ} (hn : 0 < n) (hd : 0 < d)
    (heq : 4 * n * x = (2 * a * n + c * r) ^ 2 + c ^ 2 * d)
    (hac : ¬ (a = 0 ∧ c = 0)) : 0 < x := by
  have hsq1 : 0 ≤ (2 * a * n + c * r) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ c ^ 2 * d := mul_nonneg (sq_nonneg _) hd.le
  have hge : 0 ≤ x := by nlinarith
  rcases eq_or_lt_of_le hge with hx0 | hpos
  · exfalso
    rw [← hx0, mul_zero] at heq
    have hc2 : c ^ 2 * d = 0 := by linarith
    have hc0 : c = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hc2).resolve_right hd.ne')
    rw [hc0] at heq
    have ha_sq : (2 * a * n + 0 * r) ^ 2 = 0 := by linarith
    have ha_lin : 2 * a * n + 0 * r = 0 := sq_eq_zero_iff.mp ha_sq
    have ha0 : a = 0 := by nlinarith
    exact hac ⟨ha0, hc0⟩
  · exact hpos

private lemma isPosDef_congrGL2_of_isPosDef (U : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    {T : HalfIntSym2} (hT : T.IsPosDef) : (T.congrGL2 U).IsPosDef := by
  rcases hT with ⟨hn, _, hdisc⟩
  have hdet := det_sq_eq_one U
  have hn' : 0 < (T.congrGL2 U).n := by
    refine pos_of_four_mul_eq hn hdisc (four_mul_n_congrGL2_n U T) ?_
    rintro ⟨ha0, hc0⟩
    rw [ha0, hc0] at hdet
    norm_num at hdet
  have hm' : 0 < (T.congrGL2 U).m := by
    refine pos_of_four_mul_eq hn hdisc (four_mul_n_congrGL2_m U T) ?_
    rintro ⟨hb0, hd0⟩
    rw [hb0, hd0] at hdet
    norm_num at hdet
  refine ⟨hn', hm', ?_⟩
  rw [disc_congrGL2]
  exact hdisc

/-- Unimodular congruence preserves positive definiteness
(`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem isPosDef_congrGL2_iff (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    (T.congrGL2 U).IsPosDef ↔ T.IsPosDef := by
  constructor
  · intro h
    have hinv := isPosDef_congrGL2_of_isPosDef U⁻¹ h
    rwa [← congrGL2_mul, mul_inv_cancel, congrGL2_one] at hinv
  · exact isPosDef_congrGL2_of_isPosDef U

private lemma isPosSemidef_congrGL2_of_isPosSemidef (U : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    {T : HalfIntSym2} (hT : T.IsPosSemidef) : (T.congrGL2 U).IsPosSemidef := by
  rcases hT with ⟨hn, hm, hdisc⟩
  rcases eq_or_lt_of_le hn with hn0 | hnpos
  · have hr0 : T.r = 0 := by
      have hd0 : 0 ≤ 4 * T.n * T.m - T.r ^ 2 := hdisc
      rw [← hn0] at hd0
      nlinarith [sq_nonneg T.r]
    have hn' : 0 ≤ (T.congrGL2 U).n := by
      dsimp [congrGL2]
      rw [← hn0, hr0]
      nlinarith [sq_nonneg (U.1 1 0)]
    have hm' : 0 ≤ (T.congrGL2 U).m := by
      dsimp [congrGL2]
      rw [← hn0, hr0]
      nlinarith [sq_nonneg (U.1 1 1)]
    refine ⟨hn', hm', ?_⟩
    rw [disc_congrGL2]
    exact hdisc
  · have hn' : 0 ≤ (T.congrGL2 U).n := by
      have hsq1 : 0 ≤ (2 * U.1 0 0 * T.n + U.1 1 0 * T.r) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ U.1 1 0 ^ 2 * T.disc := mul_nonneg (sq_nonneg _) hdisc
      have h4nn := four_mul_n_congrGL2_n U T
      nlinarith
    have hm' : 0 ≤ (T.congrGL2 U).m := by
      have hsq1 : 0 ≤ (2 * U.1 0 1 * T.n + U.1 1 1 * T.r) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ U.1 1 1 ^ 2 * T.disc := mul_nonneg (sq_nonneg _) hdisc
      have h4nm := four_mul_n_congrGL2_m U T
      nlinarith
    refine ⟨hn', hm', ?_⟩
    rw [disc_congrGL2]
    exact hdisc

/-- Unimodular congruence preserves positive semidefiniteness
(`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem isPosSemidef_congrGL2_iff (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    (T.congrGL2 U).IsPosSemidef ↔ T.IsPosSemidef := by
  constructor
  · intro h
    have hinv := isPosSemidef_congrGL2_of_isPosSemidef U⁻¹ h
    rwa [← congrGL2_mul, mul_inv_cancel, congrGL2_one] at hinv
  · exact isPosSemidef_congrGL2_of_isPosSemidef U

end HalfIntSym2

/-! ### Elementary Unimodular Matrices in $\mathrm{GL}_2(\mathbb{Z})$ -/

/-- Entrywise multiplication criterion for $2 \times 2$ integer matrices equal to $I_2$
(`\label{def:half-int-sym2}`). -/
theorem HalfIntSym2.matrix_of_mul_eq_one {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (h00 : a₁ * a₂ + b₁ * c₂ = 1) (h01 : a₁ * b₂ + b₁ * d₂ = 0)
    (h10 : c₁ * a₂ + d₁ * c₂ = 0) (h11 : c₁ * b₂ + d₁ * d₂ = 1) :
    (Matrix.of fun (i j : Fin 2) ↦
        if i = 0 then if j = 0 then a₁ else b₁ else if j = 0 then c₁ else d₁) *
      (Matrix.of fun (i j : Fin 2) ↦
        if i = 0 then if j = 0 then a₂ else b₂ else if j = 0 then c₂ else d₂) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · fin_cases j
    · simpa using h00
    · simpa using h01
  · fin_cases j
    · simpa using h10
    · simpa using h11

/-- The lower-triangular unipotent shear $L_\lambda = \begin{pmatrix} 1 & 0 \\ \lambda & 1
\end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z})$ generating elliptic Jacobi translations on index-one
slices (`\label{def:half-int-sym2}`). -/
def lowerShearGL2 (lam : ℤ) : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else 0 else if j = 0 then lam else 1
  inv := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else 0 else if j = 0 then -lam else 1
  val_inv := HalfIntSym2.matrix_of_mul_eq_one (by ring) (by ring) (by ring) (by ring)
  inv_val := HalfIntSym2.matrix_of_mul_eq_one (by ring) (by ring) (by ring) (by ring)

/-- The diagonal reflection $S_- = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Z})$ reversing the off-diagonal sign $r \mapsto -r$
(`\label{def:half-int-sym2}`). -/
def signFlipGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then -1 else 0 else if j = 0 then 0 else 1
  inv := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then -1 else 0 else if j = 0 then 0 else 1
  val_inv := HalfIntSym2.matrix_of_mul_eq_one (by ring) (by ring) (by ring) (by ring)
  inv_val := HalfIntSym2.matrix_of_mul_eq_one (by ring) (by ring) (by ring) (by ring)

/-- The upper-triangular unipotent shear $U_1 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Z})$ mixing index $m = 1$ with $m = 2$ (`\label{def:half-int-sym2}`). -/
def upperShearGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else 1 else if j = 0 then 0 else 1
  inv := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else -1 else if j = 0 then 0 else 1
  val_inv := HalfIntSym2.matrix_of_mul_eq_one (by ring) (by ring) (by ring) (by ring)
  inv_val := HalfIntSym2.matrix_of_mul_eq_one (by ring) (by ring) (by ring) (by ring)

/-- Identity specialization $L_0 = 1$ in $\mathrm{GL}_2(\mathbb{Z})$
(`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem lowerShearGL2_zero : lowerShearGL2 0 = 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl

/-- Additive homomorphism law $L_{\lambda_1 + \lambda_2} = L_{\lambda_1} L_{\lambda_2}$
(`\label{prop:half-int-sym2-congruence}`). -/
theorem lowerShearGL2_add (lam₁ lam₂ : ℤ) :
    lowerShearGL2 (lam₁ + lam₂) = lowerShearGL2 lam₁ * lowerShearGL2 lam₂ := by
  ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, lowerShearGL2]
  fin_cases i
  · fin_cases j
    · simp
    · simp
  · fin_cases j
    · simp
    · simp

/-- Involution law $S_-^2 = 1$ in $\mathrm{GL}_2(\mathbb{Z})$
(`\label{prop:half-int-sym2-congruence}`). -/
@[simp]
theorem signFlipGL2_mul_self : signFlipGL2 * signFlipGL2 = 1 := by
  ext i j
  simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_two, signFlipGL2]
  fin_cases i
  · fin_cases j
    · simp
    · simp
  · fin_cases j
    · simp
    · simp

/-- Action of $L_\lambda$ on an index-one matrix $(n, r, 1)$
(`\label{thm:maass-spezialschar-equiv}`). -/
@[simp]
theorem congrGL2_lowerShearGL2_index_one (lam n r : ℤ) :
    (⟨n, r, 1⟩ : HalfIntSym2).congrGL2 (lowerShearGL2 lam) =
      ⟨n + lam * r + lam ^ 2, r + 2 * lam, 1⟩ := by
  ext
  · dsimp [HalfIntSym2.congrGL2, lowerShearGL2]
    ring
  · dsimp [HalfIntSym2.congrGL2, lowerShearGL2]
    ring
  · dsimp [HalfIntSym2.congrGL2, lowerShearGL2]
    ring

/-- Action of $S_-$ negating the off-diagonal coordinate $r$
(`\label{thm:maass-spezialschar-equiv}`). -/
@[simp]
theorem congrGL2_signFlipGL2 (T : HalfIntSym2) :
    HalfIntSym2.congrGL2 signFlipGL2 T = ⟨T.n, -T.r, T.m⟩ := by
  ext
  · dsimp [HalfIntSym2.congrGL2, signFlipGL2]
    ring
  · dsimp [HalfIntSym2.congrGL2, signFlipGL2]
    ring
  · dsimp [HalfIntSym2.congrGL2, signFlipGL2]
    ring

/-- Action of $U_1 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ on $(1, 0, 1)$, sending it to
$(1, 2, 2)$ (`\label{prop:maass-disc-invariance-sharpness}`). -/
@[simp]
theorem congrGL2_upperShearGL2_unitDiag :
    HalfIntSym2.unitDiag.congrGL2 upperShearGL2 = ⟨1, 2, 2⟩ := by
  ext
  · rfl
  · rfl
  · rfl

/-! ### Maass Saito–Kurokawa Spezialschar Recurrence and Lift -/

/-- An index-one Jacobi cusp Fourier coefficient system $c : \mathbb{N} \to \mathbb{Z} \to
\mathbb{C}$ satisfies cusp vanishing ($4 n \le r^2 \implies c(n, r) = 0$) and index-one
discriminant invariance ($4 n - r^2 = 4 n' - (r')^2 \implies c(n, r) = c(n', r')$)
(`\label{def:maass-spezialschar}`). -/
def IsIndexOneCuspCoeff (c : ℕ → ℤ → ℂ) : Prop :=
  (∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) ≤ r ^ 2 → c n r = 0) ∧
    (∀ (n n' : ℕ) (r r' : ℤ), 4 * (n : ℤ) - r ^ 2 = 4 * (n' : ℤ) - r' ^ 2 → c n r = c n' r')

/-- The weight-$k$ Maass lift coefficient map $\mathcal{M}_k(c)(T)$ associated to an index-one
coefficient function $c : \mathbb{N} \to \mathbb{Z} \to \mathbb{C}$, defined for positive definite
$T$ by $\sum_{d \mid \mathrm{cont}(T)} d^{k-1} c(n m / d^2, r / d)$ and $0$ otherwise
(`\label{def:maass-spezialschar}`). -/
def maassLiftCoeff (k : ℤ) (c : ℕ → ℤ → ℂ) (T : HalfIntSym2) : ℂ :=
  if T.IsPosDef then
    ∑ d ∈ Nat.divisors T.content,
      (d : ℂ) ^ (k - 1) * c (Int.toNat ((T.n * T.m) / ((d : ℤ) ^ 2))) (T.r / (d : ℤ))
  else 0

/-- The Maass Spezialschar predicate of weight $k \in \mathbb{Z}$ on genus-two Fourier coefficient
functions $A : \mathcal{S}_2(\tfrac{1}{2}\mathbb{Z}) \to \mathbb{C}$, requiring support on positive
definite matrices, $\mathrm{GL}_2(\mathbb{Z})$-congruence invariance, and the Maass divisor
recurrence (`\label{def:maass-spezialschar}`). -/
def IsMaassSpezialschar (k : ℤ) (A : HalfIntSym2 → ℂ) : Prop :=
  (∀ T : HalfIntSym2, ¬ T.IsPosDef → A T = 0) ∧
    (∀ (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2),
      A (T.congrGL2 U) = A T) ∧
    (∀ T : HalfIntSym2, T.IsPosDef →
      A T = ∑ d ∈ Nat.divisors T.content,
        (d : ℂ) ^ (k - 1) * A ⟨(T.n * T.m) / ((d : ℤ) ^ 2), T.r / (d : ℤ), 1⟩)

/-- The index-$m$ Fourier–Jacobi coefficient slice $c_m(A)(n, r) = A(n, r, m)$ of a genus-two
Fourier coefficient function $A$ (`\label{def:maass-spezialschar}`). -/
def fourierJacobiCoeff (A : HalfIntSym2 → ℂ) (m : ℕ) (n : ℕ) (r : ℤ) : ℂ :=
  A ⟨(n : ℤ), r, (m : ℤ)⟩

@[simp]
theorem maassLiftCoeff_of_not_isPosDef (k : ℤ) (c : ℕ → ℤ → ℂ) {T : HalfIntSym2}
    (hT : ¬ HalfIntSym2.IsPosDef T) : maassLiftCoeff k c T = 0 := by
  simp [maassLiftCoeff, hT]

private lemma maassLiftCoeff_of_isPosDef (k : ℤ) (c : ℕ → ℤ → ℂ) {T : HalfIntSym2}
    (hT : HalfIntSym2.IsPosDef T) :
    maassLiftCoeff k c T =
      ∑ d ∈ Nat.divisors T.content,
        (d : ℂ) ^ (k - 1) * c (Int.toNat ((T.n * T.m) / ((d : ℤ) ^ 2))) (T.r / (d : ℤ)) := by
  simp [maassLiftCoeff, hT]

@[simp]
theorem maassLiftCoeff_zero_coeff (k : ℤ) : maassLiftCoeff k 0 = 0 := by
  funext T
  by_cases hT : T.IsPosDef
  · simp [maassLiftCoeff, hT]
  · simp [maassLiftCoeff, hT]

theorem maassLiftCoeff_add (k : ℤ) (c₁ c₂ : ℕ → ℤ → ℂ) :
    maassLiftCoeff k (c₁ + c₂) = maassLiftCoeff k c₁ + maassLiftCoeff k c₂ := by
  funext T
  by_cases hT : T.IsPosDef
  · simp [maassLiftCoeff, hT, mul_add, Finset.sum_add_distrib]
  · simp [maassLiftCoeff, hT]

theorem maassLiftCoeff_smul (k : ℤ) (α : ℂ) (c : ℕ → ℤ → ℂ) :
    maassLiftCoeff k (α • c) = α • maassLiftCoeff k c := by
  funext T
  by_cases hT : T.IsPosDef
  · simp only [maassLiftCoeff, hT, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  · simp [maassLiftCoeff, hT]

/-- Exact index-one slice identity: for any $c$ satisfying cusp vanishing
($4 n \le r^2 \implies c(n, r) = 0$), the Maass lift restricts on $m = 1$ to
$\mathcal{M}_k(c)(n, r, 1) = c(n, r)$ (`\label{thm:maass-lift-spezialschar}`). -/
theorem maassLiftCoeff_index_one (k : ℤ) {c : ℕ → ℤ → ℂ}
    (hcusp : ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) ≤ r ^ 2 → c n r = 0) (n : ℕ) (r : ℤ) :
    maassLiftCoeff k c ⟨(n : ℤ), r, 1⟩ = c n r := by
  by_cases hpos : (⟨(n : ℤ), r, 1⟩ : HalfIntSym2).IsPosDef
  · simp [maassLiftCoeff, hpos, HalfIntSym2.content_index_one, Nat.divisors_one]
  · rw [HalfIntSym2.isPosDef_index_one_iff, not_lt] at hpos
    rw [maassLiftCoeff_of_not_isPosDef k c]
    · exact (hcusp n r hpos).symm
    · rw [HalfIntSym2.isPosDef_index_one_iff, not_lt]
      exact hpos

/-- Scaled discriminant identity for each divisor $d \mid \mathrm{cont}(T)$ of a positive definite
matrix $T$: $d^2 (4 \cdot \mathrm{toNat}(n m / d^2) - (r / d)^2) = \Delta(T)$. -/
private lemma sq_mul_reduced_disc_eq_disc {T : HalfIntSym2} (hT : T.IsPosDef) {d : ℕ}
    (hd : d ∈ Nat.divisors T.content) :
    ((d : ℤ) ^ 2) *
        (4 * (Int.toNat ((T.n * T.m) / ((d : ℤ) ^ 2)) : ℤ) - (T.r / (d : ℤ)) ^ 2) =
      T.disc := by
  have hd_dvd_cont : d ∣ T.content := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_cont hT.content_pos
  have hdz_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hdz_ne
  have hdz_cont : (d : ℤ) ∣ (T.content : ℤ) := Int.ofNat_dvd.mpr hd_dvd_cont
  obtain ⟨n₁, hn₁⟩ := dvd_trans hdz_cont (HalfIntSym2.content_dvd_n T)
  obtain ⟨r₁, hr₁⟩ := dvd_trans hdz_cont (HalfIntSym2.content_dvd_r T)
  obtain ⟨m₁, hm₁⟩ := dvd_trans hdz_cont (HalfIntSym2.content_dvd_m T)
  have hnm_eq : (T.n * T.m) / ((d : ℤ) ^ 2) = n₁ * m₁ := by
    have hmul : T.n * T.m = ((d : ℤ) ^ 2) * (n₁ * m₁) := by
      rw [hn₁, hm₁]
      ring
    rw [hmul, Int.mul_ediv_cancel_left _ hd2_ne]
  have hnm_nonneg : 0 ≤ (T.n * T.m) / ((d : ℤ) ^ 2) :=
    Int.ediv_nonneg (mul_nonneg hT.1.le hT.2.1.le) (sq_nonneg _)
  have htoNat : (Int.toNat ((T.n * T.m) / ((d : ℤ) ^ 2)) : ℤ) = n₁ * m₁ := by
    rw [Int.toNat_of_nonneg hnm_nonneg, hnm_eq]
  have hr_eq : T.r / (d : ℤ) = r₁ := by
    rw [hr₁, Int.mul_ediv_cancel_left _ hdz_ne]
  rw [htoNat, hr_eq]
  dsimp [HalfIntSym2.disc]
  rw [hn₁, hr₁, hm₁]
  ring

/-- Unconditional $\mathrm{GL}_2(\mathbb{Z})$-congruence invariance of the Maass lift for any
index-one cusp Fourier coefficient system (`\label{thm:maass-lift-spezialschar}`). -/
theorem maassLiftCoeff_congrGL2 (k : ℤ) {c : ℕ → ℤ → ℂ} (hc : IsIndexOneCuspCoeff c)
    (U : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    maassLiftCoeff k c (T.congrGL2 U) = maassLiftCoeff k c T := by
  by_cases hT : T.IsPosDef
  · have hTU : (T.congrGL2 U).IsPosDef := (HalfIntSym2.isPosDef_congrGL2_iff U T).mpr hT
    rw [maassLiftCoeff_of_isPosDef k c hTU, maassLiftCoeff_of_isPosDef k c hT,
      HalfIntSym2.content_congrGL2]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    congr 1
    have hdU : d ∈ Nat.divisors (T.congrGL2 U).content := by
      rwa [HalfIntSym2.content_congrGL2]
    have h1 := sq_mul_reduced_disc_eq_disc hTU hdU
    have h2 := sq_mul_reduced_disc_eq_disc hT hd
    rw [HalfIntSym2.disc_congrGL2] at h1
    have hd_pos : 0 < d :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hT.content_pos
    have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hdisc_eq := mul_left_cancel₀ hd2_ne (h1.trans h2.symm)
    exact hc.2 _ _ _ _ hdisc_eq
  · have hTU : ¬ (T.congrGL2 U).IsPosDef := by
      rwa [HalfIntSym2.isPosDef_congrGL2_iff]
    simp [maassLiftCoeff, hT, hTU]

/-- Every index-one cusp Fourier coefficient system lifts under `maassLiftCoeff k` into the
weight-$k$ Maass Spezialschar (`\label{thm:maass-lift-spezialschar}`). -/
theorem isMaassSpezialschar_maassLiftCoeff (k : ℤ) {c : ℕ → ℤ → ℂ}
    (hc : IsIndexOneCuspCoeff c) : IsMaassSpezialschar k (maassLiftCoeff k c) := by
  refine ⟨fun T hT ↦ maassLiftCoeff_of_not_isPosDef k c hT,
    fun U T ↦ maassLiftCoeff_congrGL2 k hc U T, fun T hT ↦ ?_⟩
  rw [maassLiftCoeff_of_isPosDef k c hT]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  have hnm_nonneg : 0 ≤ (T.n * T.m) / ((d : ℤ) ^ 2) :=
    Int.ediv_nonneg (mul_nonneg hT.1.le hT.2.1.le) (sq_nonneg _)
  have harg :
      (⟨(T.n * T.m) / ((d : ℤ) ^ 2), T.r / (d : ℤ), 1⟩ : HalfIntSym2) =
        ⟨(Int.toNat ((T.n * T.m) / ((d : ℤ) ^ 2)) : ℤ), T.r / (d : ℤ), 1⟩ := by
    ext
    · exact (Int.toNat_of_nonneg hnm_nonneg).symm
    · rfl
    · rfl
  rw [harg, maassLiftCoeff_index_one k hc.1]

/-! ### Converse Fourier–Jacobi Descent and $\mathbb{C}$-Linear Equivalence -/

/-- Sign-reflection symmetry $c_m(A)(n, -r) = c_m(A)(n, r)$ of every Fourier–Jacobi slice of an
element of the Maass Spezialschar (`\label{thm:maass-spezialschar-equiv}`). -/
theorem fourierJacobiCoeff_neg_r {k : ℤ} {A : HalfIntSym2 → ℂ} (hA : IsMaassSpezialschar k A)
    (m n : ℕ) (r : ℤ) :
    fourierJacobiCoeff A m n (-r) = fourierJacobiCoeff A m n r := by
  dsimp [fourierJacobiCoeff]
  have h := hA.2.1 signFlipGL2 ⟨(n : ℤ), r, (m : ℤ)⟩
  rwa [congrGL2_signFlipGL2] at h

/-- Elliptic translation periodicity of the index-one slice of an element of the Maass Spezialschar
under $L_\lambda \in \mathrm{GL}_2(\mathbb{Z})$ (`\label{thm:maass-spezialschar-equiv}`). -/
theorem fourierJacobiCoeff_one_periodic {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) (n : ℕ) (r lam : ℤ) :
    A ⟨(n : ℤ) + lam * r + lam ^ 2, r + 2 * lam, 1⟩ = fourierJacobiCoeff A 1 n r := by
  dsimp [fourierJacobiCoeff]
  have h := hA.2.1 (lowerShearGL2 lam) ⟨(n : ℤ), r, 1⟩
  rwa [congrGL2_lowerShearGL2_index_one] at h

private lemma exists_shear_of_index_one_disc_eq {n n' : ℕ} {r r' : ℤ}
    (hdisc : 4 * (n : ℤ) - r ^ 2 = 4 * (n' : ℤ) - r' ^ 2) :
    ∃ lam : ℤ, r' = r + 2 * lam ∧ (n' : ℤ) = (n : ℤ) + lam * r + lam ^ 2 := by
  have hpar : r % 2 = r' % 2 := by
    rcases Int.emod_two_eq_zero_or_one r with hr0 | hr1
    · rcases Int.emod_two_eq_zero_or_one r' with hr'0 | hr'1
      · omega
      · exfalso
        obtain ⟨q, hq⟩ : ∃ q : ℤ, r = 2 * q := ⟨r / 2, by omega⟩
        obtain ⟨q', hq'⟩ : ∃ q' : ℤ, r' = 2 * q' + 1 := ⟨r' / 2, by omega⟩
        have h1 : r ^ 2 = 4 * q ^ 2 := by
          rw [hq]
          ring
        have h2 : r' ^ 2 = 4 * (q' ^ 2 + q') + 1 := by
          rw [hq']
          ring
        omega
    · rcases Int.emod_two_eq_zero_or_one r' with hr'0 | hr'1
      · exfalso
        obtain ⟨q, hq⟩ : ∃ q : ℤ, r = 2 * q + 1 := ⟨r / 2, by omega⟩
        obtain ⟨q', hq'⟩ : ∃ q' : ℤ, r' = 2 * q' := ⟨r' / 2, by omega⟩
        have h1 : r ^ 2 = 4 * (q ^ 2 + q) + 1 := by
          rw [hq]
          ring
        have h2 : r' ^ 2 = 4 * q' ^ 2 := by
          rw [hq']
          ring
        omega
      · omega
  obtain ⟨lam, hrlam⟩ : ∃ lam : ℤ, r' = r + 2 * lam := ⟨r' / 2 - r / 2, by omega⟩
  refine ⟨lam, hrlam, ?_⟩
  have hexp : r' ^ 2 = r ^ 2 + 4 * lam * r + 4 * lam ^ 2 := by
    rw [hrlam]
    ring
  linarith

/-- Converse descent: for any $A$ in the Maass Spezialschar, its index-one Fourier–Jacobi slice
$c_1(A)$ satisfies both cusp vanishing and full index-one discriminant invariance
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem isIndexOneCuspCoeff_fourierJacobiCoeff_one {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) : IsIndexOneCuspCoeff (fourierJacobiCoeff A 1) := by
  refine ⟨fun n r hle ↦ ?_, fun n n' r r' hdisc ↦ ?_⟩
  · dsimp [fourierJacobiCoeff]
    apply hA.1
    rw [HalfIntSym2.isPosDef_index_one_iff, not_lt]
    exact hle
  · obtain ⟨lam, hrlam, hnlam⟩ := exists_shear_of_index_one_disc_eq hdisc
    have hper := fourierJacobiCoeff_one_periodic hA n r lam
    dsimp [fourierJacobiCoeff] at hper ⊢
    rw [← hnlam, ← hrlam] at hper
    exact hper.symm

/-- Divisor expansion of the index-$m$ Fourier–Jacobi slice of an element of the Maass Spezialschar
in terms of its index-one slice (`\label{thm:maass-spezialschar-equiv}`). -/
theorem fourierJacobiCoeff_eq_sum_divisors {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) {m n : ℕ} {r : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hdisc : r ^ 2 < 4 * (n : ℤ) * (m : ℤ)) :
    fourierJacobiCoeff A m n r =
      ∑ d ∈ Nat.divisors (Int.gcd (n : ℤ) (Int.gcd r (m : ℤ))),
        (d : ℂ) ^ (k - 1) *
          fourierJacobiCoeff A 1 (Int.toNat (((n : ℤ) * (m : ℤ)) / ((d : ℤ) ^ 2)))
            (r / (d : ℤ)) := by
  have hpos : (⟨(n : ℤ), r, (m : ℤ)⟩ : HalfIntSym2).IsPosDef := by
    dsimp [HalfIntSym2.IsPosDef, HalfIntSym2.disc]
    refine ⟨by omega, by omega, by linarith⟩
  change A ⟨(n : ℤ), r, (m : ℤ)⟩ = _
  rw [hA.2.2 _ hpos]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hnonneg : 0 ≤ ((n : ℤ) * (m : ℤ)) / ((d : ℤ) ^ 2) :=
    Int.ediv_nonneg (by positivity) (sq_nonneg _)
  have hmat :
      (⟨((n : ℤ) * (m : ℤ)) / ((d : ℤ) ^ 2), r / (d : ℤ), 1⟩ : HalfIntSym2) =
        ⟨(Int.toNat (((n : ℤ) * (m : ℤ)) / ((d : ℤ) ^ 2)) : ℤ), r / (d : ℤ), 1⟩ := by
    ext
    · exact (Int.toNat_of_nonneg hnonneg).symm
    · rfl
    · rfl
  rw [hmat]
  rfl

/-- Left inverse law $c_1(\mathcal{M}_k(c)) = c$ for index-one cusp Fourier coefficient systems
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem fourierJacobiCoeff_one_maassLiftCoeff (k : ℤ) {c : ℕ → ℤ → ℂ}
    (hc : IsIndexOneCuspCoeff c) :
    fourierJacobiCoeff (maassLiftCoeff k c) 1 = c := by
  funext n r
  exact maassLiftCoeff_index_one k hc.1 n r

/-- Right inverse law $\mathcal{M}_k(c_1(A)) = A$ recovering every element of the Maass
Spezialschar from its index-one Fourier–Jacobi slice (`\label{thm:maass-spezialschar-equiv}`). -/
theorem maassLiftCoeff_fourierJacobiCoeff_one {k : ℤ} {A : HalfIntSym2 → ℂ}
    (hA : IsMaassSpezialschar k A) :
    maassLiftCoeff k (fourierJacobiCoeff A 1) = A := by
  funext T
  by_cases hT : T.IsPosDef
  · rw [maassLiftCoeff_of_isPosDef k _ hT, hA.2.2 T hT]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    dsimp [fourierJacobiCoeff]
    have hnonneg : 0 ≤ (T.n * T.m) / ((d : ℤ) ^ 2) :=
      Int.ediv_nonneg (mul_nonneg hT.1.le hT.2.1.le) (sq_nonneg _)
    congr 1
    ext
    · exact Int.toNat_of_nonneg hnonneg
    · rfl
    · rfl
  · rw [maassLiftCoeff_of_not_isPosDef k _ hT, hA.1 T hT]

/-- The $\mathbb{C}$-linear subspace $\mathcal{C}^{\mathrm{cusp}}_1$ of index-one cusp Fourier
coefficient systems inside $\mathbb{N} \to \mathbb{Z} \to \mathbb{C}$
(`\label{def:maass-spezialschar}`). -/
def indexOneCuspSubmodule : Submodule ℂ (ℕ → ℤ → ℂ) where
  carrier := {c | IsIndexOneCuspCoeff c}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  add_mem' {c₁ c₂} hc₁ hc₂ :=
    ⟨fun n r hle ↦ by simp [hc₁.1 n r hle, hc₂.1 n r hle],
      fun n n' r r' hd ↦ by simp [hc₁.2 n n' r r' hd, hc₂.2 n n' r r' hd]⟩
  smul_mem' α {c} hc :=
    ⟨fun n r hle ↦ by simp [hc.1 n r hle],
      fun n n' r r' hd ↦ by simp [hc.2 n n' r r' hd]⟩

/-- The $\mathbb{C}$-linear subspace $\mathcal{S}_k^{\mathrm{Maass}}$ of the weight-$k$ Maass
Spezialschar inside $\mathcal{S}_2(\tfrac{1}{2}\mathbb{Z}) \to \mathbb{C}$
(`\label{def:maass-spezialschar}`). -/
def maassSpezialscharSubmodule (k : ℤ) : Submodule ℂ (HalfIntSym2 → ℂ) where
  carrier := {A | IsMaassSpezialschar k A}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  add_mem' {A₁ A₂} h₁ h₂ := by
    refine ⟨fun T hT ↦ by simp [h₁.1 T hT, h₂.1 T hT],
      fun U T ↦ by simp [h₁.2.1 U T, h₂.2.1 U T], fun T hT ↦ ?_⟩
    simp only [Pi.add_apply, h₁.2.2 T hT, h₂.2.2 T hT, ← Finset.sum_add_distrib, ← mul_add]
  smul_mem' α {A} hA := by
    refine ⟨fun T hT ↦ by simp [hA.1 T hT],
      fun U T ↦ by simp [hA.2.1 U T], fun T hT ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hA.2.2 T hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring

@[simp]
theorem mem_indexOneCuspSubmodule_iff (c : ℕ → ℤ → ℂ) :
    c ∈ indexOneCuspSubmodule ↔ IsIndexOneCuspCoeff c :=
  Iff.rfl

@[simp]
theorem mem_maassSpezialscharSubmodule_iff (k : ℤ) (A : HalfIntSym2 → ℂ) :
    A ∈ maassSpezialscharSubmodule k ↔ IsMaassSpezialschar k A :=
  Iff.rfl

/-- The explicit $\mathbb{C}$-linear isomorphism $\mathcal{M}_k : \mathcal{C}^{\mathrm{cusp}}_1
\xrightarrow{\sim} \mathcal{S}_k^{\mathrm{Maass}}$ between index-one cusp Fourier coefficient
systems and the weight-$k$ Maass Spezialschar, with inverse given by the index-one Fourier–Jacobi
slice $A \mapsto c_1(A)$ (`\label{thm:maass-spezialschar-equiv}`). -/
def maassSpezialscharLinearEquiv (k : ℤ) :
    indexOneCuspSubmodule ≃ₗ[ℂ] maassSpezialscharSubmodule k where
  toFun c := ⟨maassLiftCoeff k c.1, isMaassSpezialschar_maassLiftCoeff k c.2⟩
  map_add' c₁ c₂ := by
    ext T
    exact congrFun (maassLiftCoeff_add k c₁.1 c₂.1) T
  map_smul' α c := by
    ext T
    exact congrFun (maassLiftCoeff_smul k α c.1) T
  invFun A := ⟨fourierJacobiCoeff A.1 1, isIndexOneCuspCoeff_fourierJacobiCoeff_one A.2⟩
  left_inv c := by
    ext n r
    exact congrFun (congrFun (fourierJacobiCoeff_one_maassLiftCoeff k c.2) n) r
  right_inv A := by
    ext T
    exact congrFun (maassLiftCoeff_fourierJacobiCoeff_one A.2) T

@[simp]
theorem maassSpezialscharLinearEquiv_apply_coe (k : ℤ) (c : indexOneCuspSubmodule) :
    ((maassSpezialscharLinearEquiv k c : maassSpezialscharSubmodule k) : HalfIntSym2 → ℂ) =
      maassLiftCoeff k c.1 :=
  rfl

@[simp]
theorem maassSpezialscharLinearEquiv_symm_apply_coe (k : ℤ) (A : maassSpezialscharSubmodule k) :
    ((maassSpezialscharLinearEquiv k).symm A : ℕ → ℤ → ℂ) = fourierJacobiCoeff A.1 1 :=
  rfl

/-! ### Concrete Discriminant Basis Producers and Sharpness Counterexample -/

/-- The discriminant-$D$ indicator coefficient $\delta_D(n, r)$, equal to $1$ when
$4 n - r^2 = D$ and $0$ otherwise (`\label{def:maass-spezialschar}`). -/
def cuspDeltaCoeff (D : ℕ) (n : ℕ) (r : ℤ) : ℂ :=
  if 4 * (n : ℤ) - r ^ 2 = (D : ℤ) then 1 else 0

/-- For every positive discriminant $D > 0$, $\delta_D$ is an index-one cusp Fourier coefficient
system (`\label{thm:maass-spezialschar-equiv}`). -/
theorem isIndexOneCuspCoeff_cuspDeltaCoeff {D : ℕ} (hD : 0 < D) :
    IsIndexOneCuspCoeff (cuspDeltaCoeff D) := by
  refine ⟨fun n r hle ↦ ?_, fun n n' r r' hdisc ↦ ?_⟩
  · simp only [cuspDeltaCoeff, ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · dsimp [cuspDeltaCoeff]
    rw [hdisc]

/-- Concrete discriminant-$3$ index-one cusp basis producer
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem isIndexOneCuspCoeff_cuspDeltaCoeff_three : IsIndexOneCuspCoeff (cuspDeltaCoeff 3) :=
  isIndexOneCuspCoeff_cuspDeltaCoeff (by decide)

/-- Concrete discriminant-$4$ index-one cusp basis producer
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem isIndexOneCuspCoeff_cuspDeltaCoeff_four : IsIndexOneCuspCoeff (cuspDeltaCoeff 4) :=
  isIndexOneCuspCoeff_cuspDeltaCoeff (by decide)

/-- Membership of $\delta_3$ in `indexOneCuspSubmodule` (`\label{thm:maass-spezialschar-equiv}`). -/
theorem mem_indexOneCuspSubmodule_cuspDelta_three :
    cuspDeltaCoeff 3 ∈ indexOneCuspSubmodule :=
  isIndexOneCuspCoeff_cuspDeltaCoeff_three

/-- Membership of $\delta_4$ in `indexOneCuspSubmodule` (`\label{thm:maass-spezialschar-equiv}`). -/
theorem mem_indexOneCuspSubmodule_cuspDelta_four :
    cuspDeltaCoeff 4 ∈ indexOneCuspSubmodule :=
  isIndexOneCuspCoeff_cuspDeltaCoeff_four

/-- Concrete discriminant-$3$ Maass Spezialschar producer
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem isMaassSpezialschar_cuspDelta_three (k : ℤ) :
    IsMaassSpezialschar k (maassLiftCoeff k (cuspDeltaCoeff 3)) :=
  isMaassSpezialschar_maassLiftCoeff k isIndexOneCuspCoeff_cuspDeltaCoeff_three

/-- Concrete discriminant-$4$ Maass Spezialschar producer
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem isMaassSpezialschar_cuspDelta_four (k : ℤ) :
    IsMaassSpezialschar k (maassLiftCoeff k (cuspDeltaCoeff 4)) :=
  isMaassSpezialschar_maassLiftCoeff k isIndexOneCuspCoeff_cuspDeltaCoeff_four

/-- Membership of $\mathcal{M}_k(\delta_3)$ in `maassSpezialscharSubmodule k`
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem mem_maassSpezialscharSubmodule_cuspDelta_three (k : ℤ) :
    maassLiftCoeff k (cuspDeltaCoeff 3) ∈ maassSpezialscharSubmodule k :=
  isMaassSpezialschar_cuspDelta_three k

/-- Membership of $\mathcal{M}_k(\delta_4)$ in `maassSpezialscharSubmodule k`
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem mem_maassSpezialscharSubmodule_cuspDelta_four (k : ℤ) :
    maassLiftCoeff k (cuspDeltaCoeff 4) ∈ maassSpezialscharSubmodule k :=
  isMaassSpezialschar_cuspDelta_four k

@[simp]
theorem cuspDeltaCoeff_three_eval : cuspDeltaCoeff 3 1 1 = 1 := by
  simp [cuspDeltaCoeff]

@[simp]
theorem cuspDeltaCoeff_four_eval : cuspDeltaCoeff 4 1 0 = 1 := by
  simp [cuspDeltaCoeff]

/-- Exact evaluation $\mathcal{M}_k(\delta_3)(1, 1, 1) = 1$ on the hexagonal matrix
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem maassLiftCoeff_cuspDelta_three_hexagonalForm (k : ℤ) :
    maassLiftCoeff k (cuspDeltaCoeff 3) HalfIntSym2.hexagonalForm = 1 := by
  have h := maassLiftCoeff_index_one k isIndexOneCuspCoeff_cuspDeltaCoeff_three.1 1 1
  simpa [HalfIntSym2.hexagonalForm] using h

/-- Exact evaluation $\mathcal{M}_k(\delta_4)(1, 0, 1) = 1$ on the unit diagonal matrix
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem maassLiftCoeff_cuspDelta_four_unitDiag (k : ℤ) :
    maassLiftCoeff k (cuspDeltaCoeff 4) HalfIntSym2.unitDiag = 1 := by
  have h := maassLiftCoeff_index_one k isIndexOneCuspCoeff_cuspDeltaCoeff_four.1 1 0
  simpa [HalfIntSym2.unitDiag] using h

/-- Nonvanishing of the discriminant-$3$ image under `maassSpezialscharLinearEquiv k`
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem maassSpezialscharLinearEquiv_cuspDelta_three_ne_zero (k : ℤ) :
    maassSpezialscharLinearEquiv k
      ⟨cuspDeltaCoeff 3, isIndexOneCuspCoeff_cuspDeltaCoeff_three⟩ ≠ 0 := by
  intro h0
  have heval := congrFun (congrArg Subtype.val h0) HalfIntSym2.hexagonalForm
  simp [maassLiftCoeff_cuspDelta_three_hexagonalForm] at heval

/-- Nonvanishing of the discriminant-$4$ image under `maassSpezialscharLinearEquiv k`
(`\label{thm:maass-spezialschar-equiv}`). -/
theorem maassSpezialscharLinearEquiv_cuspDelta_four_ne_zero (k : ℤ) :
    maassSpezialscharLinearEquiv k
      ⟨cuspDeltaCoeff 4, isIndexOneCuspCoeff_cuspDeltaCoeff_four⟩ ≠ 0 := by
  intro h0
  have heval := congrFun (congrArg Subtype.val h0) HalfIntSym2.unitDiag
  simp [maassLiftCoeff_cuspDelta_four_unitDiag] at heval

/-- Cusp-supported coefficient function $c_0$ supported at the single pair $(n, r) = (1, 0)$,
satisfying cusp vanishing while violating index-one discriminant invariance at discriminant $4$
(`\label{prop:maass-disc-invariance-sharpness}`). -/
def nonDiscInvCoeff (n : ℕ) (r : ℤ) : ℂ :=
  if n = 1 ∧ r = 0 then 1 else 0

/-- `nonDiscInvCoeff` satisfies strict cusp vanishing $4 n \le r^2 \implies c_0(n, r) = 0$
(`\label{prop:maass-disc-invariance-sharpness}`). -/
theorem nonDiscInvCoeff_cusp_vanishing (n : ℕ) (r : ℤ) (hle : 4 * (n : ℤ) ≤ r ^ 2) :
    nonDiscInvCoeff n r = 0 := by
  simp only [nonDiscInvCoeff, ite_eq_right_iff, one_ne_zero, imp_false]
  rintro ⟨rfl, rfl⟩
  norm_num at hle

/-- `nonDiscInvCoeff` violates `IsIndexOneCuspCoeff` because $c_0(1, 0) = 1 \neq 0 = c_0(2, 2)$
despite $4 \cdot 1 - 0^2 = 4 = 4 \cdot 2 - 2^2$
(`\label{prop:maass-disc-invariance-sharpness}`). -/
theorem not_isIndexOneCuspCoeff_nonDiscInvCoeff : ¬ IsIndexOneCuspCoeff nonDiscInvCoeff := by
  intro hc
  have heq := hc.2 1 2 0 2 (by norm_num)
  simp [nonDiscInvCoeff] at heq

/-- Evaluation $\mathcal{M}_k(c_0)(1, 0, 1) = 1$ on `unitDiag`
(`\label{prop:maass-disc-invariance-sharpness}`). -/
theorem maassLiftCoeff_unitDiag_nonDiscInvCoeff (k : ℤ) :
    maassLiftCoeff k nonDiscInvCoeff HalfIntSym2.unitDiag = 1 := by
  have h := maassLiftCoeff_index_one k nonDiscInvCoeff_cusp_vanishing 1 0
  simpa [HalfIntSym2.unitDiag, nonDiscInvCoeff] using h

/-- Evaluation $\mathcal{M}_k(c_0)((1, 0, 1)[U_1]) = 0$ after unimodular shear by
$U_1 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$
(`\label{prop:maass-disc-invariance-sharpness}`). -/
theorem maassLiftCoeff_upperShearGL2_nonDiscInvCoeff (k : ℤ) :
    maassLiftCoeff k nonDiscInvCoeff (HalfIntSym2.unitDiag.congrGL2 upperShearGL2) = 0 := by
  rw [congrGL2_upperShearGL2_unitDiag]
  have hpos : (⟨1, 2, 2⟩ : HalfIntSym2).IsPosDef := by
    decide
  have hcont : (⟨1, 2, 2⟩ : HalfIntSym2).content = 1 := by
    decide
  simp [maassLiftCoeff, hpos, hcont, Nat.divisors_one, nonDiscInvCoeff]

/-- Sharpness of index-one discriminant invariance: although `nonDiscInvCoeff` satisfies cusp
vanishing, its Maass lift fails $\mathrm{GL}_2(\mathbb{Z})$-congruence invariance for every weight
$k \in \mathbb{Z}$ (`\label{prop:maass-disc-invariance-sharpness}`). -/
theorem maassLiftCoeff_congrGL2_ne_of_nonDiscInvCoeff (k : ℤ) :
    maassLiftCoeff k nonDiscInvCoeff (HalfIntSym2.unitDiag.congrGL2 upperShearGL2) ≠
      maassLiftCoeff k nonDiscInvCoeff HalfIntSym2.unitDiag := by
  rw [maassLiftCoeff_upperShearGL2_nonDiscInvCoeff, maassLiftCoeff_unitDiag_nonDiscInvCoeff]
  exact zero_ne_one

end JacobiForm

end
