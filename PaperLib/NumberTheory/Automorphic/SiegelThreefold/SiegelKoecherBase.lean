/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Sigma
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Half-Integral Binary Matrices, Minkowski Reduction, and the Koecher Principle

Textbook foundations for the lattice $\Lambda_2$ of symmetric $2 \times 2$ half-integral matrices,
its positive-semidefinite and positive-definite cones $\Lambda_2^+ \supset \Lambda_2^{>0}$, the
unimodular $\mathrm{GL}_2(\mathbb{Z})$ congruence action, Minkowski's reduction cone and reduction
algorithm, discrete lattice finiteness theorems (fixed trace, bounded discriminant, and additive
cone decompositions), the genus-$2$ Siegel upper half-space $\mathbb{H}_2$, and both the algebraic
and analytic Koecher principles for weight-$k$ $\mathrm{GL}_2(\mathbb{Z})$-invariant Fourier
expansions, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `KoecherSym2`: symmetric $2 \times 2$ half-integral matrix $\begin{pmatrix} n & r/2 \\
  r/2 & m \end{pmatrix}$ with integer coordinates $(n, r, m)$, matrix realizations
  `KoecherSym2.twoMat` and `KoecherSym2.toMat`, trace `KoecherSym2.trace`, discriminant
  `KoecherSym2.disc`, binary quadratic form `KoecherSym2.quadForm`, and unimodular action
  `KoecherSym2.unimodAct`.
* `KoecherSym2.IsPosSemidef`, `KoecherSym2.IsPosDef`: positive-semidefinite cone $\Lambda_2^+$ and
  positive-definite cone $\Lambda_2^{>0}$.
* `KoecherSym2.IsMinkowskiReduced`: Minkowski reduction cone $0 \le n \le m$, $|r| \le n$.
* `koecherOffDiagRange`, `koecherPosSemidefTraceFinset`, `koecherPosSemidefExactTraceFinset`,
  `koecherDecompFinset`: explicit finite enumerations of bounded-trace and additive-decomposition
  lattice sets in $\Lambda_2^+$.
* `SiegelUpperHalf2`, `koecherTracePair`, `koecherExp`: genus-$2$ Siegel upper half-space
  $\mathbb{H}_2$ and Fourier exponential $e^{2\pi i\,\mathrm{tr}(TZ)}$.

## Main results

* `KoecherSym2.isPosSemidef_iff_quadFormReal_nonneg`,
  `KoecherSym2.isPosSemidef_iff_quadForm_nonneg`,
  `KoecherSym2.isPosDef_iff_quadFormReal_pos`, `KoecherSym2.isPosDef_iff_quadForm_pos`:
  Sylvester positivity equivalences over $\mathbb{R}$ and $\mathbb{Z}$.
* `KoecherSym2.gl2_det_eq_one_or_neg_one`, `KoecherSym2.exists_sl2_minkowskiReduced`:
  determinant dichotomy for $\mathrm{GL}_2(\mathbb{Z})$ and Minkowski reduction for every
  $T \in \Lambda_2^+$.
* `KoecherSym2.exists_sl2_diag_of_isPosSemidef_of_disc_zero`: every singular $T \in \Lambda_2^+$ is
  $\mathrm{SL}_2(\mathbb{Z})$-equivalent to $\mathrm{diag}(d, 0)$ for some $d \in \mathbb{N}$.
* `finite_isPosSemidef_trace_le`, `finite_isPosSemidef_trace_eq`,
  `finite_minkowskiReduced_posDef_disc_eq`: discrete finiteness of fixed-trace and
  fixed-discriminant representatives.
* `exists_sl2_orbit_injective_trace_neg`, `koecher_principle_algebraic`,
  `koecher_principle_of_tendsto_cofinite`, `koecher_principle_analytic`: algebraic and analytic
  Koecher principles showing vanishing of Fourier coefficients at all $T \notin \Lambda_2^+$.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin,
  1983, Ch. I, §§1--4, doi:10.1007/978-3-642-68649-8.
* H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge Studies in Advanced
  Mathematics **20**, Cambridge University Press, 1990, §§1--4, doi:10.1017/CBO9780511619878.
* J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Universitext, Springer, Berlin, 2008, Part 3, §§1--3, doi:10.1007/978-3-540-74119-0.
* M. Koecher, *Zur Theorie der Modulformen $n$-ten Grades. I*, Math. Z. **59** (1954), 399--416,
  doi:10.1007/BF01180269.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped Matrix

/-! ### 1. Symmetric $2 \times 2$ Half-Integral Matrices $\Lambda_2$ -/

section HalfIntegralMatrices

/-- A symmetric $2 \times 2$ half-integral matrix
$T = \begin{pmatrix} n & r/2 \\ r/2 & m \end{pmatrix} \in \Lambda_2$
represented by the integer triple $(n, r, m) \in \mathbb{Z}^3$. -/
@[ext]
structure KoecherSym2 where
  /-- Upper-left diagonal entry $n \in \mathbb{Z}$. -/
  n : ℤ
  /-- Doubled off-diagonal entry $r = 2b \in \mathbb{Z}$. -/
  r : ℤ
  /-- Lower-right diagonal entry $m \in \mathbb{Z}$. -/
  m : ℤ
  deriving DecidableEq

namespace KoecherSym2

instance instZero : Zero KoecherSym2 := ⟨⟨0, 0, 0⟩⟩
instance instInhabited : Inhabited KoecherSym2 := ⟨0⟩
instance instAdd : Add KoecherSym2 := ⟨fun S T ↦ ⟨S.n + T.n, S.r + T.r, S.m + T.m⟩⟩
instance instNeg : Neg KoecherSym2 := ⟨fun T ↦ ⟨-T.n, -T.r, -T.m⟩⟩
instance instSub : Sub KoecherSym2 := ⟨fun S T ↦ ⟨S.n - T.n, S.r - T.r, S.m - T.m⟩⟩
instance instSMulInt : SMul ℤ KoecherSym2 := ⟨fun c T ↦ ⟨c * T.n, c * T.r, c * T.m⟩⟩
instance instSMulNat : SMul ℕ KoecherSym2 :=
  ⟨fun c T ↦ ⟨(c : ℤ) * T.n, (c : ℤ) * T.r, (c : ℤ) * T.m⟩⟩

@[simp] theorem zero_n : (0 : KoecherSym2).n = 0 := by rfl
@[simp] theorem zero_r : (0 : KoecherSym2).r = 0 := by rfl
@[simp] theorem zero_m : (0 : KoecherSym2).m = 0 := by rfl
@[simp] theorem add_n (S T : KoecherSym2) : (S + T).n = S.n + T.n := by rfl
@[simp] theorem add_r (S T : KoecherSym2) : (S + T).r = S.r + T.r := by rfl
@[simp] theorem add_m (S T : KoecherSym2) : (S + T).m = S.m + T.m := by rfl
@[simp] theorem neg_n (T : KoecherSym2) : (-T).n = -T.n := by rfl
@[simp] theorem neg_r (T : KoecherSym2) : (-T).r = -T.r := by rfl
@[simp] theorem neg_m (T : KoecherSym2) : (-T).m = -T.m := by rfl
@[simp] theorem sub_n (S T : KoecherSym2) : (S - T).n = S.n - T.n := by rfl
@[simp] theorem sub_r (S T : KoecherSym2) : (S - T).r = S.r - T.r := by rfl
@[simp] theorem sub_m (S T : KoecherSym2) : (S - T).m = S.m - T.m := by rfl
@[simp] theorem zsmul_n (c : ℤ) (T : KoecherSym2) : (c • T).n = c * T.n := by rfl
@[simp] theorem zsmul_r (c : ℤ) (T : KoecherSym2) : (c • T).r = c * T.r := by rfl
@[simp] theorem zsmul_m (c : ℤ) (T : KoecherSym2) : (c • T).m = c * T.m := by rfl
@[simp] theorem nsmul_n (c : ℕ) (T : KoecherSym2) : (c • T).n = (c : ℤ) * T.n := by rfl
@[simp] theorem nsmul_r (c : ℕ) (T : KoecherSym2) : (c • T).r = (c : ℤ) * T.r := by rfl
@[simp] theorem nsmul_m (c : ℕ) (T : KoecherSym2) : (c • T).m = (c : ℤ) * T.m := by rfl

/-- Additive abelian group structure on the lattice $\Lambda_2$. -/
instance instAddCommGroup : AddCommGroup KoecherSym2 where
  add_assoc a b c := by ext <;> simp only [add_n, add_r, add_m] <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp only [add_n, add_r, add_m] <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp only [sub_n, sub_r, sub_m, add_n, add_r, add_m,
    neg_n, neg_r, neg_m] <;> ring
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by
    ext <;> simp only [nsmul_n, nsmul_r, nsmul_m, add_n, add_r, add_m] <;> push_cast <;> ring
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by
    ext <;> simp only [zsmul_n, zsmul_r, zsmul_m, add_n, add_r, add_m] <;> push_cast <;> ring
  zsmul_neg' n a := by
    ext <;> simp only [zsmul_n, zsmul_r, zsmul_m, neg_n, neg_r, neg_m] <;>
      rw [Int.negSucc_eq] <;> push_cast <;> ring

/-- Diagonal half-integral matrix $\mathrm{diag}(n, m) \in \Lambda_2$. -/
def diag (n m : ℤ) : KoecherSym2 := ⟨n, 0, m⟩

@[simp] theorem diag_n (n m : ℤ) : (diag n m).n = n := by rfl
@[simp] theorem diag_r (n m : ℤ) : (diag n m).r = 0 := by rfl
@[simp] theorem diag_m (n m : ℤ) : (diag n m).m = m := by rfl

/-- Swap of the two diagonal entries: $(n, r, m) \mapsto (m, r, n)$. -/
def swap (T : KoecherSym2) : KoecherSym2 := ⟨T.m, T.r, T.n⟩

@[simp] theorem swap_n (T : KoecherSym2) : T.swap.n = T.m := by rfl
@[simp] theorem swap_r (T : KoecherSym2) : T.swap.r = T.r := by rfl
@[simp] theorem swap_m (T : KoecherSym2) : T.swap.m = T.n := by rfl

/-- Sign flip of the off-diagonal entry: $(n, r, m) \mapsto (n, -r, m)$. -/
def flipOffDiag (T : KoecherSym2) : KoecherSym2 := ⟨T.n, -T.r, T.m⟩

@[simp] theorem flipOffDiag_n (T : KoecherSym2) : T.flipOffDiag.n = T.n := by rfl
@[simp] theorem flipOffDiag_r (T : KoecherSym2) : T.flipOffDiag.r = -T.r := by rfl
@[simp] theorem flipOffDiag_m (T : KoecherSym2) : T.flipOffDiag.m = T.m := by rfl

/-- Trace $\mathrm{tr}(T) = n + m \in \mathbb{Z}$. -/
def trace (T : KoecherSym2) : ℤ := T.n + T.m
theorem trace_eq (T : KoecherSym2) : T.trace = T.n + T.m := by rfl
@[simp] theorem trace_zero : (0 : KoecherSym2).trace = 0 := by rfl
/-- Additivity of the trace on $\Lambda_2$. -/
@[simp] theorem trace_add (S T : KoecherSym2) : (S + T).trace = S.trace + T.trace := by
  simp only [trace, add_n, add_m]; ring
/-- Trace invariance under `swap`. -/
@[simp] theorem trace_swap (T : KoecherSym2) : T.swap.trace = T.trace := by
  simp only [trace, swap_n, swap_m]; ring
/-- Scaled determinant (positive binary discriminant) $4\det(T) = 4nm - r^2 \in \mathbb{Z}$. -/
def disc (T : KoecherSym2) : ℤ := 4 * T.n * T.m - T.r ^ 2
theorem disc_eq (T : KoecherSym2) : T.disc = 4 * T.n * T.m - T.r ^ 2 := by rfl
@[simp] theorem disc_zero : (0 : KoecherSym2).disc = 0 := by rfl
/-- Discriminant invariance under `swap`. -/
@[simp] theorem disc_swap (T : KoecherSym2) : T.swap.disc = T.disc := by
  simp only [disc, swap_n, swap_r, swap_m]; ring
/-- Discriminant invariance under `flipOffDiag`. -/
@[simp] theorem disc_flipOffDiag (T : KoecherSym2) : T.flipOffDiag.disc = T.disc := by
  simp only [disc, flipOffDiag_n, flipOffDiag_r, flipOffDiag_m]; ring
/-- Discriminant of a diagonal matrix $\mathrm{diag}(n, m)$ equals $4nm$. -/
@[simp] theorem disc_diag (n m : ℤ) : (diag n m).disc = 4 * n * m := by
  simp [disc, diag]

/-- Content $\gcd(n, r, m) \in \mathbb{N}$ of a half-integral matrix $T \in \Lambda_2$. -/
def content (T : KoecherSym2) : ℕ := Int.gcd T.n (Int.gcd T.r T.m)

/-- Doubled integral symmetric matrix $2T = \begin{pmatrix} 2n & r \\ r & 2m \end{pmatrix}$. -/
def twoMat (T : KoecherSym2) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 * T.n
    else if i = 1 ∧ j = 1 then 2 * T.m
    else T.r

/-- Symmetry of the doubled matrix $(2T)^T = 2T$. -/
theorem twoMat_transpose (T : KoecherSym2) : T.twoMatᵀ = T.twoMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoMat]

/-- Determinant of the doubled matrix $\det(2T) = \mathrm{disc}(T) = 4nm - r^2$. -/
theorem det_twoMat (T : KoecherSym2) : T.twoMat.det = T.disc := by
  rw [Matrix.det_fin_two]
  simp only [twoMat, Matrix.of_apply, disc]
  norm_num
  ring

/-- Realization of $T \in \Lambda_2$ as a symmetric $2 \times 2$ matrix over any field $K$:
$\begin{pmatrix} n & r/2 \\ r/2 & m \end{pmatrix}$. -/
def toMat (T : KoecherSym2) (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (T.n : K)
    else if i = 1 ∧ j = 1 then (T.m : K)
    else (T.r : K) / 2
/-- Symmetry of `toMat`: $T^T = T$ over any field $K$. -/
theorem toMat_transpose (T : KoecherSym2) (K : Type*) [Field K] :
    (T.toMat K)ᵀ = T.toMat K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat]
/-- Compatibility $2 \cdot \mathrm{toMat}_K(T) = \mathrm{twoMat}(T)$ over $K$. -/
theorem two_smul_toMat (T : KoecherSym2) (K : Type*) [Field K] [CharZero K] :
    (2 : K) • T.toMat K = T.twoMat.map (Int.cast : ℤ → K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, twoMat] <;> ring
/-- Injectivity of the matrix embedding `toMat` into $M_2(K)$. -/
theorem toMat_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (fun T : KoecherSym2 ↦ T.toMat K) := by
  intro S T h
  have h00 : (S.n : K) = (T.n : K) := by simpa [toMat] using congrFun (congrFun h 0) 0
  have h11 : (S.m : K) = (T.m : K) := by simpa [toMat] using congrFun (congrFun h 1) 1
  have h01 : (S.r : K) / 2 = (T.r : K) / 2 := by simpa [toMat] using congrFun (congrFun h 0) 1
  have hr : (S.r : K) = (T.r : K) := (div_left_inj₀ (two_ne_zero : (2 : K) ≠ 0)).mp h01
  exact KoecherSym2.ext (Int.cast_injective h00) (Int.cast_injective hr) (Int.cast_injective h11)
/-- Matrix trace equals `KoecherSym2.trace`. -/
theorem trace_toMat (T : KoecherSym2) (K : Type*) [Field K] :
    (T.toMat K).trace = (T.trace : K) := by
  simp [Matrix.trace, Fin.sum_univ_two, toMat, trace]
/-- Matrix determinant equals $\mathrm{disc}(T)/4$. -/
theorem det_toMat (T : KoecherSym2) (K : Type*) [Field K] [CharZero K] :
    (T.toMat K).det = (T.disc : K) / 4 := by
  rw [Matrix.det_fin_two]
  simp only [toMat, Matrix.of_apply, disc]
  norm_num
  ring
/-- Trace pairing $\mathrm{tr}(T Z) = n \tau_1 + r z + m \tau_2$ with any symmetric $2 \times 2$
matrix $Z = \begin{pmatrix} \tau_1 & z \\ z & \tau_2 \end{pmatrix}$ over $K$. -/
theorem trace_toMat_mul_sym (T : KoecherSym2) (K : Type*) [Field K] [CharZero K]
    (τ₁ z τ₂ : K) :
    (T.toMat K * Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then τ₁ else if i = 1 ∧ j = 1 then τ₂ else z).trace =
      (T.n : K) * τ₁ + (T.r : K) * z + (T.m : K) * τ₂ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, toMat, Matrix.of_apply]
  norm_num
  ring
/-- Integral binary quadratic form $Q_T(x, y) = n x^2 + r x y + m y^2$. -/
def quadForm (T : KoecherSym2) (x y : ℤ) : ℤ :=
  T.n * x ^ 2 + T.r * x * y + T.m * y ^ 2
theorem quadForm_eq (T : KoecherSym2) (x y : ℤ) :
    T.quadForm x y = T.n * x ^ 2 + T.r * x * y + T.m * y ^ 2 := by rfl

/-- Real binary quadratic form $Q_T(x, y) = n x^2 + r x y + m y^2$ on $\mathbb{R}^2$. -/
def quadFormReal (T : KoecherSym2) (x y : ℝ) : ℝ :=
  (T.n : ℝ) * x ^ 2 + (T.r : ℝ) * x * y + (T.m : ℝ) * y ^ 2

/-- Compatibility between `quadForm` and `quadFormReal`. -/
@[norm_cast]
theorem coe_quadForm (T : KoecherSym2) (x y : ℤ) :
    (T.quadForm x y : ℝ) = T.quadFormReal (x : ℝ) (y : ℝ) := by
  simp only [quadForm, quadFormReal]; push_cast; ring

/-- Quadratic form evaluation matches the matrix bilinear pairing $v^T T v$. -/
theorem quadFormReal_eq_dotProduct_mulVec (T : KoecherSym2) (v : Fin 2 → ℝ) :
    T.quadFormReal (v 0) (v 1) = dotProduct v ((T.toMat ℝ).mulVec v) := by
  simp only [quadFormReal, dotProduct, Matrix.mulVec, Fin.sum_univ_two, toMat, Matrix.of_apply]
  norm_num
  ring

/-- Completing-the-square identity $4 n Q_T(x, y) = (2 n x + r y)^2 + \mathrm{disc}(T)\, y^2$. -/
theorem four_mul_n_mul_quadForm (T : KoecherSym2) (x y : ℤ) :
    4 * T.n * T.quadForm x y = (2 * T.n * x + T.r * y) ^ 2 + T.disc * y ^ 2 := by
  simp only [quadForm, disc]; ring

/-- Real completing-the-square identity
$4 n Q_T(x, y) = (2 n x + r y)^2 + \mathrm{disc}(T)\, y^2$. -/
theorem four_mul_n_mul_quadFormReal (T : KoecherSym2) (x y : ℝ) :
    4 * (T.n : ℝ) * T.quadFormReal x y =
      (2 * (T.n : ℝ) * x + (T.r : ℝ) * y) ^ 2 + (T.disc : ℝ) * y ^ 2 := by
  simp only [quadFormReal, disc]; push_cast; ring

/-- Scaling homogeneity of `quadForm`: $Q_T(c x, c y) = c^2 Q_T(x, y)$. -/
theorem quadForm_scale (T : KoecherSym2) (c x y : ℤ) :
    T.quadForm (c * x) (c * y) = c ^ 2 * T.quadForm x y := by
  simp only [quadForm]; ring

end KoecherSym2

end HalfIntegralMatrices

/-! ### 2. Positive-Semidefinite Cone $\Lambda_2^+$ and Positive-Definite Cone $\Lambda_2^{>0}$ -/

section PositivityCones

namespace KoecherSym2

/-- Positive-semidefinite cone $\Lambda_2^+$: $n \ge 0$, $m \ge 0$, and $4nm - r^2 \ge 0$. -/
def IsPosSemidef (T : KoecherSym2) : Prop :=
  0 ≤ T.n ∧ 0 ≤ T.m ∧ 0 ≤ T.disc
theorem isPosSemidef_iff (T : KoecherSym2) :
    T.IsPosSemidef ↔ 0 ≤ T.n ∧ 0 ≤ T.m ∧ 0 ≤ T.disc := by rfl
instance instDecidablePredIsPosSemidef : DecidablePred IsPosSemidef := fun T ↦
  inferInstanceAs (Decidable (0 ≤ T.n ∧ 0 ≤ T.m ∧ 0 ≤ T.disc))
/-- Positive-definite cone $\Lambda_2^{>0}$: $n > 0$ and $4nm - r^2 > 0$. -/
def IsPosDef (T : KoecherSym2) : Prop :=
  0 < T.n ∧ 0 < T.disc
theorem isPosDef_iff (T : KoecherSym2) : T.IsPosDef ↔ 0 < T.n ∧ 0 < T.disc := by rfl
instance instDecidablePredIsPosDef : DecidablePred IsPosDef := fun T ↦
  inferInstanceAs (Decidable (0 < T.n ∧ 0 < T.disc))

/-- Every positive-definite matrix has strictly positive lower-right diagonal entry $m > 0$. -/
theorem IsPosDef.m_pos {T : KoecherSym2} (hT : T.IsPosDef) : 0 < T.m := by
  rcases hT with ⟨hn, hdisc⟩
  have h4nm : 0 < 4 * T.n * T.m := by
    have : 0 < 4 * T.n * T.m - T.r ^ 2 := hdisc
    nlinarith [sq_nonneg T.r]
  nlinarith

/-- Every positive-definite matrix is positive-semidefinite. -/
theorem IsPosDef.isPosSemidef {T : KoecherSym2} (hT : T.IsPosDef) : T.IsPosSemidef :=
  ⟨le_of_lt hT.1, le_of_lt hT.m_pos, le_of_lt hT.2⟩

/-- Positive-definite matrices are nonzero. -/
theorem IsPosDef.ne_zero {T : KoecherSym2} (hT : T.IsPosDef) : T ≠ 0 := by
  intro h; have : (0 : ℤ) < 0 := by simpa [h] using hT.1
  exact lt_irrefl 0 this

/-- Off-diagonal square bound $r^2 \le 4nm$ on $\Lambda_2^+$. -/
theorem IsPosSemidef.r_sq_le {T : KoecherSym2} (hT : T.IsPosSemidef) :
    T.r ^ 2 ≤ 4 * T.n * T.m := by
  have : 0 ≤ 4 * T.n * T.m - T.r ^ 2 := hT.2.2; linarith

/-- If $T \in \Lambda_2^+$ has $n = 0$, then $r = 0$. -/
theorem IsPosSemidef.r_eq_zero_of_n_eq_zero {T : KoecherSym2} (hT : T.IsPosSemidef)
    (hn : T.n = 0) : T.r = 0 := by
  have hr : T.r ^ 2 ≤ 0 := by simpa [hn] using hT.r_sq_le
  nlinarith

/-- If $T \in \Lambda_2^+$ has $m = 0$, then $r = 0$. -/
theorem IsPosSemidef.r_eq_zero_of_m_eq_zero {T : KoecherSym2} (hT : T.IsPosSemidef)
    (hm : T.m = 0) : T.r = 0 := by
  have hr : T.r ^ 2 ≤ 0 := by simpa [hm] using hT.r_sq_le
  nlinarith

/-- Trace nonnegativity on $\Lambda_2^+$. -/
theorem IsPosSemidef.trace_nonneg {T : KoecherSym2} (hT : T.IsPosSemidef) : 0 ≤ T.trace := by
  simp only [trace]; linarith [hT.1, hT.2.1]

/-- A positive-semidefinite matrix with trace zero must be zero. -/
theorem IsPosSemidef.eq_zero_of_trace_eq_zero {T : KoecherSym2} (hT : T.IsPosSemidef)
    (htr : T.trace = 0) : T = 0 := by
  have hn : T.n = 0 := by simp only [trace] at htr; linarith [hT.1, hT.2.1]
  have hm : T.m = 0 := by simp only [trace] at htr; linarith [hT.1, hT.2.1]
  exact KoecherSym2.ext hn (hT.r_eq_zero_of_n_eq_zero hn) hm

/-- Zero lies in $\Lambda_2^+$. -/
@[simp] theorem isPosSemidef_zero : (0 : KoecherSym2).IsPosSemidef := by
  simp [IsPosSemidef]

/-- Diagonal criterion for $\Lambda_2^+$. -/
theorem isPosSemidef_diag_iff (n m : ℤ) : (diag n m).IsPosSemidef ↔ 0 ≤ n ∧ 0 ≤ m := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hn, hm⟩ ↦ ⟨hn, hm, ?_⟩⟩
  simp only [disc_diag]; positivity

/-- Diagonal criterion for $\Lambda_2^{>0}$. -/
theorem isPosDef_diag_iff (n m : ℤ) : (diag n m).IsPosDef ↔ 0 < n ∧ 0 < m := by
  refine ⟨fun h ↦ ⟨h.1, h.m_pos⟩, fun ⟨hn, hm⟩ ↦ ⟨hn, ?_⟩⟩
  simp only [disc_diag]; positivity

/-- Sylvester's criterion over $\mathbb{R}$ for $\Lambda_2^+$:
$T \in \Lambda_2^+ \iff \forall x, y \in \mathbb{R},\, Q_T(x, y) \ge 0$. -/
theorem isPosSemidef_iff_quadFormReal_nonneg (T : KoecherSym2) :
    T.IsPosSemidef ↔ ∀ x y : ℝ, 0 ≤ T.quadFormReal x y := by
  constructor
  · intro hT x y
    rcases hT with ⟨hn, hm, hdisc⟩
    by_cases hn0 : T.n = 0
    · have hr : T.r = 0 := IsPosSemidef.r_eq_zero_of_n_eq_zero ⟨hn, hm, hdisc⟩ hn0
      simp only [quadFormReal, hn0, hr, Int.cast_zero, zero_mul, zero_add]
      have hmR : (0 : ℝ) ≤ (T.m : ℝ) := by exact_mod_cast hm
      positivity
    · have hn_pos : (0 : ℝ) < (T.n : ℝ) := by exact_mod_cast lt_of_le_of_ne hn (Ne.symm hn0)
      have hdiscR : (0 : ℝ) ≤ (T.disc : ℝ) := by exact_mod_cast hdisc
      have hsq := T.four_mul_n_mul_quadFormReal x y
      nlinarith [sq_nonneg (2 * (T.n : ℝ) * x + (T.r : ℝ) * y), sq_nonneg y]
  · intro h
    have hnR : (0 : ℝ) ≤ (T.n : ℝ) := by simpa [quadFormReal] using h 1 0
    have hmR : (0 : ℝ) ≤ (T.m : ℝ) := by simpa [quadFormReal] using h 0 1
    have hn : 0 ≤ T.n := by exact_mod_cast hnR
    have hm : 0 ≤ T.m := by exact_mod_cast hmR
    refine ⟨hn, hm, ?_⟩
    by_cases hn0 : T.n = 0
    · by_contra hneg
      have hr0 : T.r ≠ 0 := by intro hr; exact hneg (by simp [disc, hn0, hr])
      have hval := h (-(T.m : ℝ) * (T.r : ℝ) - (T.r : ℝ)) 1
      have hcalc : T.quadFormReal (-(T.m : ℝ) * (T.r : ℝ) - (T.r : ℝ)) 1 =
          -((T.r : ℝ) ^ 2) * ((T.m : ℝ) + 1) + (T.m : ℝ) := by
        simp only [quadFormReal, hn0, Int.cast_zero, zero_mul, zero_add]; ring
      have hr1 : (1 : ℤ) ≤ |T.r| := Int.one_le_abs hr0
      have hr_sqZ : (1 : ℤ) ≤ T.r ^ 2 := by nlinarith [sq_abs T.r]
      have hr_sq : (1 : ℝ) ≤ (T.r : ℝ) ^ 2 := by exact_mod_cast hr_sqZ
      nlinarith
    · have hn_pos : (0 : ℝ) < (T.n : ℝ) := by exact_mod_cast lt_of_le_of_ne hn (Ne.symm hn0)
      have hval := h (-(T.r : ℝ)) (2 * (T.n : ℝ))
      have hsq := T.four_mul_n_mul_quadFormReal (-(T.r : ℝ)) (2 * (T.n : ℝ))
      have hzero : 2 * (T.n : ℝ) * (-(T.r : ℝ)) + (T.r : ℝ) * (2 * (T.n : ℝ)) = 0 := by ring
      rw [hzero] at hsq
      have hdiscR : (0 : ℝ) ≤ (T.disc : ℝ) := by nlinarith [sq_pos_of_pos hn_pos]
      exact_mod_cast hdiscR

/-- Sylvester's criterion over $\mathbb{Z}$ for $\Lambda_2^+$:
$T \in \Lambda_2^+ \iff \forall x, y \in \mathbb{Z},\, Q_T(x, y) \ge 0$. -/
theorem isPosSemidef_iff_quadForm_nonneg (T : KoecherSym2) :
    T.IsPosSemidef ↔ ∀ x y : ℤ, 0 ≤ T.quadForm x y := by
  constructor
  · intro hT x y
    have hR := (T.isPosSemidef_iff_quadFormReal_nonneg.mp hT) (x : ℝ) (y : ℝ)
    rw [← T.coe_quadForm x y] at hR
    exact_mod_cast hR
  · intro h
    have hn : 0 ≤ T.n := by simpa [quadForm] using h 1 0
    have hm : 0 ≤ T.m := by simpa [quadForm] using h 0 1
    refine ⟨hn, hm, ?_⟩
    by_cases hn0 : T.n = 0
    · by_contra hneg
      have hr0 : T.r ≠ 0 := by intro hr; exact hneg (by simp [disc, hn0, hr])
      have hval := h (-(T.m + 1) * T.r) 1
      have hcalc : T.quadForm (-(T.m + 1) * T.r) 1 = -(T.m + 1) * T.r ^ 2 + T.m := by
        simp only [quadForm, hn0, zero_mul, zero_add]; ring
      have hr1 : (1 : ℤ) ≤ |T.r| := Int.one_le_abs hr0
      have hr_sq : 1 ≤ T.r ^ 2 := by nlinarith [sq_abs T.r]
      nlinarith
    · have hn_pos : 0 < T.n := lt_of_le_of_ne hn (Ne.symm hn0)
      have hval := h (-T.r) (2 * T.n)
      have hsq := T.four_mul_n_mul_quadForm (-T.r) (2 * T.n)
      have hzero : 2 * T.n * (-T.r) + T.r * (2 * T.n) = 0 := by ring
      rw [hzero] at hsq
      nlinarith

/-- Sylvester's criterion over $\mathbb{R}$ for $\Lambda_2^{>0}$. -/
theorem isPosDef_iff_quadFormReal_pos (T : KoecherSym2) :
    T.IsPosDef ↔ ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < T.quadFormReal x y := by
  constructor
  · intro hT x y hxy
    rcases hT with ⟨hn, hdisc⟩
    have hnR : (0 : ℝ) < (T.n : ℝ) := by exact_mod_cast hn
    have hdiscR : (0 : ℝ) < (T.disc : ℝ) := by exact_mod_cast hdisc
    have hsq := T.four_mul_n_mul_quadFormReal x y
    rcases hxy with hx | hy
    · by_cases hy0 : y = 0
      · subst hy0
        simp only [quadFormReal, zero_pow two_ne_zero, mul_zero, add_zero]
        exact mul_pos hnR (sq_pos_of_ne_zero hx)
      · nlinarith [sq_nonneg (2 * (T.n : ℝ) * x + (T.r : ℝ) * y), sq_pos_of_ne_zero hy0]
    · nlinarith [sq_nonneg (2 * (T.n : ℝ) * x + (T.r : ℝ) * y), sq_pos_of_ne_zero hy]
  · intro h
    have hnR : (0 : ℝ) < (T.n : ℝ) := by simpa [quadFormReal] using h 1 0 (Or.inl one_ne_zero)
    have hn : 0 < T.n := by exact_mod_cast hnR
    refine ⟨hn, ?_⟩
    have hval := h (-(T.r : ℝ)) (2 * (T.n : ℝ)) (Or.inr (by positivity))
    have hsq := T.four_mul_n_mul_quadFormReal (-(T.r : ℝ)) (2 * (T.n : ℝ))
    have hzero : 2 * (T.n : ℝ) * (-(T.r : ℝ)) + (T.r : ℝ) * (2 * (T.n : ℝ)) = 0 := by ring
    rw [hzero] at hsq
    have hdiscR : (0 : ℝ) < (T.disc : ℝ) := by nlinarith [sq_pos_of_pos hnR]
    exact_mod_cast hdiscR

/-- Sylvester's criterion over $\mathbb{Z}$ for $\Lambda_2^{>0}$. -/
theorem isPosDef_iff_quadForm_pos (T : KoecherSym2) :
    T.IsPosDef ↔ ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < T.quadForm x y := by
  constructor
  · intro hT x y hxy
    have hxyR : (x : ℝ) ≠ 0 ∨ (y : ℝ) ≠ 0 := hxy.imp Int.cast_ne_zero.mpr Int.cast_ne_zero.mpr
    have hR := (T.isPosDef_iff_quadFormReal_pos.mp hT) (x : ℝ) (y : ℝ) hxyR
    rw [← T.coe_quadForm x y] at hR
    exact_mod_cast hR
  · intro h
    have hn : 0 < T.n := by simpa [quadForm] using h 1 0 (Or.inl one_ne_zero)
    refine ⟨hn, ?_⟩
    have hval := h (-T.r) (2 * T.n) (Or.inr (by omega))
    have hsq := T.four_mul_n_mul_quadForm (-T.r) (2 * T.n)
    have hzero : 2 * T.n * (-T.r) + T.r * (2 * T.n) = 0 := by ring
    rw [hzero] at hsq
    nlinarith

/-- Additive cone closure of $\Lambda_2^+$. -/
theorem IsPosSemidef.add {S T : KoecherSym2} (hS : S.IsPosSemidef) (hT : T.IsPosSemidef) :
    (S + T).IsPosSemidef := by
  rw [isPosSemidef_iff_quadForm_nonneg] at hS hT ⊢
  intro x y
  have hq : (S + T).quadForm x y = S.quadForm x y + T.quadForm x y := by
    simp only [quadForm, add_n, add_r, add_m]; ring
  rw [hq]
  exact add_nonneg (hS x y) (hT x y)

/-- Natural-number scaling closure of $\Lambda_2^+$. -/
theorem IsPosSemidef.nsmul {T : KoecherSym2} (hT : T.IsPosSemidef) (c : ℕ) :
    (c • T).IsPosSemidef := by
  rw [isPosSemidef_iff_quadForm_nonneg] at hT ⊢
  intro x y
  have hq : (c • T).quadForm x y = (c : ℤ) * T.quadForm x y := by
    simp only [quadForm, nsmul_n, nsmul_r, nsmul_m]; ring
  rw [hq]
  exact mul_nonneg (Int.natCast_nonneg c) (hT x y)

/-- Sum of a positive-definite and a positive-semidefinite matrix is positive-definite. -/
theorem IsPosDef.add_isPosSemidef {S T : KoecherSym2} (hS : S.IsPosDef) (hT : T.IsPosSemidef) :
    (S + T).IsPosDef := by
  rw [isPosDef_iff_quadForm_pos] at hS ⊢
  rw [isPosSemidef_iff_quadForm_nonneg] at hT
  intro x y hxy
  have hq : (S + T).quadForm x y = S.quadForm x y + T.quadForm x y := by
    simp only [quadForm, add_n, add_r, add_m]; ring
  rw [hq]
  linarith [hS x y hxy, hT x y]

/-- `swap` preserves $\Lambda_2^+$. -/
theorem isPosSemidef_swap_iff (T : KoecherSym2) : T.swap.IsPosSemidef ↔ T.IsPosSemidef := by
  simp only [IsPosSemidef, swap_n, swap_m, disc_swap]; tauto

/-- `flipOffDiag` preserves $\Lambda_2^+$. -/
theorem isPosSemidef_flipOffDiag_iff (T : KoecherSym2) :
    T.flipOffDiag.IsPosSemidef ↔ T.IsPosSemidef := by
  simp only [IsPosSemidef, flipOffDiag_n, flipOffDiag_m, disc_flipOffDiag]

/-- Rank trichotomy on $\Lambda_2^+$: zero (rank $0$), singular nonzero (rank $1$), or
positive-definite (rank $2$). -/
theorem IsPosSemidef.rank_trichotomy {T : KoecherSym2} (hT : T.IsPosSemidef) :
    T = 0 ∨ (T ≠ 0 ∧ T.disc = 0) ∨ T.IsPosDef := by
  by_cases h0 : T = 0
  · exact Or.inl h0
  · by_cases hd : T.disc = 0
    · exact Or.inr (Or.inl ⟨h0, hd⟩)
    · refine Or.inr (Or.inr ⟨?_, lt_of_le_of_ne hT.2.2 (Ne.symm hd)⟩)
      by_contra hn_le
      have hn0 : T.n = 0 := le_antisymm (not_lt.mp hn_le) hT.1
      exact hd (by simp [disc, hn0, hT.r_eq_zero_of_n_eq_zero hn0])

/-- A matrix in $\Lambda_2^+$ is positive-definite if and only if its discriminant is positive. -/
theorem isPosDef_iff_isPosSemidef_and_disc_pos (T : KoecherSym2) :
    T.IsPosDef ↔ T.IsPosSemidef ∧ 0 < T.disc := by
  refine ⟨fun h ↦ ⟨h.isPosSemidef, h.2⟩, fun ⟨hpsd, hd⟩ ↦ ?_⟩
  rcases hpsd.rank_trichotomy with h0 | ⟨_, hd0⟩ | hpd
  · exfalso; rw [h0, disc_zero] at hd; exact lt_irrefl 0 hd
  · exfalso; omega
  · exact hpd

end KoecherSym2

end PositivityCones

/-! ### 3. Unimodular $\mathrm{GL}_2(\mathbb{Z})$ Congruence Action on $\Lambda_2$ -/

section UnimodularAction

namespace KoecherSym2

/-- Right congruence action $T[U] = U^T T U$ of $U \in M_2(\mathbb{Z})$ on $\Lambda_2$. -/
def unimodAct (U : Matrix (Fin 2) (Fin 2) ℤ) (T : KoecherSym2) : KoecherSym2 where
  n := T.n * U 0 0 ^ 2 + T.r * U 0 0 * U 1 0 + T.m * U 1 0 ^ 2
  r := 2 * T.n * U 0 0 * U 0 1 + T.r * (U 0 0 * U 1 1 + U 0 1 * U 1 0) +
    2 * T.m * U 1 0 * U 1 1
  m := T.n * U 0 1 ^ 2 + T.r * U 0 1 * U 1 1 + T.m * U 1 1 ^ 2
theorem unimodAct_n (U : Matrix (Fin 2) (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct U).n = T.n * U 0 0 ^ 2 + T.r * U 0 0 * U 1 0 + T.m * U 1 0 ^ 2 := by rfl
theorem unimodAct_r (U : Matrix (Fin 2) (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct U).r = 2 * T.n * U 0 0 * U 0 1 + T.r * (U 0 0 * U 1 1 + U 0 1 * U 1 0) +
      2 * T.m * U 1 0 * U 1 1 := by rfl
theorem unimodAct_m (U : Matrix (Fin 2) (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct U).m = T.n * U 0 1 ^ 2 + T.r * U 0 1 * U 1 1 + T.m * U 1 1 ^ 2 := by rfl
/-- Compatibility of `unimodAct` with the doubled matrix: $(2T[U]) = U^T (2T) U$. -/
theorem twoMat_unimodAct (U : Matrix (Fin 2) (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct U).twoMat = Uᵀ * T.twoMat * U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoMat, unimodAct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Compatibility of `unimodAct` with `toMat` over any characteristic-zero field $K$. -/
theorem toMat_unimodAct (U : Matrix (Fin 2) (Fin 2) ℤ) (T : KoecherSym2)
    (K : Type*) [Field K] [CharZero K] :
    (T.unimodAct U).toMat K =
      (U.map (Int.cast : ℤ → K))ᵀ * T.toMat K * U.map (Int.cast : ℤ → K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, unimodAct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Action of the identity matrix fixes $T$. -/
@[simp] theorem unimodAct_one (T : KoecherSym2) : T.unimodAct 1 = T := by
  ext <;> simp [unimodAct]
/-- Right action associativity: $T[U V] = (T[U])[V]$. -/
theorem unimodAct_mul (U V : Matrix (Fin 2) (Fin 2) ℤ) (T : KoecherSym2) :
    T.unimodAct (U * V) = (T.unimodAct U).unimodAct V := by
  ext <;> simp [unimodAct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Congruence action on zero is zero. -/
@[simp] theorem unimodAct_zero (U : Matrix (Fin 2) (Fin 2) ℤ) :
    (0 : KoecherSym2).unimodAct U = 0 := by ext <;> simp [unimodAct]
/-- Additivity of the congruence action in $T$. -/
theorem unimodAct_add (U : Matrix (Fin 2) (Fin 2) ℤ) (S T : KoecherSym2) :
    (S + T).unimodAct U = S.unimodAct U + T.unimodAct U := by
  ext <;> simp only [unimodAct, add_n, add_r, add_m] <;> ring
/-- Subtractivity of the congruence action in $T$. -/
theorem unimodAct_sub (U : Matrix (Fin 2) (Fin 2) ℤ) (S T : KoecherSym2) :
    (S - T).unimodAct U = S.unimodAct U - T.unimodAct U := by
  ext <;> simp only [unimodAct, sub_n, sub_r, sub_m] <;> ring
/-- Integer scalar compatibility of the congruence action. -/
theorem unimodAct_zsmul (U : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ) (T : KoecherSym2) :
    (c • T).unimodAct U = c • T.unimodAct U := by
  ext <;> simp only [unimodAct, zsmul_n, zsmul_r, zsmul_m] <;> ring
/-- Quadratic form pullback identity $Q_{T[U]}(x, y) = Q_T(U(x, y))$. -/
theorem quadForm_unimodAct (U : Matrix (Fin 2) (Fin 2) ℤ) (T : KoecherSym2) (x y : ℤ) :
    (T.unimodAct U).quadForm x y =
      T.quadForm (U 0 0 * x + U 0 1 * y) (U 1 0 * x + U 1 1 * y) := by
  simp only [quadForm, unimodAct]; ring
/-- Discriminant transformation law $\mathrm{disc}(T[U]) = (\det U)^2\,\mathrm{disc}(T)$. -/
theorem disc_unimodAct (U : Matrix (Fin 2) (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct U).disc = U.det ^ 2 * T.disc := by
  rw [← det_twoMat, twoMat_unimodAct, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_twoMat]; ring
/-- Every matrix in $\mathrm{GL}_2(\mathbb{Z})$ has determinant $\pm 1$. -/
theorem gl2_det_eq_one_or_neg_one (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    g.val.det = 1 ∨ g.val.det = -1 :=
  Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
/-- Every matrix in $\mathrm{GL}_2(\mathbb{Z})$ satisfies $(\det g)^2 = 1$. -/
@[simp] theorem gl2_det_sq (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) : g.val.det ^ 2 = 1 := by
  rcases gl2_det_eq_one_or_neg_one g with h | h <;> simp [h]
/-- Discriminant invariance under $\mathrm{GL}_2(\mathbb{Z})$. -/
@[simp] theorem disc_glAct (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct g.val).disc = T.disc := by rw [disc_unimodAct, gl2_det_sq, one_mul]
/-- Cancellation for the $\mathrm{GL}_2(\mathbb{Z})$ action. -/
theorem unimodAct_gl_inv_cancel (g : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (T : KoecherSym2) : (T.unimodAct g.val).unimodAct g⁻¹.val = T := by
  rw [← unimodAct_mul, Units.mul_inv, unimodAct_one]
/-- Left cancellation for the $\mathrm{GL}_2(\mathbb{Z})$ action. -/
theorem unimodAct_gl_cancel_inv (g : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (T : KoecherSym2) : (T.unimodAct g⁻¹.val).unimodAct g.val = T := by
  rw [← unimodAct_mul, Units.inv_mul, unimodAct_one]

/-- Positive-semidefinite cone invariance under $M_2(\mathbb{Z})$ congruence. -/
theorem IsPosSemidef.unimodAct (U : Matrix (Fin 2) (Fin 2) ℤ) {T : KoecherSym2}
    (hT : T.IsPosSemidef) : (T.unimodAct U).IsPosSemidef := by
  rw [isPosSemidef_iff_quadForm_nonneg] at hT ⊢
  intro x y; rw [quadForm_unimodAct]; exact hT _ _

/-- $\mathrm{GL}_2(\mathbb{Z})$ preserves $\Lambda_2^+$ iff. -/
theorem isPosSemidef_glAct_iff (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct g.val).IsPosSemidef ↔ T.IsPosSemidef := by
  refine ⟨fun h ↦ ?_, IsPosSemidef.unimodAct g.val⟩
  have h' : ((T.unimodAct g.val).unimodAct g⁻¹.val).IsPosSemidef := h.unimodAct g⁻¹.val
  rw [unimodAct_gl_inv_cancel] at h'
  exact h'

/-- $\mathrm{GL}_2(\mathbb{Z})$ preserves $\Lambda_2^{>0}$ iff. -/
theorem isPosDef_glAct_iff (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct g.val).IsPosDef ↔ T.IsPosDef := by
  rw [isPosDef_iff_isPosSemidef_and_disc_pos, isPosDef_iff_isPosSemidef_and_disc_pos,
    isPosSemidef_glAct_iff, disc_glAct]

/-- $\mathrm{SL}_2(\mathbb{Z})$ preserves $\Lambda_2^+$ iff. -/
theorem isPosSemidef_slAct_iff (U : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct U.val).IsPosSemidef ↔ T.IsPosSemidef :=
  isPosSemidef_glAct_iff (Matrix.SpecialLinearGroup.toGL U) T

/-- $\mathrm{SL}_2(\mathbb{Z})$ preserves $\Lambda_2^{>0}$ iff. -/
theorem isPosDef_slAct_iff (U : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct U.val).IsPosDef ↔ T.IsPosDef :=
  isPosDef_glAct_iff (Matrix.SpecialLinearGroup.toGL U) T

/-- Discriminant invariance under $\mathrm{SL}_2(\mathbb{Z})$. -/
@[simp] theorem disc_slAct (U : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : KoecherSym2) :
    (T.unimodAct U.val).disc = T.disc :=
  disc_glAct (Matrix.SpecialLinearGroup.toGL U) T

/-- Upper unipotent shear $T_s = \begin{pmatrix} 1 & s \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$. -/
def upperShear (s : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then s else 0, by
    rw [Matrix.det_fin_two]; simp⟩

/-- Lower unipotent shear $L_s = \begin{pmatrix} 1 & 0 \\ s & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$. -/
def lowerShear (s : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then s else 0, by
    rw [Matrix.det_fin_two]; simp⟩

/-- Symplectic Weyl rotation $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$. -/
def weylSwap : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0, by
    rw [Matrix.det_fin_two]; simp⟩

/-- Diagonal reflection $J_- = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Z})$ of determinant $-1$. -/
def diagReflect : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  ⟨M, M,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]⟩

/-- Determinant of the diagonal reflection equals $-1$. -/
@[simp] theorem det_diagReflect : diagReflect.val.det = -1 := by
  rw [Matrix.det_fin_two]; simp [diagReflect]

/-- Action of the upper shear $T_s$: $(n, r, m) \mapsto (n, r + 2ns, n s^2 + r s + m)$. -/
theorem unimodAct_upperShear (s : ℤ) (T : KoecherSym2) :
    T.unimodAct (upperShear s).val = ⟨T.n, T.r + 2 * T.n * s, T.n * s ^ 2 + T.r * s + T.m⟩ := by
  refine KoecherSym2.ext ?_ ?_ ?_
  · simp [unimodAct, upperShear]
  · simp only [unimodAct, upperShear, Matrix.of_apply]; norm_num; ring
  · simp only [unimodAct, upperShear, Matrix.of_apply]; norm_num

/-- Action of the lower shear $L_s$: $(n, r, m) \mapsto (n + r s + m s^2, r + 2 m s, m)$. -/
theorem unimodAct_lowerShear (s : ℤ) (T : KoecherSym2) :
    T.unimodAct (lowerShear s).val = ⟨T.n + T.r * s + T.m * s ^ 2, T.r + 2 * T.m * s, T.m⟩ := by
  refine KoecherSym2.ext ?_ ?_ ?_
  · simp only [unimodAct, lowerShear, Matrix.of_apply]; norm_num
  · simp only [unimodAct, lowerShear, Matrix.of_apply]; norm_num
  · simp [unimodAct, lowerShear]

/-- Action of the Weyl rotation $S$: $(n, r, m) \mapsto (m, -r, n)$. -/
theorem unimodAct_weylSwap (T : KoecherSym2) :
    T.unimodAct weylSwap.val = ⟨T.m, -T.r, T.n⟩ := by
  ext <;> simp [unimodAct, weylSwap]

/-- Action of the diagonal reflection $J_-$: $(n, r, m) \mapsto (n, -r, m)$. -/
theorem unimodAct_diagReflect (T : KoecherSym2) :
    T.unimodAct diagReflect.val = T.flipOffDiag := by
  ext <;> simp [unimodAct, diagReflect, flipOffDiag]

end KoecherSym2

end UnimodularAction

/-! ### 4. Minkowski Reduction Cone $\mathcal{R}_2$ and Reduction Algorithm -/

section MinkowskiReduction

namespace KoecherSym2

/-- Minkowski reduction cone $\mathcal{R}_2$ for binary half-integral matrices:
$0 \le n \le m$ and $|r| \le n$. -/
def IsMinkowskiReduced (T : KoecherSym2) : Prop :=
  0 ≤ T.n ∧ T.n ≤ T.m ∧ |T.r| ≤ T.n

instance instDecidablePredIsMinkowskiReduced : DecidablePred IsMinkowskiReduced := fun T ↦
  inferInstanceAs (Decidable (0 ≤ T.n ∧ T.n ≤ T.m ∧ |T.r| ≤ T.n))

/-- Minkowski determinant lower bound: $3 n m \le \mathrm{disc}(T) = 4nm - r^2$ on $\mathcal{R}_2$.
-/
theorem IsMinkowskiReduced.three_mul_nm_le_disc {T : KoecherSym2} (hT : T.IsMinkowskiReduced) :
    3 * T.n * T.m ≤ T.disc := by
  rcases hT with ⟨hn, hnm, hr⟩
  have hr2 : T.r ^ 2 ≤ T.n ^ 2 := by rw [← sq_abs T.r]; nlinarith [abs_nonneg T.r]
  have hnn : T.n ^ 2 ≤ T.n * T.m := by nlinarith
  simp only [disc]; linarith

/-- Quadratic bound $3 n^2 \le \mathrm{disc}(T)$ on $\mathcal{R}_2$. -/
theorem IsMinkowskiReduced.three_mul_n_sq_le_disc {T : KoecherSym2} (hT : T.IsMinkowskiReduced) :
    3 * T.n ^ 2 ≤ T.disc := by
  nlinarith [hT.three_mul_nm_le_disc, hT.1, hT.2.1]

/-- Every Minkowski-reduced matrix is positive-semidefinite. -/
theorem IsMinkowskiReduced.isPosSemidef {T : KoecherSym2} (hT : T.IsMinkowskiReduced) :
    T.IsPosSemidef := by
  refine ⟨hT.1, le_trans hT.1 hT.2.1, ?_⟩
  have hm : 0 ≤ T.m := le_trans hT.1 hT.2.1
  nlinarith [hT.three_mul_nm_le_disc, hT.1]

/-- For any integer $r$ and positive integer $n > 0$, there exists an integer shear $s \in
\mathbb{Z}$ such that $|r + 2ns| \le n$. -/
private theorem exists_shear_abs_le (r n : ℤ) (hn : 0 < n) :
    ∃ s : ℤ, |r + 2 * n * s| ≤ n := by
  let q : ℤ := (r + n) / (2 * n)
  refine ⟨-q, ?_⟩
  have h2n : 0 < 2 * n := by linarith
  have hmod_nonneg : 0 ≤ (r + n) % (2 * n) := Int.emod_nonneg (r + n) (ne_of_gt h2n)
  have hmod_lt : (r + n) % (2 * n) < 2 * n := Int.emod_lt_of_pos (r + n) h2n
  have hdiv : 2 * n * q + (r + n) % (2 * n) = r + n := Int.mul_ediv_add_emod (r + n) (2 * n)
  have hval : r + 2 * n * (-q) = (r + n) % (2 * n) - n := by linarith
  rw [hval, abs_le]
  omega

/-- Auxiliary strong induction proving Minkowski reduction by descent on `T.n.toNat`. -/
private theorem exists_sl2_minkowskiReduced_aux :
    ∀ k : ℕ, ∀ T : KoecherSym2, T.IsPosSemidef → T.n.toNat ≤ k →
      ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℤ, (T.unimodAct U.val).IsMinkowskiReduced
  | 0, T, hT, hk => by
    have hn_nonneg : 0 ≤ T.n := hT.1
    have hn0 : T.n = 0 := by omega
    have hr0 : T.r = 0 := hT.r_eq_zero_of_n_eq_zero hn0
    refine ⟨1, ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_one, unimodAct_one, IsMinkowskiReduced, hn0, hr0,
      abs_zero, le_refl, true_and, and_true]
    exact hT.2.1
  | k + 1, T, hT, hk => by
    by_cases hn0 : T.n = 0
    · have hr0 : T.r = 0 := hT.r_eq_zero_of_n_eq_zero hn0
      refine ⟨1, ?_⟩
      simp only [Matrix.SpecialLinearGroup.coe_one, unimodAct_one, IsMinkowskiReduced, hn0, hr0,
        abs_zero, le_refl, true_and, and_true]
      exact hT.2.1
    · have hn_pos : 0 < T.n := lt_of_le_of_ne hT.1 (Ne.symm hn0)
      obtain ⟨s, hs⟩ := exists_shear_abs_le T.r T.n hn_pos
      let T₁ : KoecherSym2 := T.unimodAct (upperShear s).val
      have hT₁_psd : T₁.IsPosSemidef := (isPosSemidef_slAct_iff (upperShear s) T).mpr hT
      have hT₁_eq : T₁ = ⟨T.n, T.r + 2 * T.n * s, T.n * s ^ 2 + T.r * s + T.m⟩ :=
        unimodAct_upperShear s T
      have hT₁_r : |T₁.r| ≤ T₁.n := by rw [hT₁_eq]; exact hs
      by_cases hnm : T₁.n ≤ T₁.m
      · exact ⟨upperShear s, ⟨hT₁_psd.1, hnm, hT₁_r⟩⟩
      · have hm_lt : T₁.m < T₁.n := not_le.mp hnm
        let T₂ : KoecherSym2 := T₁.unimodAct weylSwap.val
        have hT₂_psd : T₂.IsPosSemidef := (isPosSemidef_slAct_iff weylSwap T₁).mpr hT₁_psd
        have hT₂_n : T₂.n = T₁.m := by simp [T₂, unimodAct_weylSwap]
        have hT₁_n : T₁.n = T.n := by rw [hT₁_eq]
        have hT₂_le : T₂.n.toNat ≤ k := by
          have hm_nonneg : 0 ≤ T₁.m := hT₁_psd.2.1
          omega
        obtain ⟨V, hV⟩ := exists_sl2_minkowskiReduced_aux k T₂ hT₂_psd hT₂_le
        refine ⟨upperShear s * weylSwap * V, ?_⟩
        have hact : T.unimodAct (upperShear s * weylSwap * V).val = T₂.unimodAct V.val := by
          simp only [Matrix.SpecialLinearGroup.coe_mul, unimodAct_mul, T₁, T₂]
        rw [hact]
        exact hV

/-- **Minkowski Reduction Theorem for $\Lambda_2^+$**: every positive-semidefinite half-integral
matrix $T \in \Lambda_2^+$ is $\mathrm{SL}_2(\mathbb{Z})$-equivalent to a Minkowski-reduced
matrix in $\mathcal{R}_2$. -/
theorem exists_sl2_minkowskiReduced (T : KoecherSym2) (hT : T.IsPosSemidef) :
    ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℤ, (T.unimodAct U.val).IsMinkowskiReduced :=
  exists_sl2_minkowskiReduced_aux T.n.toNat T hT le_rfl

/-- **Rank-One Singular Diagonalization**: every singular positive-semidefinite matrix
$T \in \Lambda_2^+$ ($\mathrm{disc}(T) = 0$) is $\mathrm{SL}_2(\mathbb{Z})$-equivalent to
$\mathrm{diag}(d, 0)$ for some $d \in \mathbb{N}$. -/
theorem exists_sl2_diag_of_isPosSemidef_of_disc_zero (T : KoecherSym2) (hT : T.IsPosSemidef)
    (hd : T.disc = 0) :
    ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ d : ℕ, T.unimodAct U.val = diag (d : ℤ) 0 := by
  obtain ⟨U, hU⟩ := exists_sl2_minkowskiReduced T hT
  let S : KoecherSym2 := T.unimodAct U.val
  have hS_disc : S.disc = 0 := by simp [S, hd]
  have hS_n : S.n = 0 := by
    have h3 : 3 * S.n ^ 2 ≤ S.disc := hU.three_mul_n_sq_le_disc
    rw [hS_disc] at h3; nlinarith
  have hS_r : S.r = 0 := hU.isPosSemidef.r_eq_zero_of_n_eq_zero hS_n
  have hS_m : 0 ≤ S.m := le_trans hU.1 hU.2.1
  refine ⟨U * weylSwap, S.m.toNat, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, unimodAct_mul]
  change S.unimodAct weylSwap.val = diag (S.m.toNat : ℤ) 0
  rw [unimodAct_weylSwap]
  exact KoecherSym2.ext (by simp [diag, Int.toNat_of_nonneg hS_m]) (by simp [diag, hS_r])
    (by simp [diag, hS_n])

end KoecherSym2

end MinkowskiReduction

/-! ### 5. Discrete Lattice Finiteness Theorems -/

section LatticeFiniteness

/-- Explicit finite interval of off-diagonal integers $r$ satisfying $r^2 \le 4 n m$. -/
def koecherOffDiagRange (n m : ℕ) : Finset ℤ :=
  Finset.Icc (-(Nat.sqrt (4 * n * m) : ℤ)) (Nat.sqrt (4 * n * m) : ℤ)

/-- Exact membership characterization for `koecherOffDiagRange`. -/
theorem mem_koecherOffDiagRange_iff (n m : ℕ) (r : ℤ) :
    r ∈ koecherOffDiagRange n m ↔ r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) := by
  simp only [koecherOffDiagRange, Finset.mem_Icc]
  have hnat : r.natAbs ≤ Nat.sqrt (4 * n * m) ↔ r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) := by
    rw [Nat.le_sqrt]
    have hsq : |r| * |r| = r ^ 2 := by rw [← sq, sq_abs]
    constructor
    · intro h
      have hZ : ((r.natAbs * r.natAbs : ℕ) : ℤ) ≤ ((4 * n * m : ℕ) : ℤ) := Int.ofNat_le.mpr h
      push_cast at hZ
      linarith [hsq]
    · intro h
      have hZ : ((r.natAbs * r.natAbs : ℕ) : ℤ) ≤ ((4 * n * m : ℕ) : ℤ) := by
        push_cast; linarith [hsq]
      exact Int.ofNat_le.mp hZ
  rw [← hnat]
  omega

/-- Zero belongs to `koecherOffDiagRange n m` for all $n, m \in \mathbb{N}$. -/
@[simp] theorem zero_mem_koecherOffDiagRange (n m : ℕ) : (0 : ℤ) ∈ koecherOffDiagRange n m := by
  rw [mem_koecherOffDiagRange_iff]; positivity

/-- Symmetry of `koecherOffDiagRange` in $(n, m)$. -/
theorem koecherOffDiagRange_comm (n m : ℕ) :
    koecherOffDiagRange n m = koecherOffDiagRange m n := by
  ext r; rw [mem_koecherOffDiagRange_iff, mem_koecherOffDiagRange_iff]; ring_nf

/-- Negation symmetry of `koecherOffDiagRange`. -/
theorem neg_mem_koecherOffDiagRange_iff (n m : ℕ) (r : ℤ) :
    -r ∈ koecherOffDiagRange n m ↔ r ∈ koecherOffDiagRange n m := by
  rw [mem_koecherOffDiagRange_iff, mem_koecherOffDiagRange_iff, neg_sq]

/-- When $m = 0$, the off-diagonal range reduces to the singleton $\{0\}$. -/
@[simp] theorem koecherOffDiagRange_zero_right (n : ℕ) : koecherOffDiagRange n 0 = {0} := by
  ext r
  rw [mem_koecherOffDiagRange_iff, Finset.mem_singleton]
  constructor
  · intro h; simp only [Nat.cast_zero, mul_zero] at h; nlinarith
  · intro h; subst h; simp

/-- Finite enumeration of all $T \in \Lambda_2^+$ with diagonal entries $n \le B_1$ and
$m \le B_2$. -/
def koecherPosSemidefBoxFinset (B₁ B₂ : ℕ) : Finset KoecherSym2 :=
  ((Finset.range (B₁ + 1) ×ˢ Finset.range (B₂ + 1)).sigma fun p ↦
    koecherOffDiagRange p.1 p.2).image fun t ↦ ⟨(t.1.1 : ℤ), t.2, (t.1.2 : ℤ)⟩

/-- Exact membership characterization of `koecherPosSemidefBoxFinset`. -/
theorem mem_koecherPosSemidefBoxFinset_iff (B₁ B₂ : ℕ) (T : KoecherSym2) :
    T ∈ koecherPosSemidefBoxFinset B₁ B₂ ↔
      T.IsPosSemidef ∧ T.n ≤ (B₁ : ℤ) ∧ T.m ≤ (B₂ : ℤ) := by
  simp only [koecherPosSemidefBoxFinset, Finset.mem_image, Finset.mem_sigma, Finset.mem_product,
    Finset.mem_range, mem_koecherOffDiagRange_iff, Sigma.exists, Prod.exists]
  constructor
  · rintro ⟨a, b, r, ⟨⟨ha, hb⟩, hr⟩, rfl⟩
    refine ⟨⟨Int.natCast_nonneg a, Int.natCast_nonneg b, ?_⟩, ?_, ?_⟩
    · simp only [KoecherSym2.disc]; linarith
    · simp only; exact_mod_cast Nat.le_of_lt_succ ha
    · simp only; exact_mod_cast Nat.le_of_lt_succ hb
  · rintro ⟨hpsd, hn, hm⟩
    have hn_nn : 0 ≤ T.n := hpsd.1
    have hm_nn : 0 ≤ T.m := hpsd.2.1
    refine ⟨T.n.toNat, T.m.toNat, T.r, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rw [Int.toNat_of_nonneg hn_nn, Int.toNat_of_nonneg hm_nn]
      exact hpsd.r_sq_le
    · exact KoecherSym2.ext (Int.toNat_of_nonneg hn_nn) rfl (Int.toNat_of_nonneg hm_nn)

/-- Finite set of all $T \in \Lambda_2^+$ with bounded trace $\mathrm{tr}(T) \le B$. -/
def koecherPosSemidefTraceFinset (B : ℕ) : Finset KoecherSym2 :=
  (koecherPosSemidefBoxFinset B B).filter fun T ↦ T.trace ≤ (B : ℤ)

/-- Exact membership characterization of `koecherPosSemidefTraceFinset`. -/
theorem mem_koecherPosSemidefTraceFinset_iff (B : ℕ) (T : KoecherSym2) :
    T ∈ koecherPosSemidefTraceFinset B ↔ T.IsPosSemidef ∧ T.trace ≤ (B : ℤ) := by
  simp only [koecherPosSemidefTraceFinset, Finset.mem_filter, mem_koecherPosSemidefBoxFinset_iff]
  refine ⟨fun ⟨⟨hpsd, _, _⟩, htr⟩ ↦ ⟨hpsd, htr⟩, fun ⟨hpsd, htr⟩ ↦ ⟨⟨hpsd, ?_, ?_⟩, htr⟩⟩
  · simp only [KoecherSym2.trace] at htr; linarith [hpsd.2.1]
  · simp only [KoecherSym2.trace] at htr; linarith [hpsd.1]

/-- Finite set of all $T \in \Lambda_2^+$ with exact trace $\mathrm{tr}(T) = N$. -/
def koecherPosSemidefExactTraceFinset (N : ℕ) : Finset KoecherSym2 :=
  (koecherPosSemidefTraceFinset N).filter fun T ↦ T.trace = (N : ℤ)

/-- Exact membership characterization of `koecherPosSemidefExactTraceFinset`. -/
theorem mem_koecherPosSemidefExactTraceFinset_iff (N : ℕ) (T : KoecherSym2) :
    T ∈ koecherPosSemidefExactTraceFinset N ↔ T.IsPosSemidef ∧ T.trace = (N : ℤ) := by
  simp only [koecherPosSemidefExactTraceFinset, Finset.mem_filter,
    mem_koecherPosSemidefTraceFinset_iff]
  exact ⟨fun ⟨⟨hpsd, _⟩, htr⟩ ↦ ⟨hpsd, htr⟩, fun ⟨hpsd, htr⟩ ↦ ⟨⟨hpsd, le_of_eq htr⟩, htr⟩⟩

/-- Discrete finiteness of positive-semidefinite half-integral matrices of bounded trace. -/
theorem finite_isPosSemidef_trace_le (B : ℕ) :
    Set.Finite {T : KoecherSym2 | T.IsPosSemidef ∧ T.trace ≤ (B : ℤ)} :=
  (koecherPosSemidefTraceFinset B).finite_toSet.subset
    fun T hT ↦ (mem_koecherPosSemidefTraceFinset_iff B T).mpr hT

/-- Discrete finiteness of positive-semidefinite half-integral matrices of fixed trace. -/
theorem finite_isPosSemidef_trace_eq (N : ℕ) :
    Set.Finite {T : KoecherSym2 | T.IsPosSemidef ∧ T.trace = (N : ℤ)} :=
  (koecherPosSemidefExactTraceFinset N).finite_toSet.subset
    fun T hT ↦ (mem_koecherPosSemidefExactTraceFinset_iff N T).mpr hT

/-- Class-number finiteness: for any positive discriminant $D$, there are only finitely many
Minkowski-reduced positive-definite matrices $T \in \mathcal{R}_2 \cap \Lambda_2^{>0}$ with
$\mathrm{disc}(T) = D$. -/
theorem finite_minkowskiReduced_posDef_disc_eq (D : ℕ) :
    Set.Finite {T : KoecherSym2 | T.IsPosDef ∧ T.IsMinkowskiReduced ∧ T.disc = (D : ℤ)} := by
  refine (koecherPosSemidefBoxFinset D D).finite_toSet.subset ?_
  intro T ⟨hpd, hred, hd⟩
  rw [Finset.mem_coe, mem_koecherPosSemidefBoxFinset_iff]
  have h3 := hred.three_mul_nm_le_disc
  rw [hd] at h3
  have hn1 : 1 ≤ T.n := hpd.1
  have hm1 : 1 ≤ T.m := hpd.m_pos
  exact ⟨hpd.isPosSemidef, by nlinarith, by nlinarith⟩

/-- Finite set of additive cone decompositions $T_1 \in \Lambda_2^+$ such that
$T - T_1 \in \Lambda_2^+$. -/
def koecherDecompFinset (T : KoecherSym2) : Finset KoecherSym2 :=
  (koecherPosSemidefBoxFinset T.n.toNat T.m.toNat).filter fun T₁ ↦ (T - T₁).IsPosSemidef

/-- Exact membership characterization of `koecherDecompFinset`. -/
theorem mem_koecherDecompFinset_iff (T T₁ : KoecherSym2) :
    T₁ ∈ koecherDecompFinset T ↔ T₁.IsPosSemidef ∧ (T - T₁).IsPosSemidef := by
  simp only [koecherDecompFinset, Finset.mem_filter, mem_koecherPosSemidefBoxFinset_iff]
  refine ⟨fun ⟨⟨h1, _, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ?_, ?_⟩, h2⟩⟩
  · have hsub : 0 ≤ T.n - T₁.n := h2.1
    have h1n : 0 ≤ T₁.n := h1.1
    omega
  · have hsub : 0 ≤ T.m - T₁.m := h2.2.1
    have h1m : 0 ≤ T₁.m := h1.2.1
    omega

/-- Decomposition finset of $\mathrm{diag}(n, 0)$ consists solely of $\mathrm{diag}(n_1, 0)$ with
$0 \le n_1 \le n$. -/
theorem mem_koecherDecompFinset_diag_zero_iff (n : ℕ) (T₁ : KoecherSym2) :
    T₁ ∈ koecherDecompFinset (KoecherSym2.diag (n : ℤ) 0) ↔
      ∃ n₁ : ℕ, n₁ ≤ n ∧ T₁ = KoecherSym2.diag (n₁ : ℤ) 0 := by
  rw [mem_koecherDecompFinset_iff]
  constructor
  · intro ⟨h1, h2⟩
    have hm1 : T₁.m = 0 := by have hsub : 0 ≤ 0 - T₁.m := h2.2.1; linarith [h1.2.1]
    have hr1 : T₁.r = 0 := h1.r_eq_zero_of_m_eq_zero hm1
    have hn1_le : T₁.n ≤ (n : ℤ) := by have hsub : 0 ≤ (n : ℤ) - T₁.n := h2.1; linarith
    have h1n : 0 ≤ T₁.n := h1.1
    refine ⟨T₁.n.toNat, by omega, ?_⟩
    exact KoecherSym2.ext (by simp [KoecherSym2.diag, Int.toNat_of_nonneg h1n])
      (by simp [KoecherSym2.diag, hr1]) (by simp [KoecherSym2.diag, hm1])
  · rintro ⟨n₁, hn₁, rfl⟩
    refine ⟨(KoecherSym2.isPosSemidef_diag_iff _ _).mpr ⟨Int.natCast_nonneg n₁, le_refl 0⟩, ?_⟩
    have hsub : KoecherSym2.diag (n : ℤ) 0 - KoecherSym2.diag (n₁ : ℤ) 0 =
        KoecherSym2.diag ((n : ℤ) - (n₁ : ℤ)) 0 := by
      ext <;> simp [KoecherSym2.diag]
    rw [hsub, KoecherSym2.isPosSemidef_diag_iff]
    omega

end LatticeFiniteness

/-! ### 6. Genus-$2$ Siegel Upper Half-Space $\mathbb{H}_2$ and the Koecher Principle -/

section SiegelUpperHalfSpaceAndKoecher

/-- A point $Z = \begin{pmatrix} \tau_1 & z \\ z & \tau_2 \end{pmatrix}$ in the genus-$2$
Siegel upper half-space $\mathbb{H}_2$, characterized by symmetric complex entries with
positive-definite imaginary part $\mathrm{Im}(\tau_1) > 0$ and
$\mathrm{Im}(\tau_1)\mathrm{Im}(\tau_2) - \mathrm{Im}(z)^2 > 0$. -/
@[ext]
structure SiegelUpperHalf2 where
  /-- Upper-left diagonal entry $\tau_1 \in \mathbb{C}$. -/
  tau1 : ℂ
  /-- Off-diagonal entry $z \in \mathbb{C}$. -/
  z : ℂ
  /-- Lower-right diagonal entry $\tau_2 \in \mathbb{C}$. -/
  tau2 : ℂ
  /-- Positivity of $\mathrm{Im}(\tau_1)$. -/
  im_tau1_pos : 0 < tau1.im
  /-- Positivity of $\det(\mathrm{Im}(Z)) = \mathrm{Im}(\tau_1)\mathrm{Im}(\tau_2) -
  \mathrm{Im}(z)^2$. -/
  im_det_pos : 0 < tau1.im * tau2.im - z.im ^ 2

namespace SiegelUpperHalf2

/-- Positivity of $\mathrm{Im}(\tau_2)$ for every $Z \in \mathbb{H}_2$. -/
theorem im_tau2_pos (Z : SiegelUpperHalf2) : 0 < Z.tau2.im := by
  have hprod : 0 < Z.tau1.im * Z.tau2.im := by linarith [Z.im_det_pos, sq_nonneg Z.z.im]
  nlinarith [Z.im_tau1_pos]

/-- Diagonal point $\mathrm{diag}(\tau_1, \tau_2) \in \mathbb{H}_2$. -/
def diag (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) : SiegelUpperHalf2 :=
  ⟨τ₁, 0, τ₂, h₁, by simp [mul_pos h₁ h₂]⟩
@[simp] theorem diag_tau1 (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    (diag τ₁ τ₂ h₁ h₂).tau1 = τ₁ := by rfl
@[simp] theorem diag_z (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    (diag τ₁ τ₂ h₁ h₂).z = 0 := by rfl
@[simp] theorem diag_tau2 (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    (diag τ₁ τ₂ h₁ h₂).tau2 = τ₂ := by rfl
/-- Purely imaginary scalar point $i y I_2 \in \mathbb{H}_2$ for $y > 0$. -/
def pureImag (y : ℝ) (hy : 0 < y) : SiegelUpperHalf2 :=
  diag (Complex.I * (y : ℂ)) (Complex.I * (y : ℂ)) (by simpa using hy) (by simpa using hy)
instance instInhabited : Inhabited SiegelUpperHalf2 := ⟨pureImag 1 one_pos⟩
/-- Diagonal swap involution $\begin{pmatrix} \tau_1 & z \\ z & \tau_2 \end{pmatrix} \mapsto
\begin{pmatrix} \tau_2 & z \\ z & \tau_1 \end{pmatrix}$ on $\mathbb{H}_2$. -/
def swap (Z : SiegelUpperHalf2) : SiegelUpperHalf2 :=
  ⟨Z.tau2, Z.z, Z.tau1, Z.im_tau2_pos, by linarith [Z.im_det_pos]⟩
@[simp] theorem swap_tau1 (Z : SiegelUpperHalf2) : Z.swap.tau1 = Z.tau2 := by rfl
@[simp] theorem swap_z (Z : SiegelUpperHalf2) : Z.swap.z = Z.z := by rfl
@[simp] theorem swap_tau2 (Z : SiegelUpperHalf2) : Z.swap.tau2 = Z.tau1 := by rfl
/-- Involution property of `SiegelUpperHalf2.swap`. -/
@[simp] theorem swap_swap (Z : SiegelUpperHalf2) : Z.swap.swap = Z := by ext <;> rfl
/-- Complex symmetric $2 \times 2$ matrix realization of $Z \in \mathbb{H}_2$. -/
def toMat (Z : SiegelUpperHalf2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Z.tau1 else if i = 1 ∧ j = 1 then Z.tau2 else Z.z
/-- Diagonal matrix formula for `SiegelUpperHalf2.toMat`. -/
theorem toMat_diag (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    (diag τ₁ τ₂ h₁ h₂).toMat = Matrix.diagonal ![τ₁, τ₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, diag]
end SiegelUpperHalf2
/-- Complex trace pairing $\mathrm{tr}(T Z) = n \tau_1 + r z + m \tau_2$. -/
def koecherTracePair (T : KoecherSym2) (Z : SiegelUpperHalf2) : ℂ :=
  (T.n : ℂ) * Z.tau1 + (T.r : ℂ) * Z.z + (T.m : ℂ) * Z.tau2
/-- Imaginary part $\mathrm{Im}(\mathrm{tr}(T Z)) =
n\,\mathrm{Im}(\tau_1) + r\,\mathrm{Im}(z) + m\,\mathrm{Im}(\tau_2)$. -/
def koecherTraceIm (T : KoecherSym2) (Z : SiegelUpperHalf2) : ℝ :=
  (T.n : ℝ) * Z.tau1.im + (T.r : ℝ) * Z.z.im + (T.m : ℝ) * Z.tau2.im
/-- Exact identity $\mathrm{Im}(\mathrm{tr}(TZ)) = \mathrm{koecherTraceIm}(T, Z)$. -/
@[simp] theorem koecherTracePair_im (T : KoecherSym2) (Z : SiegelUpperHalf2) :
    (koecherTracePair T Z).im = koecherTraceIm T Z := by simp [koecherTracePair, koecherTraceIm]
/-- Trace pairing at a diagonal point $\mathrm{diag}(\tau_1, \tau_2)$. -/
@[simp] theorem koecherTracePair_diag (T : KoecherSym2) (τ₁ τ₂ : ℂ)
    (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    koecherTracePair T (SiegelUpperHalf2.diag τ₁ τ₂ h₁ h₂) = (T.n : ℂ) * τ₁ + (T.m : ℂ) * τ₂ := by
  simp [koecherTracePair, SiegelUpperHalf2.diag]
/-- Imaginary trace pairing at a diagonal point $\mathrm{diag}(\tau_1, \tau_2)$. -/
@[simp] theorem koecherTraceIm_diag (T : KoecherSym2) (τ₁ τ₂ : ℂ)
    (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    koecherTraceIm T (SiegelUpperHalf2.diag τ₁ τ₂ h₁ h₂) =
      (T.n : ℝ) * τ₁.im + (T.m : ℝ) * τ₂.im := by
  simp [koecherTraceIm, SiegelUpperHalf2.diag]

/-- Fourier exponential $e^{2\pi i\,\mathrm{tr}(T Z)}$ on $\Lambda_2 \times \mathbb{H}_2$. -/
noncomputable def koecherExp (T : KoecherSym2) (Z : SiegelUpperHalf2) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * koecherTracePair T Z)

/-- Multiplicativity of the Fourier exponential in $T \in \Lambda_2$. -/
theorem koecherExp_add (S T : KoecherSym2) (Z : SiegelUpperHalf2) :
    koecherExp (S + T) Z = koecherExp S Z * koecherExp T Z := by
  simp only [koecherExp, ← Complex.exp_add]
  congr 1; simp only [koecherTracePair, KoecherSym2.add_n, KoecherSym2.add_r, KoecherSym2.add_m]
  push_cast; ring

/-- Normalization $e^{2\pi i\,\mathrm{tr}(0 \cdot Z)} = 1$. -/
@[simp] theorem koecherExp_zero (Z : SiegelUpperHalf2) : koecherExp 0 Z = 1 := by
  simp [koecherExp, koecherTracePair]

/-- Exact modulus $\|e^{2\pi i\,\mathrm{tr}(TZ)}\| = e^{-2\pi\,\mathrm{Im}(\mathrm{tr}(TZ))}$. -/
theorem norm_koecherExp (T : KoecherSym2) (Z : SiegelUpperHalf2) :
    ‖koecherExp T Z‖ = Real.exp (-2 * Real.pi * koecherTraceIm T Z) := by
  rw [koecherExp, Complex.norm_exp]; congr 1
  have hre : (2 * (Real.pi : ℂ) * Complex.I * koecherTracePair T Z).re =
      -2 * Real.pi * (koecherTracePair T Z).im := by simp [Complex.mul_re, Complex.mul_im]
  rw [hre, koecherTracePair_im]

/-- Modulus at the purely imaginary scalar point $i y I_2$:
$\|e^{2\pi i\,\mathrm{tr}(T \cdot iy I_2)}\| = e^{-2\pi y\,\mathrm{tr}(T)}$. -/
theorem norm_koecherExp_pureImag (T : KoecherSym2) (y : ℝ) (hy : 0 < y) :
    ‖koecherExp T (SiegelUpperHalf2.pureImag y hy)‖ =
      Real.exp (-2 * Real.pi * y * (T.trace : ℝ)) := by
  rw [norm_koecherExp]; congr 1
  simp only [koecherTraceIm, SiegelUpperHalf2.pureImag, SiegelUpperHalf2.diag,
    KoecherSym2.trace, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_im]
  push_cast; ring

/-- Fourier exponential on a diagonal matrix $\mathrm{diag}(\tau_1, \tau_2)$ factors into
$e^{2\pi i n \tau_1} e^{2\pi i m \tau_2}$. -/
theorem koecherExp_diag (T : KoecherSym2) (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    koecherExp T (SiegelUpperHalf2.diag τ₁ τ₂ h₁ h₂) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.n : ℂ) * τ₁) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.m : ℂ) * τ₂) := by
  rw [koecherExp, koecherTracePair_diag, ← Complex.exp_add]
  congr 1
  ring

/-- Positivity of $\mathrm{tr}(T\,\mathrm{Im}(Z))$ on $\Lambda_2^+ \times \mathbb{H}_2$
via the Schur complement of $\mathrm{Im}(Z)$. -/
theorem koecherTraceIm_nonneg_of_isPosSemidef {T : KoecherSym2} (hT : T.IsPosSemidef)
    (Z : SiegelUpperHalf2) : 0 ≤ koecherTraceIm T Z := by
  have hy₁ : 0 < Z.tau1.im := Z.im_tau1_pos
  have hdet : 0 < Z.tau1.im * Z.tau2.im - Z.z.im ^ 2 := Z.im_det_pos
  have hq : 0 ≤ T.quadFormReal Z.tau1.im Z.z.im :=
    (T.isPosSemidef_iff_quadFormReal_nonneg.mp hT) Z.tau1.im Z.z.im
  have hm : (0 : ℝ) ≤ (T.m : ℝ) := by exact_mod_cast hT.2.1
  have hident : Z.tau1.im * koecherTraceIm T Z =
      T.quadFormReal Z.tau1.im Z.z.im + (T.m : ℝ) * (Z.tau1.im * Z.tau2.im - Z.z.im ^ 2) := by
    simp only [koecherTraceIm, KoecherSym2.quadFormReal]; ring
  nlinarith

/-- Strict positivity of $\mathrm{tr}(T\,\mathrm{Im}(Z))$ on $\Lambda_2^{>0} \times \mathbb{H}_2$.
-/
theorem koecherTraceIm_pos_of_isPosDef {T : KoecherSym2} (hT : T.IsPosDef)
    (Z : SiegelUpperHalf2) : 0 < koecherTraceIm T Z := by
  have hy₁ : 0 < Z.tau1.im := Z.im_tau1_pos
  have hdet : 0 < Z.tau1.im * Z.tau2.im - Z.z.im ^ 2 := Z.im_det_pos
  have hq : 0 < T.quadFormReal Z.tau1.im Z.z.im :=
    (T.isPosDef_iff_quadFormReal_pos.mp hT) Z.tau1.im Z.z.im (Or.inl (ne_of_gt hy₁))
  have hm : (0 : ℝ) < (T.m : ℝ) := by exact_mod_cast hT.m_pos
  have hident : Z.tau1.im * koecherTraceIm T Z =
      T.quadFormReal Z.tau1.im Z.z.im + (T.m : ℝ) * (Z.tau1.im * Z.tau2.im - Z.z.im ^ 2) := by
    simp only [koecherTraceIm, KoecherSym2.quadFormReal]; ring
  nlinarith

/-- Modulus bound $\|e^{2\pi i\,\mathrm{tr}(TZ)}\| \le 1$ on $\Lambda_2^+ \times \mathbb{H}_2$. -/
theorem norm_koecherExp_le_one_of_isPosSemidef {T : KoecherSym2} (hT : T.IsPosSemidef)
    (Z : SiegelUpperHalf2) : ‖koecherExp T Z‖ ≤ 1 := by
  rw [norm_koecherExp, Real.exp_le_one_iff]
  nlinarith [koecherTraceIm_nonneg_of_isPosSemidef hT Z, Real.pi_pos]

/-- Strict modulus bound $\|e^{2\pi i\,\mathrm{tr}(TZ)}\| < 1$ on
$\Lambda_2^{>0} \times \mathbb{H}_2$. -/
theorem norm_koecherExp_lt_one_of_isPosDef {T : KoecherSym2} (hT : T.IsPosDef)
    (Z : SiegelUpperHalf2) : ‖koecherExp T Z‖ < 1 := by
  rw [norm_koecherExp, Real.exp_lt_one_iff]
  nlinarith [koecherTraceIm_pos_of_isPosDef hT Z, Real.pi_pos]

/-- Primitive vector completion to $\mathrm{SL}_2(\mathbb{Z})$: any coprime pair $(p, q) \in
\mathbb{Z}^2$ with $\gcd(p, q) = 1$ forms the first column of a matrix in
$\mathrm{SL}_2(\mathbb{Z})$. -/
theorem exists_sl2_first_col_of_gcd_eq_one (p q : ℤ) (h : Int.gcd p q = 1) :
    ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℤ, U.val 0 0 = p ∧ U.val 1 0 = q := by
  have hbez : (1 : ℤ) = p * Int.gcdA p q + q * Int.gcdB p q := by
    have := Int.gcd_eq_gcd_ab p q
    rw [h] at this
    exact_mod_cast this
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then p
      else if i = 1 ∧ j = 0 then q
      else if i = 0 ∧ j = 1 then -Int.gcdB p q
      else Int.gcdA p q
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply]; norm_num; linarith
  exact ⟨⟨M, hdet⟩, by simp [M], by simp [M]⟩

/-- **Unbounded Negative-Trace $\mathrm{SL}_2(\mathbb{Z})$-Orbit**: if $T \in \Lambda_2$ is NOT
positive-semidefinite, there exists a sequence $U : \mathbb{N} \to \mathrm{SL}_2(\mathbb{Z})$
whose orbit points $s \mapsto T[U_s]$ are pairwise distinct and satisfy
$\mathrm{tr}(T[U_s]) \to -\infty$. -/
theorem exists_sl2_orbit_injective_trace_neg (T : KoecherSym2) (hT : ¬ T.IsPosSemidef) :
    ∃ U : ℕ → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Function.Injective (fun s ↦ T.unimodAct (U s).val) ∧
      ∀ B : ℤ, ∃ S₀ : ℕ, ∀ s : ℕ, S₀ ≤ s → (T.unimodAct (U s).val).trace ≤ B := by
  have hneg : ∃ x y : ℤ, T.quadForm x y < 0 := by
    by_contra hall
    push Not at hall
    exact hT (T.isPosSemidef_iff_quadForm_nonneg.mpr hall)
  obtain ⟨x, y, hxy⟩ := hneg
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩
    simp [KoecherSym2.quadForm] at hxy
  let g : ℕ := Int.gcd x y
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hx0 : x = 0 := by simpa [g] using (Int.gcd_eq_zero_iff.mp h0).1
    have hy0 : y = 0 := by simpa [g] using (Int.gcd_eq_zero_iff.mp h0).2
    rcases hxy_ne with h | h <;> exact h (by assumption)
  let p : ℤ := x / (g : ℤ)
  let q : ℤ := y / (g : ℤ)
  have hgp : (g : ℤ) * p = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a := x) (b := y))
  have hgq : (g : ℤ) * q = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a := x) (b := y))
  have hcop : Int.gcd p q = 1 := by
    have hmul : Int.gcd ((g : ℤ) * p) ((g : ℤ) * q) = g * Int.gcd p q := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [hgp, hgq] at hmul
    have : g * 1 = g * Int.gcd p q := by simpa [g] using hmul
    exact (Nat.mul_left_cancel hg_pos this).symm
  have hpq_neg : T.quadForm p q < 0 := by
    have hsc : T.quadForm x y = (g : ℤ) ^ 2 * T.quadForm p q := by
      rw [← hgp, ← hgq, T.quadForm_scale]
    have hg2 : (0 : ℤ) < (g : ℤ) ^ 2 := by positivity
    nlinarith
  obtain ⟨U₀, hU₀_0, hU₀_1⟩ := exists_sl2_first_col_of_gcd_eq_one p q hcop
  let T' : KoecherSym2 := T.unimodAct U₀.val
  have hT'_n : T'.n < 0 := by
    have hval : T'.n = T.quadForm p q := by
      simp only [T', KoecherSym2.unimodAct, KoecherSym2.quadForm, hU₀_0, hU₀_1]
    rw [hval]; exact hpq_neg
  refine ⟨fun s ↦ U₀ * KoecherSym2.upperShear (s : ℤ), ?_, ?_⟩
  · intro s₁ s₂ heq
    dsimp only at heq
    have h1 : T.unimodAct (U₀ * KoecherSym2.upperShear (s₁ : ℤ)).val =
        T'.unimodAct (KoecherSym2.upperShear (s₁ : ℤ)).val := by
      rw [Matrix.SpecialLinearGroup.coe_mul, KoecherSym2.unimodAct_mul]
    have h2 : T.unimodAct (U₀ * KoecherSym2.upperShear (s₂ : ℤ)).val =
        T'.unimodAct (KoecherSym2.upperShear (s₂ : ℤ)).val := by
      rw [Matrix.SpecialLinearGroup.coe_mul, KoecherSym2.unimodAct_mul]
    rw [h1, h2] at heq
    simp only [KoecherSym2.unimodAct_upperShear] at heq
    have hr := congrArg KoecherSym2.r heq
    simp only at hr
    have hsZ : (s₁ : ℤ) = (s₂ : ℤ) := by nlinarith
    exact Int.ofNat.inj hsZ
  · intro B
    refine ⟨(|T'.r| + |T'.m| + |B| + 2).toNat, ?_⟩
    intro s hs
    have hact : T.unimodAct (U₀ * KoecherSym2.upperShear (s : ℤ)).val =
        T'.unimodAct (KoecherSym2.upperShear (s : ℤ)).val := by
      rw [Matrix.SpecialLinearGroup.coe_mul, KoecherSym2.unimodAct_mul]
    rw [hact, KoecherSym2.unimodAct_upperShear]
    simp only [KoecherSym2.trace]
    have hs_ge : |T'.r| + |T'.m| + |B| + 2 ≤ (s : ℤ) := by omega
    have hr_le : T'.r ≤ |T'.r| := le_abs_self T'.r
    have hm_le : T'.m ≤ |T'.m| := le_abs_self T'.m
    have hB_le : -B ≤ |B| := neg_le_abs B
    have hn_le : T'.n ≤ -1 := by omega
    have hs_pos : (1 : ℤ) ≤ (s : ℤ) := by
      have : 0 ≤ |T'.r| + |T'.m| + |B| := by positivity
      linarith
    have hsq : (|T'.r| + |T'.m| + |B| + 2) * (s : ℤ) ≤ (s : ℤ) ^ 2 := by nlinarith
    have hterm : T'.n * (s : ℤ) ^ 2 ≤ -(s : ℤ) ^ 2 := by nlinarith [sq_nonneg (s : ℤ)]
    have hr_s : T'.r * (s : ℤ) ≤ |T'.r| * (s : ℤ) := by nlinarith
    have hm_s : T'.m ≤ |T'.m| * (s : ℤ) := by nlinarith [abs_nonneg T'.m]
    have hB_s : -B ≤ |B| * (s : ℤ) := by nlinarith [abs_nonneg B]
    linarith

/-- **Algebraic Koecher Principle**: if `a : KoecherSym2 → A` has $\mathrm{SL}_2(\mathbb{Z})$-
invariant support and trace bounded below on its support, then $a(T) = 0$ for every
non-positive-semidefinite $T \notin \Lambda_2^+$. -/
theorem koecher_principle_algebraic {A : Type*} [Zero A]
    (a : KoecherSym2 → A)
    (hinv : ∀ (U : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : KoecherSym2),
      a (T.unimodAct U.val) = 0 ↔ a T = 0)
    (hbdd : ∃ C : ℤ, ∀ T : KoecherSym2, a T ≠ 0 → C ≤ T.trace)
    (T : KoecherSym2) (hT : ¬ T.IsPosSemidef) : a T = 0 := by
  by_contra hne
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨U, _, htr⟩ := exists_sl2_orbit_injective_trace_neg T hT
  obtain ⟨s, hs⟩ := htr (C - 1)
  have hle : (T.unimodAct (U s).val).trace ≤ C - 1 := hs s le_rfl
  have hne' : a (T.unimodAct (U s).val) ≠ 0 := fun h0 ↦ hne ((hinv (U s) T).mp h0)
  linarith [hC _ hne']

/-- **Analytic Koecher Principle (Cofinite Decay Form)**: if `a : KoecherSym2 → E` has
$\mathrm{SL}_2(\mathbb{Z})$-invariant norm $\|a(T[U])\| = \|a(T)\|$ and
$\|a(T)\| e^{-2\pi y\,\mathrm{tr}(T)} \to 0$ along `Filter.cofinite` for some $y > 0$, then
$a(T) = 0$ for all $T \notin \Lambda_2^+$. -/
theorem koecher_principle_of_tendsto_cofinite {E : Type*} [NormedAddCommGroup E]
    (a : KoecherSym2 → E) (y : ℝ) (hy : 0 < y)
    (hinv : ∀ (U : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : KoecherSym2),
      ‖a (T.unimodAct U.val)‖ = ‖a T‖)
    (hlim : Filter.Tendsto
      (fun T : KoecherSym2 ↦ ‖a T‖ * Real.exp (-2 * Real.pi * y * (T.trace : ℝ)))
      Filter.cofinite (nhds 0))
    (T : KoecherSym2) (hT : ¬ T.IsPosSemidef) : a T = 0 := by
  by_contra hne
  have ha_pos : 0 < ‖a T‖ := norm_pos_iff.mpr hne
  obtain ⟨U, hinj, htr⟩ := exists_sl2_orbit_injective_trace_neg T hT
  obtain ⟨S₀, hS₀⟩ := htr 0
  have htc : Filter.Tendsto (fun s : ℕ ↦ T.unimodAct (U s).val) Filter.atTop Filter.cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  have hsub : Filter.Tendsto
      (fun s : ℕ ↦ ‖a (T.unimodAct (U s).val)‖ *
        Real.exp (-2 * Real.pi * y * ((T.unimodAct (U s).val).trace : ℝ)))
      Filter.atTop (nhds 0) :=
    hlim.comp htc
  rw [Metric.tendsto_atTop] at hsub
  obtain ⟨N, hN⟩ := hsub (‖a T‖ / 2) (half_pos ha_pos)
  let s : ℕ := max S₀ N
  have htr_le : ((T.unimodAct (U s).val).trace : ℝ) ≤ 0 := by
    exact_mod_cast hS₀ s (le_max_left S₀ N)
  have h2py : 0 < 2 * Real.pi * y := by have := Real.pi_pos; positivity
  have hexp_ge : 1 ≤ Real.exp (-2 * Real.pi * y * ((T.unimodAct (U s).val).trace : ℝ)) := by
    rw [Real.one_le_exp_iff]
    nlinarith
  have hterm_ge : ‖a T‖ ≤ ‖a (T.unimodAct (U s).val)‖ *
      Real.exp (-2 * Real.pi * y * ((T.unimodAct (U s).val).trace : ℝ)) := by
    rw [hinv (U s) T]
    nlinarith
  have hdist := hN s (le_max_right S₀ N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  linarith

/-- **Analytic Koecher Principle for Weight-$k$ $\mathrm{GL}_2(\mathbb{Z})$-Invariant Fourier
Expansions**: if $a : \Lambda_2 \to \mathbb{C}$ satisfies weight-$k$ $\mathrm{GL}_2(\mathbb{Z})$
invariance $a(T[U]) = (\det U)^k a(T)$ and the Fourier series converges unconditionally at a single
scalar point $Z = i y I_2 \in \mathbb{H}_2$ ($y > 0$), then $a(T) = 0$ for every
non-positive-semidefinite matrix $T \notin \Lambda_2^+$. -/
theorem koecher_principle_analytic (k : ℕ) (a : KoecherSym2 → ℂ) (y : ℝ) (hy : 0 < y)
    (hinv : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : KoecherSym2),
      a (T.unimodAct g.val) = ((g.val.det : ℂ) ^ k) * a T)
    (hsum : Summable (fun T : KoecherSym2 ↦ a T * koecherExp T (SiegelUpperHalf2.pureImag y hy)))
    (T : KoecherSym2) (hT : ¬ T.IsPosSemidef) : a T = 0 := by
  have hnorm_inv : ∀ (U : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : KoecherSym2),
      ‖a (S.unimodAct U.val)‖ = ‖a S‖ := by
    intro U S
    have h := hinv (Matrix.SpecialLinearGroup.toGL U) S
    have hval : (Matrix.SpecialLinearGroup.toGL U).val = U.val := rfl
    rw [hval, U.prop] at h
    simp only [Int.cast_one, one_pow, one_mul] at h
    rw [h]
  have hlim : Filter.Tendsto
      (fun S : KoecherSym2 ↦ ‖a S‖ * Real.exp (-2 * Real.pi * y * (S.trace : ℝ)))
      Filter.cofinite (nhds 0) := by
    have h0 := hsum.tendsto_cofinite_zero.norm
    simp only [norm_zero, norm_mul, norm_koecherExp_pureImag] at h0
    exact h0
  exact koecher_principle_of_tendsto_cofinite a y hy hnorm_inv hlim T hT

/-- Weight-parity off-diagonal sign law under $\mathrm{GL}_2(\mathbb{Z})$ invariance:
$a(n, -r, m) = (-1)^k a(n, r, m)$ over any commutative ring $R$. -/
theorem gl2_inv_flipOffDiag {R : Type*} [CommRing R] (k : ℕ) (a : KoecherSym2 → R)
    (hinv : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : KoecherSym2),
      a (T.unimodAct g.val) = ((g.val.det : R) ^ k) * a T)
    (T : KoecherSym2) : a T.flipOffDiag = ((-1 : R) ^ k) * a T := by
  have h := hinv KoecherSym2.diagReflect T
  rw [KoecherSym2.unimodAct_diagReflect, KoecherSym2.det_diagReflect] at h
  simpa using h

/-- Odd-weight vanishing of diagonal Fourier coefficients $a(n, 0, m)$ when $2$ is not a zero
divisor in $R$. -/
theorem gl2_inv_diag_eq_zero_of_odd {R : Type*} [CommRing R] (k : ℕ) (hk : Odd k)
    (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (a : KoecherSym2 → R)
    (hinv : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : KoecherSym2),
      a (T.unimodAct g.val) = ((g.val.det : R) ^ k) * a T)
    (n m : ℤ) : a (KoecherSym2.diag n m) = 0 := by
  have h := gl2_inv_flipOffDiag k a hinv (KoecherSym2.diag n m)
  have hfix : (KoecherSym2.diag n m).flipOffDiag = KoecherSym2.diag n m := by
    ext <;> simp [KoecherSym2.diag, KoecherSym2.flipOffDiag]
  rw [hfix, Odd.neg_one_pow hk] at h
  apply h2
  have : (2 : R) * a (KoecherSym2.diag n m) =
      a (KoecherSym2.diag n m) - (-1 : R) * a (KoecherSym2.diag n m) := by ring
  rw [this, ← h, sub_self]

/-- Swap symmetry under $\mathrm{SL}_2(\mathbb{Z})$ invariance:
$a(m, -r, n) = a(n, r, m)$ for every weight $k$ (even or odd). -/
theorem gl2_inv_swap_neg {R : Type*} [CommRing R] (k : ℕ) (a : KoecherSym2 → R)
    (hinv : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : KoecherSym2),
      a (T.unimodAct g.val) = ((g.val.det : R) ^ k) * a T)
    (T : KoecherSym2) : a ⟨T.m, -T.r, T.n⟩ = a T := by
  have h := hinv (Matrix.SpecialLinearGroup.toGL KoecherSym2.weylSwap) T
  have hval : (Matrix.SpecialLinearGroup.toGL KoecherSym2.weylSwap).val =
      KoecherSym2.weylSwap.val := rfl
  rw [hval, KoecherSym2.weylSwap.prop] at h
  simp only [Int.cast_one, one_pow, one_mul, KoecherSym2.unimodAct_weylSwap] at h
  exact h

end SiegelUpperHalfSpaceAndKoecher

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
