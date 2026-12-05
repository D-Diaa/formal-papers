/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Genus-$2$ Siegel $q$-Expansions, Boundary Maps, and Integrality Principle

Constructs the positive semi-definite half-integral $2 \times 2$ symmetric matrix cone
$\Lambda_2^+$, the commutative $R$-algebra $R\llbracket \Lambda_2^+ \rrbracket$ of formal
genus-$2$ Siegel $q$-expansions under Cauchy convolution, the Klingen ($\Phi_1$) and Siegel
($\Phi_0$) boundary constant-term $R$-algebra homomorphisms, Fourier--Jacobi coefficients,
cuspidality, and the arithmetic $q$-expansion RingHom/Submodule integrality principle.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion.HalfIntSym2`:
  pure-data carrier of half-integral $2 \times 2$ symmetric matrices
  $T = \bigl(\begin{smallmatrix} n & r/2 \\ r/2 & m \end{smallmatrix}\bigr)$ with $n, m \ge 0$.
* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion.HalfIntSym2Pos`:
  the additive commutative monoid $\Lambda_2^+ = \{T \in \mathrm{HalfIntSym2} \mid r^2 \le 4 n m\}$
  with finite additive antidiagonals.
* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion.SiegelQExp`:
  the commutative $R$-algebra $R\llbracket \Lambda_2^+ \rrbracket$ of formal genus-$2$ Siegel
  $q$-expansions.
* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion.SiegelQExp.phi1` and
  `phi0`: the Klingen boundary homomorphism $\Phi_1 : R\llbracket \Lambda_2^+ \rrbracket \to
  R\llbracket q_1 \rrbracket$ and Siegel constant-term homomorphism
  $\Phi_0 : R\llbracket \Lambda_2^+ \rrbracket \to R$.
* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion.matAct` and
  `SiegelQExp.IsSL2Invariant`: the right congruence action $T \mapsto M^{\mathsf{T}} T M$ of
  $M_2(\mathbb{Z})$ on $\Lambda_2^+$, lattice-index transformations (`scaleMat`, `divMMat`,
  `shearDivNMat`, `divAllMat`), and $\mathrm{SL}_2(\mathbb{Z})$-invariance on `SiegelQExp R`.

## Main results

* `SiegelQExp.constantCoeff_phi1`: boundary functoriality $\Phi_{\mathrm{GL}_2} \circ \Phi_1 =
  \Phi_0$.
* `SiegelQExp.mem_qExpIdeal_iff`: $F \equiv 0 \pmod{I}$ iff $\forall T \in \Lambda_2^+$,
  $a(T; F) \in I$.
* `SiegelQExp.qExpIdeal_eq_map_of_fg` and `SiegelQExp.qExpIdeal_eq_smul_top_of_fg`: for every
  finitely generated ideal $I \subseteq R$ (and hence every ideal of a Noetherian ring or
  Dedekind domain), the coefficientwise congruence ideal equals $I \cdot R\llbracket \Lambda_2^+
  \rrbracket$.
* `SiegelQExp.integralSubringEquiv`: canonical ring isomorphism
  $A\llbracket \Lambda_2^+ \rrbracket \simeq \{F \in R\llbracket \Lambda_2^+ \rrbracket \mid
  \forall T, a(T; F) \in A\}$.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse Math. Grenzgeb.
  (3) **22**, Springer, Berlin (1990).
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin
  (1983).
-/

public section

open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

/-! ### 1. Positive Semi-Definite Half-Integral $2 \times 2$ Symmetric Matrix Cone $\Lambda_2^+$ -/

/-- Pure-data half-integral $2 \times 2$ symmetric matrix
$T = \bigl(\begin{smallmatrix} n & r/2 \\ r/2 & m \end{smallmatrix}\bigr)$ with nonnegative
diagonal entries $n, m \in \mathbb{N}$ and off-diagonal entry $r \in \mathbb{Z}$. -/
@[ext]
structure HalfIntSym2 where
  /-- Upper-left diagonal entry $n \ge 0$. -/
  n : ℕ
  /-- Doubled off-diagonal entry $r \in \mathbb{Z}$. -/
  r : ℤ
  /-- Lower-right diagonal entry $m \ge 0$. -/
  m : ℕ
  deriving DecidableEq

/-- Positive semi-definiteness predicate $r^2 \le 4 n m$ on `HalfIntSym2`. -/
@[expose]
def HalfIntSym2.IsPosSemidef (T : HalfIntSym2) : Prop :=
  T.r ^ 2 ≤ 4 * (T.n : ℤ) * (T.m : ℤ)

/-- Positive semi-definite half-integral $2 \times 2$ symmetric matrix cone
$\Lambda_2^+ = \{T \in \mathrm{HalfIntSym2} \mid r^2 \le 4 n m\}$. -/
abbrev HalfIntSym2Pos : Type :=
  { T : HalfIntSym2 // T.IsPosSemidef }

namespace HalfIntSym2Pos

/-- Upper-left diagonal entry $n \in \mathbb{N}$ of $T \in \Lambda_2^+$. -/
@[expose]
def n (T : HalfIntSym2Pos) : ℕ :=
  T.1.n

/-- Doubled off-diagonal entry $r \in \mathbb{Z}$ of $T \in \Lambda_2^+$. -/
@[expose]
def r (T : HalfIntSym2Pos) : ℤ :=
  T.1.r

/-- Lower-right diagonal entry $m \in \mathbb{N}$ of $T \in \Lambda_2^+$. -/
@[expose]
def m (T : HalfIntSym2Pos) : ℕ :=
  T.1.m

/-- Positive semi-definiteness inequality $r^2 \le 4 n m$. -/
theorem r_sq_le (T : HalfIntSym2Pos) : T.r ^ 2 ≤ 4 * (T.n : ℤ) * (T.m : ℤ) :=
  T.2

/-- Constructor for `HalfIntSym2Pos`. -/
@[expose]
def mk (n : ℕ) (r : ℤ) (m : ℕ) (h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)) : HalfIntSym2Pos :=
  ⟨⟨n, r, m⟩, h⟩

@[simp] theorem mk_n (n : ℕ) (r : ℤ) (m : ℕ) (h) : (mk n r m h).n = n := rfl

@[simp] theorem mk_r (n : ℕ) (r : ℤ) (m : ℕ) (h) : (mk n r m h).r = r := rfl

@[simp] theorem mk_m (n : ℕ) (r : ℤ) (m : ℕ) (h) : (mk n r m h).m = m := rfl

/-- Extensionality for `HalfIntSym2Pos`. -/
@[ext]
theorem ext {T₁ T₂ : HalfIntSym2Pos} (hn : T₁.n = T₂.n) (hr : T₁.r = T₂.r)
    (hm : T₁.m = T₂.m) : T₁ = T₂ :=
  Subtype.ext (HalfIntSym2.ext hn hr hm)

/-- Four times the determinant, $4 \det(T) = 4 n m - r^2 \in \mathbb{N}$. -/
@[expose]
def disc4 (T : HalfIntSym2Pos) : ℕ :=
  (4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2).toNat

/-- Strict positive-definiteness predicate $T \in \Lambda_2^{>0}$, i.e., $4 n m - r^2 > 0$. -/
@[expose]
def IsPosDef (T : HalfIntSym2Pos) : Prop :=
  0 < 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2

/-- Cast of `disc4 T` to `ℤ` equals `4 * n * m - r ^ 2`. -/
@[simp]
theorem disc4_cast (T : HalfIntSym2Pos) :
    (T.disc4 : ℤ) = 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 := by
  have h := T.r_sq_le
  exact Int.toNat_of_nonneg (by linarith)

/-- Strict positive-definiteness is equivalent to positivity of `disc4`. -/
theorem isPosDef_iff_disc4_pos (T : HalfIntSym2Pos) : T.IsPosDef ↔ 0 < T.disc4 := by
  change (0 : ℤ) < 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 ↔ 0 < T.disc4
  rw [← T.disc4_cast]
  exact Int.natCast_pos

/-- Strictly positive-definite matrices have positive diagonal entries. -/
theorem pos_of_isPosDef {T : HalfIntSym2Pos} (hT : T.IsPosDef) : 0 < T.n ∧ 0 < T.m := by
  have h : (0 : ℤ) < 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 := hT
  have hsq : 0 ≤ T.r ^ 2 := sq_nonneg T.r
  constructor
  · by_contra hn
    have hn0 : T.n = 0 := Nat.eq_zero_of_not_pos hn
    simp only [hn0, Nat.cast_zero, mul_zero, zero_mul, zero_sub] at h
    linarith
  · by_contra hm
    have hm0 : T.m = 0 := Nat.eq_zero_of_not_pos hm
    simp only [hm0, Nat.cast_zero, mul_zero, zero_sub] at h
    linarith

/-- If the lower-right diagonal entry $m$ vanishes, then the off-diagonal entry $r$ vanishes. -/
theorem r_eq_zero_of_m_eq_zero {T : HalfIntSym2Pos} (hm : T.m = 0) : T.r = 0 := by
  have h := T.r_sq_le
  simp only [hm, Nat.cast_zero, mul_zero] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg T.r))

/-- If the upper-left diagonal entry $n$ vanishes, then the off-diagonal entry $r$ vanishes. -/
theorem r_eq_zero_of_n_eq_zero {T : HalfIntSym2Pos} (hn : T.n = 0) : T.r = 0 := by
  have h := T.r_sq_le
  simp only [hn, Nat.cast_zero, mul_zero, zero_mul] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg T.r))

/-- Zero element $0 \in \Lambda_2^+$. -/
@[expose]
def zero : HalfIntSym2Pos :=
  mk 0 0 0 (by norm_num)

/-- Addition on $\Lambda_2^+$, closed by Cauchy--Schwarz for $2 \times 2$ positive semi-definite
matrices. -/
@[expose]
def add (T₁ T₂ : HalfIntSym2Pos) : HalfIntSym2Pos :=
  mk (T₁.n + T₂.n) (T₁.r + T₂.r) (T₁.m + T₂.m) (by
    have h1 : T₁.r ^ 2 ≤ 4 * (T₁.n : ℤ) * (T₁.m : ℤ) := T₁.r_sq_le
    have h2 : T₂.r ^ 2 ≤ 4 * (T₂.n : ℤ) * (T₂.m : ℤ) := T₂.r_sq_le
    have hn1 : (0 : ℤ) ≤ T₁.n := Int.natCast_nonneg _
    have hm1 : (0 : ℤ) ≤ T₁.m := Int.natCast_nonneg _
    have hn2 : (0 : ℤ) ≤ T₂.n := Int.natCast_nonneg _
    have hm2 : (0 : ℤ) ≤ T₂.m := Int.natCast_nonneg _
    have hcross_sq : (2 * T₁.r * T₂.r) ^ 2 ≤
        (4 * (T₁.n : ℤ) * (T₂.m : ℤ) + 4 * (T₂.n : ℤ) * (T₁.m : ℤ)) ^ 2 := by
      have hprod : T₁.r ^ 2 * T₂.r ^ 2 ≤
          (4 * (T₁.n : ℤ) * (T₁.m : ℤ)) * (4 * (T₂.n : ℤ) * (T₂.m : ℤ)) :=
        mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      have hdiff : 0 ≤ (4 * (T₁.n : ℤ) * (T₂.m : ℤ) - 4 * (T₂.n : ℤ) * (T₁.m : ℤ)) ^ 2 :=
        sq_nonneg _
      nlinarith
    have hcross : 2 * T₁.r * T₂.r ≤
        4 * (T₁.n : ℤ) * (T₂.m : ℤ) + 4 * (T₂.n : ℤ) * (T₁.m : ℤ) := by
      nlinarith [mul_nonneg hn1 hm2, mul_nonneg hn2 hm1]
    push_cast
    nlinarith)

instance instZero : Zero HalfIntSym2Pos := ⟨zero⟩

instance instAdd : Add HalfIntSym2Pos := ⟨add⟩

@[simp] theorem zero_n : (0 : HalfIntSym2Pos).n = 0 := rfl

@[simp] theorem zero_r : (0 : HalfIntSym2Pos).r = 0 := rfl

@[simp] theorem zero_m : (0 : HalfIntSym2Pos).m = 0 := rfl

@[simp] theorem add_n (T₁ T₂ : HalfIntSym2Pos) : (T₁ + T₂).n = T₁.n + T₂.n := rfl

@[simp] theorem add_r (T₁ T₂ : HalfIntSym2Pos) : (T₁ + T₂).r = T₁.r + T₂.r := rfl

@[simp] theorem add_m (T₁ T₂ : HalfIntSym2Pos) : (T₁ + T₂).m = T₁.m + T₂.m := rfl

instance instAddCommMonoid : AddCommMonoid HalfIntSym2Pos where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc, Int.add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm, Int.add_comm]
  nsmul := nsmulRec

/-- A sum in $\Lambda_2^+$ vanishes if and only if both summands vanish. -/
theorem add_eq_zero_iff {T₁ T₂ : HalfIntSym2Pos} : T₁ + T₂ = 0 ↔ T₁ = 0 ∧ T₂ = 0 := by
  constructor
  · intro h
    have hn : T₁.n + T₂.n = 0 := congrArg HalfIntSym2Pos.n h
    have hm : T₁.m + T₂.m = 0 := congrArg HalfIntSym2Pos.m h
    have hn1 : T₁.n = 0 := (Nat.add_eq_zero_iff.mp hn).1
    have hn2 : T₂.n = 0 := (Nat.add_eq_zero_iff.mp hn).2
    have hm1 : T₁.m = 0 := (Nat.add_eq_zero_iff.mp hm).1
    have hm2 : T₂.m = 0 := (Nat.add_eq_zero_iff.mp hm).2
    exact ⟨by ext <;> simp [hn1, hm1, r_eq_zero_of_m_eq_zero hm1],
      by ext <;> simp [hn2, hm2, r_eq_zero_of_m_eq_zero hm2]⟩
  · rintro ⟨rfl, rfl⟩
    exact zero_add 0

/-- Klingen boundary rank-$\le 1$ matrix $\mathrm{diag}(n, 0) \in \Lambda_2^+$. -/
@[expose]
def klingenDiag (n : ℕ) : HalfIntSym2Pos :=
  mk n 0 0 (by simp)

@[simp] theorem klingenDiag_n (n : ℕ) : (klingenDiag n).n = n := rfl

@[simp] theorem klingenDiag_r (n : ℕ) : (klingenDiag n).r = 0 := rfl

@[simp] theorem klingenDiag_m (n : ℕ) : (klingenDiag n).m = 0 := rfl

@[simp] theorem klingenDiag_zero : klingenDiag 0 = 0 := rfl

/-- `klingenDiag` preserves addition. -/
@[simp]
theorem klingenDiag_add (n₁ n₂ : ℕ) :
    klingenDiag (n₁ + n₂) = klingenDiag n₁ + klingenDiag n₂ := by
  ext <;> simp

/-- `klingenDiag` is injective. -/
theorem klingenDiag_injective : Function.Injective klingenDiag := fun _ _ h ↦
  congrArg HalfIntSym2Pos.n h

/-- The discriminant of every Klingen boundary matrix `klingenDiag n` vanishes. -/
@[simp]
theorem disc4_klingenDiag (n : ℕ) : (klingenDiag n).disc4 = 0 := by
  simp [disc4, klingenDiag]

/-- No Klingen boundary matrix `klingenDiag n` is strictly positive definite. -/
theorem not_isPosDef_klingenDiag (n : ℕ) : ¬ (klingenDiag n).IsPosDef := by
  simp [IsPosDef, klingenDiag]

/-- Every matrix in $\Lambda_2^+$ with $m = 0$ is `klingenDiag T.n`. -/
theorem eq_klingenDiag_of_m_eq_zero {T : HalfIntSym2Pos} (hm : T.m = 0) :
    T = klingenDiag T.n := by
  ext
  · rfl
  · exact r_eq_zero_of_m_eq_zero hm
  · exact hm

/-- The identity matrix $I_2 = \mathrm{diag}(1, 1) \in \Lambda_2^{>0}$. -/
@[expose]
def diagOne : HalfIntSym2Pos :=
  mk 1 0 1 (by norm_num)

@[simp] theorem diagOne_n : diagOne.n = 1 := rfl

@[simp] theorem diagOne_r : diagOne.r = 0 := rfl

@[simp] theorem diagOne_m : diagOne.m = 1 := rfl

@[simp] theorem disc4_diagOne : diagOne.disc4 = 4 := by norm_num [disc4, diagOne]

/-- `diagOne` is strictly positive definite. -/
theorem isPosDef_diagOne : diagOne.IsPosDef := by
  norm_num [IsPosDef, diagOne]

/-- Bound on $|r|$ in terms of $n + m$ for any $T \in \Lambda_2^+$. -/
theorem abs_r_le (T : HalfIntSym2Pos) :
    -(2 * ((T.n + T.m : ℕ) : ℤ)) ≤ T.r ∧ T.r ≤ 2 * ((T.n + T.m : ℕ) : ℤ) := by
  have h := T.r_sq_le
  have h1 : 4 * (T.n : ℤ) * (T.m : ℤ) ≤ (2 * ((T.n + T.m : ℕ) : ℤ)) ^ 2 := by
    push_cast
    nlinarith [Int.natCast_nonneg T.n, Int.natCast_nonneg T.m]
  have h2 : T.r ^ 2 ≤ (2 * ((T.n + T.m : ℕ) : ℤ)) ^ 2 := le_trans h h1
  have hnn : (0 : ℤ) ≤ 2 * ((T.n + T.m : ℕ) : ℤ) := by positivity
  constructor <;> nlinarith

/-- Finite additive antidiagonal `{(T₁, T₂) ∈ Λ₂⁺ × Λ₂⁺ | T₁ + T₂ = T}` of $T \in \Lambda_2^+$. -/
@[expose]
def antidiagonal (T : HalfIntSym2Pos) : Finset (HalfIntSym2Pos × HalfIntSym2Pos) :=
  let B : ℤ := 2 * ((T.n + T.m : ℕ) : ℤ)
  ((Finset.range (T.n + 1)) ×ˢ (Finset.Icc (-B) B) ×ˢ (Finset.range (T.m + 1))).filterMap
    (fun t ↦
      if h : t.1 ≤ T.n ∧ t.2.2 ≤ T.m ∧ t.2.1 ^ 2 ≤ 4 * (t.1 : ℤ) * (t.2.2 : ℤ) ∧
          (T.r - t.2.1) ^ 2 ≤ 4 * ((T.n - t.1 : ℕ) : ℤ) * ((T.m - t.2.2 : ℕ) : ℤ) then
        some (mk t.1 t.2.1 t.2.2 h.2.2.1,
          mk (T.n - t.1) (T.r - t.2.1) (T.m - t.2.2) h.2.2.2)
      else none)
    (by
      intro a b p ha hb
      split_ifs at ha hb with h₁ h₂
      · simp only [Option.mem_def, Option.some.injEq] at ha hb
        have hp : (mk a.1 a.2.1 a.2.2 h₁.2.2.1 : HalfIntSym2Pos) =
            mk b.1 b.2.1 b.2.2 h₂.2.2.1 := by
          have := ha.trans hb.symm
          exact congrArg Prod.fst this
        rcases a with ⟨an, ar, am⟩
        rcases b with ⟨bn, br, bm⟩
        have h1 : an = bn := congrArg HalfIntSym2Pos.n hp
        have h2 : ar = br := congrArg HalfIntSym2Pos.r hp
        have h3 : am = bm := congrArg HalfIntSym2Pos.m hp
        subst h1; subst h2; subst h3; rfl
      · simp at hb
      · simp at ha
      · simp at ha)

/-- Membership in `T.antidiagonal` is equivalent to `p.1 + p.2 = T`. -/
@[simp]
theorem mem_antidiagonal {T : HalfIntSym2Pos} {p : HalfIntSym2Pos × HalfIntSym2Pos} :
    p ∈ T.antidiagonal ↔ p.1 + p.2 = T := by
  unfold antidiagonal
  rw [Finset.mem_filterMap]
  constructor
  · rintro ⟨t, -, ht⟩
    split_ifs at ht with h
    · simp only [Option.some.injEq] at ht
      subst ht
      ext
      · exact Nat.add_sub_of_le h.1
      · change t.2.1 + (T.r - t.2.1) = T.r
        ring
      · exact Nat.add_sub_of_le h.2.1
  · intro hsum
    have hn_eq : p.1.n + p.2.n = T.n := congrArg HalfIntSym2Pos.n hsum
    have hr_eq : p.1.r + p.2.r = T.r := congrArg HalfIntSym2Pos.r hsum
    have hm_eq : p.1.m + p.2.m = T.m := congrArg HalfIntSym2Pos.m hsum
    have hn : p.1.n ≤ T.n := by omega
    have hm : p.1.m ≤ T.m := by omega
    have hp2n : T.n - p.1.n = p.2.n := by omega
    have hp2r : T.r - p.1.r = p.2.r := by linarith
    have hp2m : T.m - p.1.m = p.2.m := by omega
    refine ⟨(p.1.n, p.1.r, p.1.m), ?_, ?_⟩
    · have hr : -(2 * ((T.n + T.m : ℕ) : ℤ)) ≤ p.1.r ∧ p.1.r ≤ 2 * ((T.n + T.m : ℕ) : ℤ) := by
        have h1 := p.1.abs_r_le
        have hle : (2 * ((p.1.n + p.1.m : ℕ) : ℤ)) ≤ 2 * ((T.n + T.m : ℕ) : ℤ) := by
          omega
        exact ⟨by linarith, by linarith⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hr, Finset.mem_range.mpr (Nat.lt_succ_of_le hm)⟩⟩
    · have hcond : p.1.n ≤ T.n ∧ p.1.m ≤ T.m ∧ p.1.r ^ 2 ≤ 4 * (p.1.n : ℤ) * (p.1.m : ℤ) ∧
          (T.r - p.1.r) ^ 2 ≤ 4 * ((T.n - p.1.n : ℕ) : ℤ) * ((T.m - p.1.m : ℕ) : ℤ) :=
        ⟨hn, hm, p.1.r_sq_le, by rw [hp2n, hp2r, hp2m]; exact p.2.r_sq_le⟩
      rw [dite_eq_left hcond]
      congr 1
      apply Prod.ext
      · rfl
      · ext
        · exact hp2n
        · exact hp2r
        · exact hp2m

/-- The antidiagonal of `0` is the singleton `{(0, 0)}`. -/
@[simp]
theorem antidiagonal_zero : (0 : HalfIntSym2Pos).antidiagonal = {(0, 0)} := by
  ext ⟨a, b⟩
  simp [mem_antidiagonal, add_eq_zero_iff]

end HalfIntSym2Pos

/-! ### 2. Formal Genus-$2$ Siegel $q$-Expansions and Boundary Homomorphisms -/

/-- Formal genus-$2$ Siegel $q$-expansion $\sum_{T \in \Lambda_2^+} a(T; F) q^T$ with coefficients
in a commutative ring $R$. -/
@[ext]
structure SiegelQExp (R : Type*) where
  /-- Fourier coefficient $a(T; F) \in R$ indexed by $T \in \Lambda_2^+$. -/
  coeff : HalfIntSym2Pos → R

namespace SiegelQExp

variable {R S : Type*}

section CommRingInst

variable [CommRing R]

/-- Constant formal genus-$2$ Siegel $q$-expansion $c \cdot q^0$. -/
@[expose]
def C (c : R) : SiegelQExp R :=
  ⟨fun T ↦ if T = 0 then c else 0⟩

@[simp]
theorem coeff_C (c : R) (T : HalfIntSym2Pos) :
    (C c).coeff T = if T = 0 then c else 0 :=
  rfl

theorem coeff_C_zero (c : R) : (C c).coeff 0 = c := by
  simp

/-- Cauchy convolution multiplication on `SiegelQExp R`. -/
@[expose]
def mul (F G : SiegelQExp R) : SiegelQExp R :=
  ⟨fun T ↦ ∑ p ∈ T.antidiagonal, F.coeff p.1 * G.coeff p.2⟩

instance instZero : Zero (SiegelQExp R) := ⟨⟨fun _ ↦ 0⟩⟩

instance instOne : One (SiegelQExp R) := ⟨C 1⟩

instance instAdd : Add (SiegelQExp R) := ⟨fun F G ↦ ⟨fun T ↦ F.coeff T + G.coeff T⟩⟩

instance instNeg : Neg (SiegelQExp R) := ⟨fun F ↦ ⟨fun T ↦ -F.coeff T⟩⟩

instance instSub : Sub (SiegelQExp R) := ⟨fun F G ↦ ⟨fun T ↦ F.coeff T - G.coeff T⟩⟩

instance instMul : Mul (SiegelQExp R) := ⟨mul⟩

instance instSMul {A : Type*} [SMul A R] : SMul A (SiegelQExp R) :=
  ⟨fun c F ↦ ⟨fun T ↦ c • F.coeff T⟩⟩

@[simp] theorem coeff_zero (T : HalfIntSym2Pos) : (0 : SiegelQExp R).coeff T = 0 := rfl

@[simp] theorem coeff_one (T : HalfIntSym2Pos) :
    (1 : SiegelQExp R).coeff T = if T = 0 then 1 else 0 := rfl

@[simp] theorem coeff_add (F G : SiegelQExp R) (T : HalfIntSym2Pos) :
    (F + G).coeff T = F.coeff T + G.coeff T := rfl

@[simp] theorem coeff_neg (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (-F).coeff T = -F.coeff T := rfl

@[simp] theorem coeff_sub (F G : SiegelQExp R) (T : HalfIntSym2Pos) :
    (F - G).coeff T = F.coeff T - G.coeff T := rfl

@[simp] theorem coeff_smul (c : R) (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (c • F).coeff T = c * F.coeff T := rfl

/-- Coefficient formula for Cauchy convolution multiplication. -/
theorem coeff_mul (F G : SiegelQExp R) (T : HalfIntSym2Pos) :
    (F * G).coeff T = ∑ p ∈ T.antidiagonal, F.coeff p.1 * G.coeff p.2 :=
  rfl

private theorem mul_assoc_aux (F G H : SiegelQExp R) (T : HalfIntSym2Pos) :
    ((F * G) * H).coeff T = (F * (G * H)).coeff T := by
  simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y ↦ ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, HalfIntSym2Pos.mem_antidiagonal] at hx ⊢
    exact ⟨by rw [← add_assoc, hx.2, hx.1], trivial⟩
  · intro y hy
    simp only [Finset.mem_sigma, HalfIntSym2Pos.mem_antidiagonal] at hy ⊢
    exact ⟨by rw [add_assoc, hy.2, hy.1], trivial⟩
  · intro x hx
    simp only [Finset.mem_sigma, HalfIntSym2Pos.mem_antidiagonal] at hx
    ext <;> simp [hx.2]
  · intro y hy
    simp only [Finset.mem_sigma, HalfIntSym2Pos.mem_antidiagonal] at hy
    ext <;> simp [hy.2]
  · intro x _
    exact mul_assoc _ _ _

private theorem mul_comm_aux (F G : SiegelQExp R) (T : HalfIntSym2Pos) :
    (F * G).coeff T = (G * F).coeff T := by
  simp only [coeff_mul]
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [HalfIntSym2Pos.mem_antidiagonal] at hp ⊢
    exact add_comm p.2 p.1 ▸ hp
  · intro p hp
    rw [HalfIntSym2Pos.mem_antidiagonal] at hp ⊢
    exact add_comm p.2 p.1 ▸ hp
  · intro p _; exact Prod.swap_swap p
  · intro p _; exact Prod.swap_swap p
  · intro p _; exact mul_comm _ _

instance instCommRing : CommRing (SiegelQExp R) where
  add_assoc F G H := by ext T; exact add_assoc _ _ _
  zero_add F := by ext T; exact zero_add _
  add_zero F := by ext T; exact add_zero _
  nsmul n F := n • F
  nsmul_zero F := by ext T; exact zero_nsmul _
  nsmul_succ n F := by ext T; exact succ_nsmul _ _
  zsmul z F := z • F
  zsmul_zero' F := by ext T; exact zero_zsmul _
  zsmul_succ' n F := by ext T; exact SubNegMonoid.zsmul_succ' n (F.coeff T)
  zsmul_neg' n F := by ext T; exact SubNegMonoid.zsmul_neg' n (F.coeff T)
  neg_add_cancel F := by ext T; exact neg_add_cancel _
  add_comm F G := by ext T; exact add_comm _ _
  sub_eq_add_neg F G := by ext T; exact sub_eq_add_neg _ _
  left_distrib F G H := by
    ext T
    simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib F G H := by
    ext T
    simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]
  zero_mul F := by ext T; simp [coeff_mul]
  mul_zero F := by ext T; simp [coeff_mul]
  mul_assoc F G H := by ext T; exact mul_assoc_aux F G H T
  one_mul F := by
    ext T
    rw [coeff_mul, Finset.sum_eq_single (0, T)]
    · simp
    · intro p hp hne
      by_cases h1 : p.1 = 0
      · exfalso
        rw [HalfIntSym2Pos.mem_antidiagonal, h1, zero_add] at hp
        exact hne (Prod.ext h1 hp)
      · simp [h1]
    · intro hmem
      exact False.elim (hmem (HalfIntSym2Pos.mem_antidiagonal.mpr (zero_add T)))
  mul_one F := by
    ext T
    rw [mul_comm_aux, coeff_mul, Finset.sum_eq_single (0, T)]
    · simp
    · intro p hp hne
      by_cases h1 : p.1 = 0
      · exfalso
        rw [HalfIntSym2Pos.mem_antidiagonal, h1, zero_add] at hp
        exact hne (Prod.ext h1 hp)
      · simp [h1]
    · intro hmem
      exact False.elim (hmem (HalfIntSym2Pos.mem_antidiagonal.mpr (zero_add T)))
  mul_comm F G := by ext T; exact mul_comm_aux F G T

/-- Scalar multiplication by `C c` equals `c • F`. -/
theorem C_mul (c : R) (F : SiegelQExp R) : C c * F = c • F := by
  ext T
  rw [coeff_mul, Finset.sum_eq_single (0, T)]
  · simp
  · intro p hp hne
    by_cases h1 : p.1 = 0
    · exfalso
      rw [HalfIntSym2Pos.mem_antidiagonal, h1, zero_add] at hp
      exact hne (Prod.ext h1 hp)
    · simp [h1]
  · intro hmem
    exact False.elim (hmem (HalfIntSym2Pos.mem_antidiagonal.mpr (zero_add T)))

/-- Constant-expansion ring homomorphism $R \to R\llbracket \Lambda_2^+ \rrbracket$. -/
@[expose]
def CRingHom : R →+* SiegelQExp R where
  toFun := C
  map_one' := rfl
  map_mul' a b := by
    rw [C_mul]
    ext T
    by_cases hT : T = 0 <;> simp [hT]
  map_zero' := by ext T; simp
  map_add' a b := by
    ext T
    by_cases hT : T = 0 <;> simp [hT]

instance instAlgebra : Algebra R (SiegelQExp R) where
  algebraMap := CRingHom
  commutes' c F := mul_comm (C c) F
  smul_def' c F := (C_mul c F).symm

@[simp]
theorem algebraMap_apply (c : R) : algebraMap R (SiegelQExp R) c = C c :=
  rfl

/-- Coefficient extraction at $T \in \Lambda_2^+$ as an $R$-linear map. -/
@[expose]
def coeffLin (T : HalfIntSym2Pos) : SiegelQExp R →ₗ[R] R where
  toFun F := F.coeff T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coeffLin_apply (T : HalfIntSym2Pos) (F : SiegelQExp R) :
    coeffLin T F = F.coeff T :=
  rfl

/-- Finite sum of coefficients commutes with `coeff`. -/
@[simp]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SiegelQExp R) (T : HalfIntSym2Pos) :
    (∑ i ∈ s, f i).coeff T = ∑ i ∈ s, (f i).coeff T :=
  map_sum (coeffLin T) f s

/-- Klingen boundary constant-term homomorphism $\Phi_1 : R\llbracket \Lambda_2^+ \rrbracket \to
R\llbracket q_1 \rrbracket$, sending $F$ to $\sum_{n \ge 0} a(\mathrm{diag}(n, 0); F) q_1^n$. -/
@[expose]
def phi1 : SiegelQExp R →ₐ[R] PowerSeries R where
  toFun F := PowerSeries.mk fun n ↦ F.coeff (HalfIntSym2Pos.klingenDiag n)
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · have hk : HalfIntSym2Pos.klingenDiag n ≠ 0 := fun h ↦
        hn (HalfIntSym2Pos.klingenDiag_injective h)
      simp [hn, hk]
  map_mul' F G := by
    ext n
    simp only [PowerSeries.coeff_mk, coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_nbij'
      (fun p ↦ (p.1.n, p.2.n))
      (fun q ↦ (HalfIntSym2Pos.klingenDiag q.1, HalfIntSym2Pos.klingenDiag q.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [HalfIntSym2Pos.mem_antidiagonal] at hp
      rw [Finset.mem_antidiagonal]
      exact congrArg HalfIntSym2Pos.n hp
    · intro q hq
      rw [Finset.mem_antidiagonal] at hq
      rw [HalfIntSym2Pos.mem_antidiagonal, ← HalfIntSym2Pos.klingenDiag_add, hq]
    · intro p hp
      rw [HalfIntSym2Pos.mem_antidiagonal] at hp
      have hm : p.1.m + p.2.m = 0 := congrArg HalfIntSym2Pos.m hp
      have hm1 : p.1.m = 0 := (Nat.add_eq_zero_iff.mp hm).1
      have hm2 : p.2.m = 0 := (Nat.add_eq_zero_iff.mp hm).2
      exact Prod.ext (HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero hm1).symm
        (HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero hm2).symm
    · intro q _; rfl
    · intro p hp
      rw [HalfIntSym2Pos.mem_antidiagonal] at hp
      have hm : p.1.m + p.2.m = 0 := congrArg HalfIntSym2Pos.m hp
      have hm1 : p.1.m = 0 := (Nat.add_eq_zero_iff.mp hm).1
      have hm2 : p.2.m = 0 := (Nat.add_eq_zero_iff.mp hm).2
      rw [← HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero hm1,
        ← HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero hm2]
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp
  commutes' c := by
    ext n
    simp only [algebraMap_apply, PowerSeries.coeff_mk, coeff_C, PowerSeries.algebraMap_apply]
    by_cases hn : n = 0
    · subst hn; simp
    · have hk : HalfIntSym2Pos.klingenDiag n ≠ 0 := fun h ↦
        hn (HalfIntSym2Pos.klingenDiag_injective h)
      simp [hn, hk, PowerSeries.coeff_C]

/-- Coefficient formula for the Klingen operator $\Phi_1$. -/
@[simp]
theorem coeff_phi1 (F : SiegelQExp R) (n : ℕ) :
    PowerSeries.coeff n (phi1 F) = F.coeff (HalfIntSym2Pos.klingenDiag n) := by
  change PowerSeries.coeff n (PowerSeries.mk fun k ↦ F.coeff (HalfIntSym2Pos.klingenDiag k)) = _
  exact PowerSeries.coeff_mk n _

/-- Siegel zero-dimensional cusp constant-term homomorphism $\Phi_0 : R\llbracket \Lambda_2^+
\rrbracket \to R$, extracting $a(0; F)$. -/
@[expose]
def phi0 : SiegelQExp R →ₐ[R] R where
  toFun F := F.coeff 0
  map_one' := by simp
  map_mul' F G := by simp [coeff_mul]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by simp

@[simp]
theorem phi0_apply (F : SiegelQExp R) : phi0 F = F.coeff 0 :=
  rfl

/-- Functorial transitivity of boundary constant-term maps: $\Phi_{\mathrm{GL}_2} \circ \Phi_1 =
\Phi_0$. -/
@[simp]
theorem constantCoeff_phi1 (F : SiegelQExp R) :
    PowerSeries.constantCoeff (phi1 F) = phi0 F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_phi1, HalfIntSym2Pos.klingenDiag_zero,
    phi0_apply]

/-- $m$-th Fourier--Jacobi coefficient indexed by $(n, r) \in \mathbb{N} \times \mathbb{Z}$,
vanishing outside $r^2 \le 4 n m$. -/
@[expose]
def fourierJacobiCoeff (F : SiegelQExp R) (m n : ℕ) (r : ℤ) : R :=
  if h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) then F.coeff (HalfIntSym2Pos.mk n r m h) else 0

/-- The $0$-th Fourier--Jacobi coefficient is supported on $r = 0$ and recovers $\Phi_1(F)$. -/
theorem fourierJacobiCoeff_zero (F : SiegelQExp R) (n : ℕ) (r : ℤ) :
    fourierJacobiCoeff F 0 n r =
      if r = 0 then PowerSeries.coeff n (phi1 F) else 0 := by
  unfold fourierJacobiCoeff
  by_cases hr : r = 0
  · subst hr
    simp [HalfIntSym2Pos.klingenDiag]
  · simp [hr]

/-- Cuspidality predicate on formal genus-$2$ Siegel $q$-expansions: all degenerate boundary
coefficients ($4 n m - r^2 = 0$) vanish. -/
@[expose]
def IsCuspidal (F : SiegelQExp R) : Prop :=
  ∀ T : HalfIntSym2Pos, ¬ T.IsPosDef → F.coeff T = 0

/-- Every cuspidal expansion lies in the kernel of the Klingen boundary map $\Phi_1$. -/
theorem phi1_eq_zero_of_isCuspidal {F : SiegelQExp R} (hF : IsCuspidal F) :
    phi1 F = 0 := by
  ext n
  simp only [coeff_phi1, map_zero]
  exact hF (HalfIntSym2Pos.klingenDiag n) (HalfIntSym2Pos.not_isPosDef_klingenDiag n)

/-- Every cuspidal expansion lies in the kernel of the Siegel constant-term map $\Phi_0$. -/
theorem phi0_eq_zero_of_isCuspidal {F : SiegelQExp R} (hF : IsCuspidal F) :
    phi0 F = 0 := by
  rw [← constantCoeff_phi1, phi1_eq_zero_of_isCuspidal hF, map_zero]

/-- Cuspidality is closed under $R$-linear combinations. -/
theorem isCuspidal_smul {F : SiegelQExp R} (c : R) (hF : IsCuspidal F) :
    IsCuspidal (c • F) := fun T hT ↦ by
  simp [hF T hT]

/-- Cuspidality is closed under addition. -/
theorem isCuspidal_add {F G : SiegelQExp R} (hF : IsCuspidal F) (hG : IsCuspidal G) :
    IsCuspidal (F + G) := fun T hT ↦ by
  simp [hF T hT, hG T hT]

end CommRingInst

/-! ### 3. Base Change and the Arithmetic $q$-Expansion RingHom / Submodule Principle -/

section BaseChange

variable [CommRing R] [CommRing S]

/-- Coefficientwise base-change ring homomorphism `map f : SiegelQExp R →+* SiegelQExp S`. -/
@[expose]
def map (f : R →+* S) : SiegelQExp R →+* SiegelQExp S where
  toFun F := ⟨fun T ↦ f (F.coeff T)⟩
  map_one' := by
    ext T
    by_cases hT : T = 0 <;> simp [hT]
  map_mul' F G := by
    ext T
    simp [coeff_mul, map_sum, map_mul]
  map_zero' := by ext T; simp
  map_add' F G := by ext T; simp

@[simp]
theorem coeff_map (f : R →+* S) (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (map f F).coeff T = f (F.coeff T) :=
  rfl

/-- Base change commutes with constant expansions `C`. -/
@[simp]
theorem map_C (f : R →+* S) (c : R) : map f (C c) = C (f c) := by
  ext T
  by_cases hT : T = 0 <;> simp [hT]

/-- Base change commutes with the Klingen boundary homomorphism $\Phi_1$. -/
theorem phi1_map (f : R →+* S) (F : SiegelQExp R) :
    phi1 (map f F) = PowerSeries.map f (phi1 F) := by
  ext n
  simp

/-- Base change commutes with the Siegel constant-term homomorphism $\Phi_0$. -/
@[simp]
theorem phi0_map (f : R →+* S) (F : SiegelQExp R) :
    phi0 (map f F) = f (phi0 F) :=
  rfl

/-- Kernel of coefficientwise reduction modulo an ideal $I \subseteq R$. -/
@[expose]
def qExpIdeal (I : Ideal R) : Ideal (SiegelQExp R) :=
  RingHom.ker (map (Ideal.Quotient.mk I))

/-- **$q$-Expansion Ideal Congruence Principle**: $F \equiv 0 \pmod{I}$ in
$R\llbracket \Lambda_2^+ \rrbracket$ if and only if every Fourier coefficient $a(T; F)$ lies in
$I$. -/
theorem mem_qExpIdeal_iff (I : Ideal R) (F : SiegelQExp R) :
    F ∈ qExpIdeal I ↔ ∀ T : HalfIntSym2Pos, F.coeff T ∈ I := by
  simp only [qExpIdeal, RingHom.mem_ker, SiegelQExp.ext_iff, funext_iff, coeff_map, coeff_zero,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Coefficientwise congruence equivalence modulo $I$. -/
theorem map_quotientMk_eq_iff (I : Ideal R) (F G : SiegelQExp R) :
    map (Ideal.Quotient.mk I) F = map (Ideal.Quotient.mk I) G ↔
      ∀ T : HalfIntSym2Pos, F.coeff T - G.coeff T ∈ I := by
  rw [← sub_eq_zero, ← map_sub]
  exact mem_qExpIdeal_iff I (F - G)

/-- **$q$-Expansion RingHom Integrality Principle for Finitely Generated Ideals**: when $I$ is
finitely generated, the coefficientwise ideal `qExpIdeal I` equals the extended ideal
$I \cdot R\llbracket \Lambda_2^+ \rrbracket$. -/
theorem qExpIdeal_eq_map_of_fg {I : Ideal R} (hI : I.FG) :
    qExpIdeal I = Ideal.map (algebraMap R (SiegelQExp R)) I := by
  apply le_antisymm
  · intro F hF
    rw [mem_qExpIdeal_iff] at hF
    rcases hI with ⟨s, hs⟩
    have hrep : ∀ T : HalfIntSym2Pos, ∃ g : R → R, ∑ x ∈ s, g x * x = F.coeff T := by
      intro T
      have hmem : F.coeff T ∈ Ideal.span (s : Set R) := hs ▸ hF T
      rw [Submodule.mem_span_finset] at hmem
      rcases hmem with ⟨g, -, hg⟩
      exact ⟨g, by simpa [smul_eq_mul] using hg⟩
    choose g hg using hrep
    have hF_eq : F = ∑ x ∈ s, algebraMap R (SiegelQExp R) x * ⟨fun T ↦ g T x⟩ := by
      ext T
      rw [coeff_sum]
      refine (hg T).symm.trans ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [algebraMap_apply, C_mul, coeff_smul, mul_comm]
    rw [hF_eq]
    refine Submodule.sum_mem _ fun x hx ↦ Ideal.mul_mem_right _ _ ?_
    exact Ideal.mem_map_of_mem _ (hs ▸ Ideal.subset_span hx)
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc
    rw [Ideal.mem_comap, mem_qExpIdeal_iff]
    intro T
    by_cases hT : T = 0
    · subst hT; simpa using hc
    · simp [hT]

/-- **$q$-Expansion Submodule Integrality Principle**: for any finitely generated ideal
$I \subseteq R$, `qExpIdeal I` coincides with the $R$-submodule
$I \cdot R\llbracket \Lambda_2^+ \rrbracket$. -/
theorem qExpIdeal_eq_smul_top_of_fg {I : Ideal R} (hI : I.FG) :
    (qExpIdeal I).restrictScalars R = I • (⊤ : Submodule R (SiegelQExp R)) := by
  have h1 := qExpIdeal_eq_map_of_fg hI
  ext F
  change F ∈ qExpIdeal I ↔ F ∈ I • (⊤ : Submodule R (SiegelQExp R))
  rw [h1, Ideal.map]
  constructor
  · intro hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨c, hc, rfl⟩
      have h1 : algebraMap R (SiegelQExp R) c = c • (1 : SiegelQExp R) := by
        rw [Algebra.smul_def, mul_one]
      rw [h1]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro G x _ hx
      rw [smul_eq_mul]
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro c hc H _
        have hG : G * (c • H) = c • (G * H) := by rw [mul_smul_comm]
        rw [hG]
        exact Submodule.smul_mem_smul hc Submodule.mem_top
      · intro u v hu hv
        rw [mul_add]
        exact Submodule.add_mem _ hu hv
  · intro hF
    refine Submodule.smul_induction_on hF ?_ ?_
    · intro c hc G _
      rw [Algebra.smul_def, mul_comm]
      exact Ideal.mul_mem_left _ G (Ideal.subset_span ⟨c, hc, rfl⟩)
    · intro u v hu hv
      exact Ideal.add_mem _ hu hv

/-- Over any Noetherian ring (in particular, any Dedekind domain $\mathcal{O}_K$), every ideal
$I \subseteq R$ satisfies the $q$-expansion RingHom integrality principle. -/
theorem qExpIdeal_eq_map_noetherian [IsNoetherianRing R] (I : Ideal R) :
    qExpIdeal I = Ideal.map (algebraMap R (SiegelQExp R)) I :=
  qExpIdeal_eq_map_of_fg (IsNoetherian.noetherian I)

/-- Subring of $R$-valued formal Siegel $q$-expansions whose Fourier coefficients lie in a
subring $A \subseteq R$. -/
@[expose]
def integralSubring (A : Subring R) : Subring (SiegelQExp R) where
  carrier := {F | ∀ T : HalfIntSym2Pos, F.coeff T ∈ A}
  mul_mem' {F G} hF hG T := A.sum_mem fun p _ ↦ A.mul_mem (hF p.1) (hG p.2)
  one_mem' T := by
    by_cases hT : T = 0
    · subst hT; simp
    · simp [hT]
  add_mem' {F G} hF hG T := A.add_mem (hF T) (hG T)
  zero_mem' _ := A.zero_mem
  neg_mem' {F} hF T := A.neg_mem (hF T)

/-- Canonical ring isomorphism $A\llbracket \Lambda_2^+ \rrbracket \simeq
\{F \in R\llbracket \Lambda_2^+ \rrbracket \mid \forall T, a(T; F) \in A\}$. -/
@[expose]
def integralSubringEquiv (A : Subring R) : SiegelQExp A ≃+* integralSubring A where
  toFun F := ⟨map A.subtype F, fun T ↦ (F.coeff T).2⟩
  invFun G := ⟨fun T ↦ ⟨G.1.coeff T, G.2 T⟩⟩
  left_inv F := by ext T; rfl
  right_inv G := by ext T; rfl
  map_mul' F G := by
    apply Subtype.ext
    exact (map A.subtype).map_mul F G
  map_add' F G := by
    apply Subtype.ext
    exact (map A.subtype).map_add F G

/-- Submodule $q$-expansion integrality principle for any module $M$ equipped with an $R$-linear
$q$-expansion map `qExp : M →ₗ[R] SiegelQExp R`. -/
theorem linearMap_qExp_mod_eq_zero_iff {M : Type*} [AddCommGroup M] [Module R M]
    (qExp : M →ₗ[R] SiegelQExp R) (I : Ideal R) (x : M) :
    map (Ideal.Quotient.mk I) (qExp x) = 0 ↔ ∀ T : HalfIntSym2Pos, (qExp x).coeff T ∈ I :=
  mem_qExpIdeal_iff I (qExp x)

end BaseChange

end SiegelQExp

/-! ### 5. Lattice Matrix Transformations and $\mathrm{SL}_2(\mathbb{Z})$-Congruence Action -/

section LatticeTransformations

/-- Sheared upper-left entry $n + c r + c^2 m$ attached to $U_c = \bigl(\begin{smallmatrix} 1 & 0
\\ c & 1 \end{smallmatrix}\bigr)$ on $T = (n, r, m) \in \Lambda_2^+$. -/
@[expose]
def shearN (c : ℤ) (T : HalfIntSym2Pos) : ℤ :=
  (T.n : ℤ) + c * T.r + c ^ 2 * (T.m : ℤ)

/-- Defining formula for `shearN c T`. -/
theorem shearN_eq (c : ℤ) (T : HalfIntSym2Pos) :
    shearN c T = (T.n : ℤ) + c * T.r + c ^ 2 * (T.m : ℤ) := rfl

/-- Nonnegativity of `shearN c T` for all $c \in \mathbb{Z}$ and $T \in \Lambda_2^+$. -/
theorem shearN_nonneg (c : ℤ) (T : HalfIntSym2Pos) : 0 ≤ shearN c T := by
  unfold shearN
  by_cases hm : T.m = 0
  · rw [hm, HalfIntSym2Pos.r_eq_zero_of_m_eq_zero hm]; simp
  · have hm_pos : (0 : ℤ) < T.m := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hdisc : 0 ≤ 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 := by linarith [T.r_sq_le]
    have hsq : 0 ≤ (T.r + 2 * c * (T.m : ℤ)) ^ 2 := sq_nonneg _
    have hmul : 0 ≤ 4 * (T.m : ℤ) * ((T.n : ℤ) + c * T.r + c ^ 2 * (T.m : ℤ)) := by nlinarith
    nlinarith

/-- Matrix scaling $T \mapsto q T$ on $\Lambda_2^+$. -/
@[expose]
def scaleMat (q : ℕ) (T : HalfIntSym2Pos) : HalfIntSym2Pos :=
  HalfIntSym2Pos.mk (q * T.n) ((q : ℤ) * T.r) (q * T.m) (by
    have h := T.r_sq_le; push_cast; nlinarith [sq_nonneg (q : ℤ)])

@[simp] theorem scaleMat_n (q : ℕ) (T : HalfIntSym2Pos) : (scaleMat q T).n = q * T.n := rfl

@[simp] theorem scaleMat_r (q : ℕ) (T : HalfIntSym2Pos) : (scaleMat q T).r = (q : ℤ) * T.r := rfl

@[simp] theorem scaleMat_m (q : ℕ) (T : HalfIntSym2Pos) : (scaleMat q T).m = q * T.m := rfl

/-- Scaling by $q > 0$ is injective on $\Lambda_2^+$. -/
theorem scaleMat_injective {q : ℕ} (hq : 0 < q) : Function.Injective (scaleMat q) := by
  intro T₁ T₂ h
  ext
  · exact Nat.eq_of_mul_eq_mul_left hq (congrArg HalfIntSym2Pos.n h)
  · exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hq.ne') (congrArg HalfIntSym2Pos.r h)
  · exact Nat.eq_of_mul_eq_mul_left hq (congrArg HalfIntSym2Pos.m h)

/-- Discriminant of `scaleMat q T` equals $q^2 \cdot \mathrm{disc}_4(T)$. -/
theorem disc4_scaleMat (q : ℕ) (T : HalfIntSym2Pos) :
    (scaleMat q T).disc4 = q ^ 2 * T.disc4 := by
  have h : ((scaleMat q T).disc4 : ℤ) = ((q ^ 2 * T.disc4 : ℕ) : ℤ) := by
    rw [HalfIntSym2Pos.disc4_cast, Nat.cast_mul, Nat.cast_pow, HalfIntSym2Pos.disc4_cast,
      scaleMat_n, scaleMat_r, scaleMat_m]
    push_cast; ring
  exact Int.natCast_inj.mp h

/-- Upper Klingen-line transformation $(n, r, m) \mapsto (q n, r, m / q)$ when $q \mid m$. -/
@[expose]
def divMMat (q : ℕ) (T : HalfIntSym2Pos) (hm : q ∣ T.m) : HalfIntSym2Pos :=
  HalfIntSym2Pos.mk (q * T.n) T.r (T.m / q) (by
    have hqmul : q * (T.m / q) = T.m := Nat.mul_div_cancel' hm
    have hnat : q * T.n * (T.m / q) = T.n * T.m := by
      calc q * T.n * (T.m / q) = T.n * (q * (T.m / q)) := by ring
        _ = T.n * T.m := by rw [hqmul]
    have hcast : ((q * T.n * (T.m / q) : ℕ) : ℤ) = ((T.n * T.m : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast at hcast ⊢
    linarith [T.r_sq_le])

@[simp] theorem divMMat_n (q : ℕ) (T : HalfIntSym2Pos) (hm : q ∣ T.m) :
    (divMMat q T hm).n = q * T.n := rfl

@[simp] theorem divMMat_r (q : ℕ) (T : HalfIntSym2Pos) (hm : q ∣ T.m) :
    (divMMat q T hm).r = T.r := rfl

@[simp] theorem divMMat_m (q : ℕ) (T : HalfIntSym2Pos) (hm : q ∣ T.m) :
    (divMMat q T hm).m = T.m / q := rfl

/-- `divMMat` preserves `disc4` identically. -/
theorem disc4_divMMat (q : ℕ) (T : HalfIntSym2Pos) (hm : q ∣ T.m) :
    (divMMat q T hm).disc4 = T.disc4 := by
  have hqmul : q * (T.m / q) = T.m := Nat.mul_div_cancel' hm
  have h : ((divMMat q T hm).disc4 : ℤ) = (T.disc4 : ℤ) := by
    rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.disc4_cast, divMMat_n, divMMat_r, divMMat_m]
    have hnat : q * T.n * (T.m / q) = T.n * T.m := by
      calc q * T.n * (T.m / q) = T.n * (q * (T.m / q)) := by ring
        _ = T.n * T.m := by rw [hqmul]
    have hcast : ((q * T.n * (T.m / q) : ℕ) : ℤ) = ((T.n * T.m : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast at hcast ⊢
    linarith
  exact Int.natCast_inj.mp h

/-- Affine Klingen-line transformation $(n, r, m) \mapsto ((n + c r + c^2 m)/q, r + 2 c m, q m)$
when $q \mid (n + c r + c^2 m)$. -/
@[expose]
def shearDivNMat {q : ℕ} (hq : 0 < q) (c : ℕ) (T : HalfIntSym2Pos)
    (hc : (q : ℤ) ∣ shearN c T) : HalfIntSym2Pos :=
  HalfIntSym2Pos.mk (shearN c T / (q : ℤ)).toNat (T.r + 2 * (c : ℤ) * (T.m : ℤ)) (q * T.m) (by
    have hnn : 0 ≤ shearN c T / (q : ℤ) :=
      Int.ediv_nonneg (shearN_nonneg c T) (Int.natCast_nonneg q)
    have hcast : (((shearN c T / (q : ℤ)).toNat : ℕ) : ℤ) = shearN c T / (q : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hmul : (q : ℤ) * (shearN c T / (q : ℤ)) = shearN c T := Int.mul_ediv_cancel' hc
    rw [hcast]; push_cast
    have h4 : 4 * (shearN c T / (q : ℤ)) * ((q : ℤ) * (T.m : ℤ)) =
        4 * shearN c T * (T.m : ℤ) := by
      calc 4 * (shearN c T / (q : ℤ)) * ((q : ℤ) * (T.m : ℤ))
          = 4 * ((q : ℤ) * (shearN c T / (q : ℤ))) * (T.m : ℤ) := by ring
        _ = 4 * shearN c T * (T.m : ℤ) := by rw [hmul]
    rw [h4]; unfold shearN; have _ := hq; linarith [T.r_sq_le])

@[simp] theorem shearDivNMat_n {q : ℕ} (hq : 0 < q) (c : ℕ) (T : HalfIntSym2Pos)
    (hc : (q : ℤ) ∣ shearN c T) :
    (shearDivNMat hq c T hc).n = (shearN c T / (q : ℤ)).toNat := rfl

@[simp] theorem shearDivNMat_r {q : ℕ} (hq : 0 < q) (c : ℕ) (T : HalfIntSym2Pos)
    (hc : (q : ℤ) ∣ shearN c T) :
    (shearDivNMat hq c T hc).r = T.r + 2 * (c : ℤ) * (T.m : ℤ) := rfl

@[simp] theorem shearDivNMat_m {q : ℕ} (hq : 0 < q) (c : ℕ) (T : HalfIntSym2Pos)
    (hc : (q : ℤ) ∣ shearN c T) :
    (shearDivNMat hq c T hc).m = q * T.m := rfl

/-- `shearDivNMat` preserves `disc4` identically. -/
theorem disc4_shearDivNMat {q : ℕ} (hq : 0 < q) (c : ℕ) (T : HalfIntSym2Pos)
    (hc : (q : ℤ) ∣ shearN c T) :
    (shearDivNMat hq c T hc).disc4 = T.disc4 := by
  have hnn : 0 ≤ shearN c T / (q : ℤ) :=
    Int.ediv_nonneg (shearN_nonneg c T) (Int.natCast_nonneg q)
  have hcast : (((shearN c T / (q : ℤ)).toNat : ℕ) : ℤ) = shearN c T / (q : ℤ) :=
    Int.toNat_of_nonneg hnn
  have hmul : (q : ℤ) * (shearN c T / (q : ℤ)) = shearN c T := Int.mul_ediv_cancel' hc
  have h : ((shearDivNMat hq c T hc).disc4 : ℤ) = (T.disc4 : ℤ) := by
    rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.disc4_cast, shearDivNMat_n, shearDivNMat_r,
      shearDivNMat_m, hcast]
    push_cast
    have h4 : 4 * (shearN c T / (q : ℤ)) * ((q : ℤ) * (T.m : ℤ)) =
        4 * shearN c T * (T.m : ℤ) := by
      calc 4 * (shearN c T / (q : ℤ)) * ((q : ℤ) * (T.m : ℤ))
          = 4 * ((q : ℤ) * (shearN c T / (q : ℤ))) * (T.m : ℤ) := by ring
        _ = 4 * shearN c T * (T.m : ℤ) := by rw [hmul]
    rw [h4]; unfold shearN; ring
  exact Int.natCast_inj.mp h

/-- Matrix division $T \mapsto T / q$ on $\Lambda_2^+$ when $q \mid n, r, m$. -/
@[expose]
def divAllMat {q : ℕ} (hq : 0 < q) (T : HalfIntSym2Pos)
    (hn : q ∣ T.n) (hr : (q : ℤ) ∣ T.r) (hm : q ∣ T.m) : HalfIntSym2Pos :=
  HalfIntSym2Pos.mk (T.n / q) (T.r / (q : ℤ)) (T.m / q) (by
    have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr hq
    have hqn : ((T.n / q : ℕ) : ℤ) * (q : ℤ) = (T.n : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hn
    have hqm : ((T.m / q : ℕ) : ℤ) * (q : ℤ) = (T.m : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hm
    have hqr : (T.r / (q : ℤ)) * (q : ℤ) = T.r := Int.ediv_mul_cancel hr
    have hmul : (T.r / (q : ℤ)) ^ 2 * (q : ℤ) ^ 2 ≤
        4 * ((T.n / q : ℕ) : ℤ) * ((T.m / q : ℕ) : ℤ) * (q : ℤ) ^ 2 := by
      have hl : (T.r / (q : ℤ)) ^ 2 * (q : ℤ) ^ 2 = T.r ^ 2 := by
        calc (T.r / (q : ℤ)) ^ 2 * (q : ℤ) ^ 2 = ((T.r / (q : ℤ)) * (q : ℤ)) ^ 2 := by ring
          _ = T.r ^ 2 := by rw [hqr]
      have hrg : 4 * ((T.n / q : ℕ) : ℤ) * ((T.m / q : ℕ) : ℤ) * (q : ℤ) ^ 2 =
          4 * (T.n : ℤ) * (T.m : ℤ) := by
        calc 4 * ((T.n / q : ℕ) : ℤ) * ((T.m / q : ℕ) : ℤ) * (q : ℤ) ^ 2
            = 4 * (((T.n / q : ℕ) : ℤ) * (q : ℤ)) * (((T.m / q : ℕ) : ℤ) * (q : ℤ)) := by ring
          _ = 4 * (T.n : ℤ) * (T.m : ℤ) := by rw [hqn, hqm]
      rw [hl, hrg]; exact T.r_sq_le
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hq_pos))

@[simp] theorem divAllMat_n {q : ℕ} (hq : 0 < q) (T : HalfIntSym2Pos)
    (hn : q ∣ T.n) (hr : (q : ℤ) ∣ T.r) (hm : q ∣ T.m) :
    (divAllMat hq T hn hr hm).n = T.n / q := rfl

@[simp] theorem divAllMat_r {q : ℕ} (hq : 0 < q) (T : HalfIntSym2Pos)
    (hn : q ∣ T.n) (hr : (q : ℤ) ∣ T.r) (hm : q ∣ T.m) :
    (divAllMat hq T hn hr hm).r = T.r / (q : ℤ) := rfl

@[simp] theorem divAllMat_m {q : ℕ} (hq : 0 < q) (T : HalfIntSym2Pos)
    (hn : q ∣ T.n) (hr : (q : ℤ) ∣ T.r) (hm : q ∣ T.m) :
    (divAllMat hq T hn hr hm).m = T.m / q := rfl

/-- Scaling `divAllMat` back by `q` recovers `T`. -/
theorem scaleMat_divAllMat {q : ℕ} (hq : 0 < q) (T : HalfIntSym2Pos)
    (hn : q ∣ T.n) (hr : (q : ℤ) ∣ T.r) (hm : q ∣ T.m) :
    scaleMat q (divAllMat hq T hn hr hm) = T := by
  ext
  · exact Nat.mul_div_cancel' hn
  · exact Int.mul_ediv_cancel' hr
  · exact Nat.mul_div_cancel' hm

/-- `divAllMat` divides `disc4` by $q^2$. -/
theorem disc4_divAllMat_mul {q : ℕ} (hq : 0 < q) (T : HalfIntSym2Pos)
    (hn : q ∣ T.n) (hr : (q : ℤ) ∣ T.r) (hm : q ∣ T.m) :
    q ^ 2 * (divAllMat hq T hn hr hm).disc4 = T.disc4 := by
  rw [← disc4_scaleMat, scaleMat_divAllMat]

private theorem quadForm_nonneg (x y : ℤ) (T : HalfIntSym2Pos) :
    0 ≤ x ^ 2 * (T.n : ℤ) + x * y * T.r + y ^ 2 * (T.m : ℤ) := by
  by_cases hm : T.m = 0
  · rw [hm, HalfIntSym2Pos.r_eq_zero_of_m_eq_zero hm]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact mul_nonneg (sq_nonneg x) (Int.natCast_nonneg T.n)
  · have hm_pos : (0 : ℤ) < T.m := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hdisc : 0 ≤ 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 := by linarith [T.r_sq_le]
    have hsq1 : 0 ≤ (2 * y * (T.m : ℤ) + x * T.r) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ x ^ 2 * (4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2) :=
      mul_nonneg (sq_nonneg x) hdisc
    have hmul : 0 ≤ 4 * (T.m : ℤ) * (x ^ 2 * (T.n : ℤ) + x * y * T.r + y ^ 2 * (T.m : ℤ)) := by
      nlinarith
    nlinarith

/-- Right congruence action $T \mapsto M^{\mathsf{T}} T M$ of $M = \bigl(\begin{smallmatrix} a & b
\\ c & d \end{smallmatrix}\bigr) \in M_2(\mathbb{Z})$ on $\Lambda_2^+$. -/
@[expose]
def matAct (a b c d : ℤ) (T : HalfIntSym2Pos) : HalfIntSym2Pos :=
  HalfIntSym2Pos.mk
    (a ^ 2 * (T.n : ℤ) + a * c * T.r + c ^ 2 * (T.m : ℤ)).toNat
    (2 * a * b * (T.n : ℤ) + (a * d + b * c) * T.r + 2 * c * d * (T.m : ℤ))
    (b ^ 2 * (T.n : ℤ) + b * d * T.r + d ^ 2 * (T.m : ℤ)).toNat
    (by
      have hn := Int.toNat_of_nonneg (quadForm_nonneg a c T)
      have hm := Int.toNat_of_nonneg (quadForm_nonneg b d T)
      rw [hn, hm]
      have hdisc : 0 ≤ 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 := by linarith [T.r_sq_le]
      have hid :
          4 * (a ^ 2 * (T.n : ℤ) + a * c * T.r + c ^ 2 * (T.m : ℤ)) *
              (b ^ 2 * (T.n : ℤ) + b * d * T.r + d ^ 2 * (T.m : ℤ)) -
            (2 * a * b * (T.n : ℤ) + (a * d + b * c) * T.r + 2 * c * d * (T.m : ℤ)) ^ 2 =
          (a * d - b * c) ^ 2 * (4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2) := by ring
      have hnn : 0 ≤ (a * d - b * c) ^ 2 * (4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2) :=
        mul_nonneg (sq_nonneg _) hdisc
      linarith)

theorem matAct_n_cast (a b c d : ℤ) (T : HalfIntSym2Pos) :
    ((matAct a b c d T).n : ℤ) = a ^ 2 * (T.n : ℤ) + a * c * T.r + c ^ 2 * (T.m : ℤ) :=
  Int.toNat_of_nonneg (quadForm_nonneg a c T)

@[simp] theorem matAct_r (a b c d : ℤ) (T : HalfIntSym2Pos) :
    (matAct a b c d T).r =
      2 * a * b * (T.n : ℤ) + (a * d + b * c) * T.r + 2 * c * d * (T.m : ℤ) := rfl

theorem matAct_m_cast (a b c d : ℤ) (T : HalfIntSym2Pos) :
    ((matAct a b c d T).m : ℤ) = b ^ 2 * (T.n : ℤ) + b * d * T.r + d ^ 2 * (T.m : ℤ) :=
  Int.toNat_of_nonneg (quadForm_nonneg b d T)

theorem matAct_id (T : HalfIntSym2Pos) : matAct 1 0 0 1 T = T := by
  ext
  · exact Int.natCast_inj.mp (by rw [matAct_n_cast]; ring)
  · simp [matAct_r]
  · exact Int.natCast_inj.mp (by rw [matAct_m_cast]; ring)

theorem matAct_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) (T : HalfIntSym2Pos) :
    matAct a₁ b₁ c₁ d₁ (matAct a₂ b₂ c₂ d₂ T) =
      matAct (a₂ * a₁ + b₂ * c₁) (a₂ * b₁ + b₂ * d₁)
        (c₂ * a₁ + d₂ * c₁) (c₂ * b₁ + d₂ * d₁) T := by
  ext
  · exact Int.natCast_inj.mp (by simp only [matAct_n_cast, matAct_r, matAct_m_cast]; ring)
  · simp only [matAct_r, matAct_n_cast, matAct_m_cast]; ring
  · exact Int.natCast_inj.mp (by simp only [matAct_m_cast, matAct_n_cast, matAct_r]; ring)

theorem matAct_scaleMat (a b c d : ℤ) (q : ℕ) (T : HalfIntSym2Pos) :
    matAct a b c d (scaleMat q T) = scaleMat q (matAct a b c d T) := by
  ext
  · exact Int.natCast_inj.mp (by
      simp only [matAct_n_cast, scaleMat_n, scaleMat_r, scaleMat_m, Nat.cast_mul]; ring)
  · simp only [matAct_r, scaleMat_n, scaleMat_r, scaleMat_m, Nat.cast_mul]; ring
  · exact Int.natCast_inj.mp (by
      simp only [matAct_m_cast, scaleMat_n, scaleMat_r, scaleMat_m, Nat.cast_mul]; ring)

theorem scaleMat_divMMat (q : ℕ) (T : HalfIntSym2Pos) (hm : q ∣ T.m) :
    scaleMat q (divMMat q T hm) = matAct (q : ℤ) 0 0 1 T := by
  ext
  · exact Int.natCast_inj.mp (by
      simp only [scaleMat_n, divMMat_n, matAct_n_cast, Nat.cast_mul]; ring)
  · simp only [scaleMat_r, divMMat_r, matAct_r]; ring
  · exact Int.natCast_inj.mp (by
      simp only [scaleMat_m, divMMat_m, Nat.mul_div_cancel' hm, matAct_m_cast]; ring)

theorem scaleMat_shearDivNMat {q : ℕ} (hq : 0 < q) (c : ℕ) (T : HalfIntSym2Pos)
    (hc : (q : ℤ) ∣ shearN c T) :
    scaleMat q (shearDivNMat hq c T hc) = matAct 1 0 (c : ℤ) (q : ℤ) T := by
  ext
  · exact Int.natCast_inj.mp (by
      have hnn : 0 ≤ shearN c T / (q : ℤ) :=
        Int.ediv_nonneg (shearN_nonneg c T) (Int.natCast_nonneg q)
      rw [scaleMat_n, shearDivNMat_n, Nat.cast_mul, Int.toNat_of_nonneg hnn,
        Int.mul_ediv_cancel' hc, matAct_n_cast, shearN]
      ring)
  · simp only [scaleMat_r, shearDivNMat_r, matAct_r]; ring
  · exact Int.natCast_inj.mp (by
      simp only [scaleMat_m, shearDivNMat_m, matAct_m_cast, Nat.cast_mul]; ring)

/-- $\mathrm{SL}_2(\mathbb{Z})$-invariance predicate on formal genus-$2$ Siegel $q$-expansions:
$a(g^{\mathsf{T}} T g; F) = a(T; F)$ for all $g \in \mathrm{SL}_2(\mathbb{Z})$ and
$T \in \Lambda_2^+$. -/
@[expose]
def SiegelQExp.IsSL2Invariant {R : Type*} (F : SiegelQExp R) : Prop :=
  ∀ (a b c d : ℤ), a * d - b * c = 1 → ∀ T : HalfIntSym2Pos,
    F.coeff (matAct a b c d T) = F.coeff T

end LatticeTransformations

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

end
