/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Jacobi Fourier Expansions, Theta Invariance, and Parity Vanishing

Constructs the algebraic foundation of Eichler--Zagier Jacobi forms of index $m \in \mathbb{N}$
over arbitrary commutative rings $R$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Formal Jacobi Fourier expansions and discriminant support**: defines pure-data formal Jacobi
   expansions `JacFormExp m R` with coefficients $c(n, r) \in R$, discriminant
   $D(m, n, r) = 4 m n - r^2$, support predicate `JacFormSupported` ($c(n, r) = 0$ for $D < 0$),
   canonical support truncation `jacFormTrunc`, base-change maps `jacFormMap`, graded Cauchy
   convolution `jacFormMul`, elliptic scalar multiplication `jacFormEllipticSMul`, elliptic
   specialization $z \mapsto 0$ (`jacFormEvalZero`), and congruence $D \equiv 0, 3 \pmod{4}$.
2. **Heisenberg shear action and theta-decomposition invariance**: defines the Heisenberg
   translation $(n, r) \mapsto (n + \lambda r + \lambda^2 m, r + 2 \lambda m)$ (`jacFormShearOp`),
   proves its $\mathbb{Z}$-group action on supported expansions, characterizes theta-decomposition
   invariance `JacFormIsThetaInvariant` ($c(n, r)$ depending only on $(D, r \bmod 2m)$) via
   Heisenberg shear invariance, constructs explicit theta-component series `jacFormThetaComp`, and
   proves the Eichler--Zagier theta-decomposition reconstruction theorem and index-$1$ collapse
   $c(n, r) = c(4n - r^2)$.
3. **Jacobi cusp vs. Eisenstein conditions and discriminant-parity vanishing**: defines
   `JacFormIsCusp`, `JacFormIsEisenstein`, proves the squarefree-index cuspidality criterion
   (`JacFormIsCusp` iff $c(0, 0) = 0$), defines the reflection parity operator `jacFormParityOp`
   and weight-$k$ parity `JacFormHasWeightParity`, and proves odd-weight vanishing for index
   $m = 1$ (and on $2$-torsion theta components for general $m$) over rings where $2$ is regular.

## Main definitions

* `JacFormExp`, `jacFormDisc`, `JacFormSupported`, `jacFormTrunc`, `jacFormMap`, `jacFormMul`,
  `jacFormEllipticSMul`, `jacFormEvalZero`: formal Jacobi expansions and graded convolution.
* `jacFormShearN`, `jacFormShearOp`, `JacFormIsThetaInvariant`, `jacFormThetaComp`,
  `jacFormOfThetaComp`: Heisenberg shear action and theta-decomposition components.
* `JacFormIsCusp`, `JacFormIsEisenstein`, `jacFormParityOp`, `JacFormHasWeightParity`:
  cuspidality, Eisenstein nonvanishing, and weight-$k$ reflection parity.

## Main results

* `jacForm_disc_mod_four`, `jacForm_mem_rInterval_iff`, `jacForm_mul_supported`.
* `jacForm_isThetaInvariant_iff_shear`, `jacForm_coeff_eq_thetaComp`,
  `jacForm_indexOne_depends_only_on_disc`, `jacForm_ellipticSMul_isThetaInvariant`.
* `jacForm_isCusp_iff_coeff_zero_of_squarefree`, `jacForm_parityOp_shearOp`,
  `jacForm_eq_zero_of_indexOne_odd_weight`, `jacForm_thetaComp_two_torsion_eq_zero`.

## References

* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics **55**,
  Birkhäuser, Boston, 1985, Chapter I (§§1--2) and Chapter II (§5).
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Formal Jacobi Fourier Expansions, Discriminant Support, and Graded Product -/

section FormalJacobiExp

/-- Pure-data formal Jacobi Fourier expansion $\sum_{n \ge 0, r \in \mathbb{Z}} c(n, r) q^n \zeta^r$
of index $m \in \mathbb{N}$ with coefficients in $R$. -/
@[ext]
structure JacFormExp (m : ℕ) (R : Type*) where
  /-- Fourier coefficient $c(n, r) \in R$ at $(n, r) \in \mathbb{N} \times \mathbb{Z}$. -/
  coeff : ℕ → ℤ → R

/-- Discriminant $D(m, n, r) = 4 m n - r^2 \in \mathbb{Z}$ attached to index $m$ and $(n, r)$. -/
@[expose]
def jacFormDisc (m n : ℕ) (r : ℤ) : ℤ :=
  4 * (m : ℤ) * (n : ℤ) - r ^ 2

/-- Evaluation identity for the Jacobi discriminant. -/
theorem jacForm_disc_eq (m n : ℕ) (r : ℤ) :
    jacFormDisc m n r = 4 * (m : ℤ) * (n : ℤ) - r ^ 2 := rfl

/-- Negating $r$ leaves the discriminant unchanged. -/
@[simp]
theorem jacForm_disc_neg (m n : ℕ) (r : ℤ) : jacFormDisc m n (-r) = jacFormDisc m n r := by
  simp [jacFormDisc]

/-- The discriminant at $(0, 0)$ vanishes. -/
@[simp]
theorem jacForm_disc_zero_zero (m : ℕ) : jacFormDisc m 0 0 = 0 := by
  simp [jacFormDisc]

/-- Discriminant scaling identity for index $m \ell^2$ and $\ell \mid r$. -/
theorem jacForm_disc_uOp_scale {m l n : ℕ} {r : ℤ} (hr : (l : ℤ) ∣ r) :
    (l : ℤ) ^ 2 * jacFormDisc m n (r / (l : ℤ)) = jacFormDisc (m * l ^ 2) n r := by
  unfold jacFormDisc; push_cast
  calc (l : ℤ) ^ 2 * (4 * (m : ℤ) * (n : ℤ) - (r / (l : ℤ)) ^ 2)
      = 4 * ((m : ℤ) * (l : ℤ) ^ 2) * (n : ℤ) - ((l : ℤ) * (r / (l : ℤ))) ^ 2 := by ring
    _ = 4 * ((m : ℤ) * (l : ℤ) ^ 2) * (n : ℤ) - r ^ 2 := by rw [Int.mul_ediv_cancel' hr]

/-- Discriminant scaling identity for index $m \ell$ and divisor $a \mid \gcd(n, r, \ell)$. -/
theorem jacForm_disc_vOp_scale {m l n a : ℕ} {r : ℤ}
    (ha_n : a ∣ n) (ha_r : (a : ℤ) ∣ r) (ha_l : a ∣ l) :
    (a : ℤ) ^ 2 * jacFormDisc m (n * l / a ^ 2) (r / (a : ℤ)) = jacFormDisc (m * l) n r := by
  unfold jacFormDisc
  have ha2 : a ^ 2 ∣ n * l := by
    rcases ha_n with ⟨q1, rfl⟩; rcases ha_l with ⟨q2, rfl⟩; exact ⟨q1 * q2, by ring⟩
  have hmul_z : (a : ℤ) ^ 2 * ((n * l / a ^ 2 : ℕ) : ℤ) = (n : ℤ) * (l : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) (Nat.mul_div_cancel' ha2)
    push_cast at this ⊢; exact this
  push_cast
  calc (a : ℤ) ^ 2 * (4 * (m : ℤ) * ((n * l / a ^ 2 : ℕ) : ℤ) - (r / (a : ℤ)) ^ 2)
      = 4 * (m : ℤ) * ((a : ℤ) ^ 2 * ((n * l / a ^ 2 : ℕ) : ℤ)) -
          ((a : ℤ) * (r / (a : ℤ))) ^ 2 := by ring
    _ = 4 * ((m : ℤ) * (l : ℤ)) * (n : ℤ) - r ^ 2 := by
        rw [hmul_z, Int.mul_ediv_cancel' ha_r]; ring

/-- Every discriminant $4 m n - r^2$ is congruent to $0$ or $3$ modulo $4$. -/
theorem jacForm_disc_mod_four (m n : ℕ) (r : ℤ) :
    jacFormDisc m n r % 4 = 0 ∨ jacFormDisc m n r % 4 = 3 := by
  unfold jacFormDisc
  rcases Int.emod_two_eq_zero_or_one r with h0 | h1
  · left
    rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
    have : 4 * (m : ℤ) * (n : ℤ) - (2 * k) ^ 2 = 4 * ((m : ℤ) * (n : ℤ) - k ^ 2) := by ring
    rw [this]; omega
  · right
    set k := r / 2
    have hq : r = 2 * k + 1 := by omega
    have : 4 * (m : ℤ) * (n : ℤ) - (2 * k + 1) ^ 2 =
        4 * ((m : ℤ) * (n : ℤ) - k ^ 2 - k - 1) + 3 := by ring
    rw [hq, this]; omega

/-- Support predicate for formal holomorphic Jacobi expansions: $c(n, r) = 0$ whenever
$4 m n - r^2 < 0$. -/
@[expose]
def JacFormSupported (m : ℕ) {R : Type*} [Zero R] (φ : JacFormExp m R) : Prop :=
  ∀ (n : ℕ) (r : ℤ), jacFormDisc m n r < 0 → φ.coeff n r = 0

/-- Support truncation projecting any formal expansion onto the cone $4 m n - r^2 \ge 0$. -/
@[expose]
def jacFormTrunc (m : ℕ) {R : Type*} [Zero R] (φ : JacFormExp m R) : JacFormExp m R :=
  ⟨fun n r ↦ if 0 ≤ jacFormDisc m n r then φ.coeff n r else 0⟩

/-- `jacFormTrunc` is always supported on $4 m n - r^2 \ge 0$. -/
theorem jacForm_trunc_supported (m : ℕ) {R : Type*} [Zero R] (φ : JacFormExp m R) :
    JacFormSupported m (jacFormTrunc m φ) := fun n r hneg ↦ by
  simp only [jacFormTrunc, not_le.mpr hneg, ↓reduceIte]

/-- `jacFormTrunc` fixes every already-supported expansion. -/
theorem jacForm_trunc_of_supported {m : ℕ} {R : Type*} [Zero R] {φ : JacFormExp m R}
    (hφ : JacFormSupported m φ) : jacFormTrunc m φ = φ := by
  ext n r; simp only [jacFormTrunc]
  split_ifs with h
  · rfl
  · exact (hφ n r (not_le.mp h)).symm

/-- `jacFormTrunc` is idempotent. -/
theorem jacForm_trunc_idem (m : ℕ) {R : Type*} [Zero R] (φ : JacFormExp m R) :
    jacFormTrunc m (jacFormTrunc m φ) = jacFormTrunc m φ :=
  jacForm_trunc_of_supported (jacForm_trunc_supported m φ)

section AlgebraicInstances

variable {m : ℕ} {R S : Type*}

instance jacFormInstZero [Zero R] : Zero (JacFormExp m R) := ⟨⟨fun _ _ ↦ 0⟩⟩

instance jacFormInstAdd [Add R] : Add (JacFormExp m R) :=
  ⟨fun φ ψ ↦ ⟨fun n r ↦ φ.coeff n r + ψ.coeff n r⟩⟩

instance jacFormInstNeg [Neg R] : Neg (JacFormExp m R) :=
  ⟨fun φ ↦ ⟨fun n r ↦ -φ.coeff n r⟩⟩

instance jacFormInstSub [Sub R] : Sub (JacFormExp m R) :=
  ⟨fun φ ψ ↦ ⟨fun n r ↦ φ.coeff n r - ψ.coeff n r⟩⟩

instance jacFormInstSMul {A : Type*} [SMul A R] : SMul A (JacFormExp m R) :=
  ⟨fun c φ ↦ ⟨fun n r ↦ c • φ.coeff n r⟩⟩

@[simp] theorem jacForm_coeff_zero [Zero R] (n : ℕ) (r : ℤ) :
    (0 : JacFormExp m R).coeff n r = 0 := rfl

@[simp] theorem jacForm_coeff_add [Add R] (φ ψ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (φ + ψ).coeff n r = φ.coeff n r + ψ.coeff n r := rfl

@[simp] theorem jacForm_coeff_neg [Neg R] (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (-φ).coeff n r = -φ.coeff n r := rfl

@[simp] theorem jacForm_coeff_sub [Sub R] (φ ψ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (φ - ψ).coeff n r = φ.coeff n r - ψ.coeff n r := rfl

@[simp] theorem jacForm_coeff_smul {A : Type*} [SMul A R] (c : A) (φ : JacFormExp m R)
    (n : ℕ) (r : ℤ) : (c • φ).coeff n r = c • φ.coeff n r := rfl

instance jacFormInstAddCommGroup [AddCommGroup R] : AddCommGroup (JacFormExp m R) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul k φ := k • φ
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul k φ := k • φ
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' k φ := by ext n r; exact SubNegMonoid.zsmul_succ' k (φ.coeff n r)
  zsmul_neg' k φ := by ext n r; exact SubNegMonoid.zsmul_neg' k (φ.coeff n r)
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

instance jacFormInstModule [CommRing R] : Module R (JacFormExp m R) where
  one_smul _ := by ext; exact one_smul R _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul R _

/-- Coefficient extraction at $(n, r)$ as an $R$-linear functional. -/
@[expose]
def jacFormCoeffLin [CommRing R] (m n : ℕ) (r : ℤ) : JacFormExp m R →ₗ[R] R where
  toFun φ := φ.coeff n r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite sums commute with Fourier coefficient extraction. -/
@[simp]
theorem jacForm_coeff_sum [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → JacFormExp m R)
    (n : ℕ) (r : ℤ) : (∑ i ∈ s, f i).coeff n r = ∑ i ∈ s, (f i).coeff n r :=
  map_sum (jacFormCoeffLin m n r) f s

/-- Base-change additive homomorphism induced by a ring homomorphism $f : R \to+* S$. -/
@[expose]
def jacFormMap [CommRing R] [CommRing S] (f : R →+* S) :
    JacFormExp m R →+ JacFormExp m S where
  toFun φ := ⟨fun n r ↦ f (φ.coeff n r)⟩
  map_zero' := by ext; exact map_zero f
  map_add' _ _ := by ext; exact map_add f _ _

@[simp]
theorem jacForm_coeff_map [CommRing R] [CommRing S] (f : R →+* S) (φ : JacFormExp m R)
    (n : ℕ) (r : ℤ) : (jacFormMap f φ).coeff n r = f (φ.coeff n r) := rfl

/-- Support is closed under zero, addition, scalar multiplication, and base change. -/
theorem jacForm_supported_zero [Zero R] : JacFormSupported m (0 : JacFormExp m R) :=
  fun _ _ _ ↦ rfl

theorem jacForm_supported_add [AddCommGroup R] {φ ψ : JacFormExp m R}
    (hφ : JacFormSupported m φ) (hψ : JacFormSupported m ψ) :
    JacFormSupported m (φ + ψ) := fun n r h ↦ by
  simp only [jacForm_coeff_add, hφ n r h, hψ n r h, add_zero]

theorem jacForm_supported_smul [CommRing R] (c : R) {φ : JacFormExp m R}
    (hφ : JacFormSupported m φ) : JacFormSupported m (c • φ) := fun n r h ↦ by
  simp only [jacForm_coeff_smul, hφ n r h, smul_zero]

theorem jacForm_supported_map [CommRing R] [CommRing S] (f : R →+* S) {φ : JacFormExp m R}
    (hφ : JacFormSupported m φ) : JacFormSupported m (jacFormMap f φ) := fun n r h ↦ by
  simp only [jacForm_coeff_map, hφ n r h, map_zero]

/-- Exact integer interval $[-\lfloor\sqrt{4 m n}\rfloor, \lfloor\sqrt{4 m n}\rfloor]$ of
supported $r$-indices at $(m, n)$. -/
@[expose]
def jacFormRInterval (m n : ℕ) : Finset ℤ :=
  Finset.Icc (-(Nat.sqrt (4 * m * n) : ℤ)) (Nat.sqrt (4 * m * n) : ℤ)

/-- Explicit value of `jacFormRInterval 1 1`. -/
theorem jacForm_rInterval_one_one : jacFormRInterval 1 1 = {-2, -1, 0, 1, 2} := by
  have hsq : Nat.sqrt (4 * 1 * 1) = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  unfold jacFormRInterval; rw [hsq]; decide

/-- Explicit value of `jacFormRInterval 1 2`. -/
theorem jacForm_rInterval_one_two : jacFormRInterval 1 2 = {-2, -1, 0, 1, 2} := by
  have hsq : Nat.sqrt (4 * 1 * 2) = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  unfold jacFormRInterval; rw [hsq]; decide

/-- Membership in `jacFormRInterval m n` is equivalent to $4 m n - r^2 \ge 0$. -/
theorem jacForm_mem_rInterval_iff {m n : ℕ} {r : ℤ} :
    r ∈ jacFormRInterval m n ↔ 0 ≤ jacFormDisc m n r := by
  unfold jacFormRInterval jacFormDisc
  rw [Finset.mem_Icc]
  have h1 : ((r.natAbs ^ 2 : ℕ) : ℤ) = r ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  have h2 : (4 : ℤ) * (m : ℤ) * (n : ℤ) = ((4 * m * n : ℕ) : ℤ) := by push_cast; ring
  constructor
  · rintro ⟨hlo, hhi⟩
    have habs : r.natAbs ≤ Nat.sqrt (4 * m * n) := by omega
    have hsq : r.natAbs ^ 2 ≤ 4 * m * n := by simpa [sq] using Nat.le_sqrt.mp habs
    have hsqz : ((r.natAbs ^ 2 : ℕ) : ℤ) ≤ ((4 * m * n : ℕ) : ℤ) := Int.ofNat_le.mpr hsq
    linarith
  · intro hnn
    have hsqz : ((r.natAbs ^ 2 : ℕ) : ℤ) ≤ ((4 * m * n : ℕ) : ℤ) := by linarith
    have habs : r.natAbs ≤ Nat.sqrt (4 * m * n) :=
      Nat.le_sqrt.mpr (by simpa [sq] using Int.ofNat_le.mp hsqz)
    omega

/-- Elliptic specialization $\phi(\tau, 0) = \sum_{n \ge 0} (\sum_{r^2 \le 4 m n} c(n, r)) q^n \in
R\llbracket q \rrbracket$. -/
@[expose]
def jacFormEvalZero [CommRing R] (m : ℕ) (φ : JacFormExp m R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ r ∈ jacFormRInterval m n, φ.coeff n r

/-- Coefficient formula for the $z = 0$ elliptic specialization. -/
@[simp]
theorem jacForm_coeff_evalZero [CommRing R] (m : ℕ) (φ : JacFormExp m R) (n : ℕ) :
    PowerSeries.coeff n (jacFormEvalZero m φ) = ∑ r ∈ jacFormRInterval m n, φ.coeff n r :=
  PowerSeries.coeff_mk n _

/-- Finite summation box of valid pairs $(n_1, r_1)$ in the graded Jacobi product
of indices $m_1, m_2$ at target $(n, r)$. -/
@[expose]
def jacFormMulBox (m₁ m₂ n : ℕ) (r : ℤ) : Finset (ℕ × ℤ) :=
  ((Finset.range (n + 1)) ×ˢ (jacFormRInterval m₁ n)).filter fun p ↦
    0 ≤ jacFormDisc m₁ p.1 p.2 ∧ 0 ≤ jacFormDisc m₂ (n - p.1) (r - p.2)

/-- Membership characterization for `jacFormMulBox`. -/
theorem jacForm_mem_mulBox_iff {m₁ m₂ n : ℕ} {r : ℤ} {p : ℕ × ℤ} :
    p ∈ jacFormMulBox m₁ m₂ n r ↔
      p.1 ≤ n ∧ 0 ≤ jacFormDisc m₁ p.1 p.2 ∧
        0 ≤ jacFormDisc m₂ (n - p.1) (r - p.2) := by
  unfold jacFormMulBox
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
    jacForm_mem_rInterval_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h2, h3⟩
    unfold jacFormDisc at h2 ⊢
    nlinarith [Int.ofNat_le.mpr h1, Int.natCast_nonneg m₁]

/-- Graded Jacobi Cauchy convolution $\mathrm{JacFormExp}\ m_1\ R \times \mathrm{JacFormExp}\ m_2\ R
\to \mathrm{JacFormExp}\ (m_1 + m_2)\ R$. -/
@[expose]
def jacFormMul [CommRing R] {m₁ m₂ : ℕ} (φ : JacFormExp m₁ R) (ψ : JacFormExp m₂ R) :
    JacFormExp (m₁ + m₂) R :=
  ⟨fun n r ↦
    ∑ p ∈ jacFormMulBox m₁ m₂ n r, φ.coeff p.1 p.2 * ψ.coeff (n - p.1) (r - p.2)⟩

/-- Coefficient formula for graded Jacobi multiplication. -/
theorem jacForm_coeff_mul [CommRing R] {m₁ m₂ : ℕ} (φ : JacFormExp m₁ R)
    (ψ : JacFormExp m₂ R) (n : ℕ) (r : ℤ) :
    (jacFormMul φ ψ).coeff n r =
      ∑ p ∈ jacFormMulBox m₁ m₂ n r, φ.coeff p.1 p.2 * ψ.coeff (n - p.1) (r - p.2) := rfl

private lemma jacForm_disc_add_nonneg {m₁ m₂ n₁ n₂ : ℕ} {r₁ r₂ : ℤ}
    (h1 : 0 ≤ jacFormDisc m₁ n₁ r₁) (h2 : 0 ≤ jacFormDisc m₂ n₂ r₂) :
    0 ≤ jacFormDisc (m₁ + m₂) (n₁ + n₂) (r₁ + r₂) := by
  unfold jacFormDisc at h1 h2 ⊢
  have hprod : r₁ ^ 2 * r₂ ^ 2 ≤
      (4 * (m₁ : ℤ) * (n₁ : ℤ)) * (4 * (m₂ : ℤ) * (n₂ : ℤ)) :=
    mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by positivity)
  have hcross : 2 * r₁ * r₂ ≤
      4 * (m₁ : ℤ) * (n₂ : ℤ) + 4 * (m₂ : ℤ) * (n₁ : ℤ) := by
    nlinarith [sq_nonneg (4 * (m₁ : ℤ) * (n₂ : ℤ) - 4 * (m₂ : ℤ) * (n₁ : ℤ)),
      mul_nonneg (Int.natCast_nonneg m₁) (Int.natCast_nonneg n₂),
      mul_nonneg (Int.natCast_nonneg m₂) (Int.natCast_nonneg n₁)]
  push_cast; nlinarith

/-- Graded Jacobi multiplication preserves discriminant support $4(m_1 + m_2)n - r^2 \ge 0$. -/
theorem jacForm_mul_supported [CommRing R] {m₁ m₂ : ℕ} (φ : JacFormExp m₁ R)
    (ψ : JacFormExp m₂ R) : JacFormSupported (m₁ + m₂) (jacFormMul φ ψ) := by
  intro n r hneg
  rw [jacForm_coeff_mul]
  have hemp : jacFormMulBox m₁ m₂ n r = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp; rw [jacForm_mem_mulBox_iff] at hp
    have hnn := jacForm_disc_add_nonneg hp.2.1 hp.2.2
    rw [Nat.add_sub_of_le hp.1, add_sub_cancel] at hnn; linarith
  rw [hemp, Finset.sum_empty]

/-- Scalar multiplication of a Jacobi form of index $m$ by an elliptic power series
$f \in R\llbracket q \rrbracket$. -/
@[expose]
def jacFormEllipticSMul [CommRing R] {m : ℕ} (f : PowerSeries R) (φ : JacFormExp m R) :
    JacFormExp m R :=
  ⟨fun n r ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * φ.coeff (n - k) r⟩

/-- Coefficient formula for elliptic scalar multiplication. -/
theorem jacForm_coeff_ellipticSMul [CommRing R] {m : ℕ} (f : PowerSeries R)
    (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (jacFormEllipticSMul f φ).coeff n r =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * φ.coeff (n - k) r := rfl

/-- Multiplication by an elliptic power series preserves discriminant support. -/
theorem jacForm_ellipticSMul_supported [CommRing R] {m : ℕ} (f : PowerSeries R)
    {φ : JacFormExp m R} (hφ : JacFormSupported m φ) :
    JacFormSupported m (jacFormEllipticSMul f φ) := by
  intro n r hneg
  rw [jacForm_coeff_ellipticSMul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hsub : jacFormDisc m (n - k) r < 0 := by
    unfold jacFormDisc at hneg ⊢
    nlinarith [Int.ofNat_le.mpr (Nat.sub_le n k), Int.natCast_nonneg m]
  rw [hφ (n - k) r hsub, mul_zero]

end AlgebraicInstances

end FormalJacobiExp

/-! ### 2. Heisenberg Shear Action and Theta-Decomposition Invariance -/

section ThetaInvariance

variable {m : ℕ} {R : Type*}

/-- Sheared index $n' = n + \lambda r + \lambda^2 m$ under the elliptic Heisenberg translation
$\lambda \in \mathbb{Z}$. -/
@[expose]
def jacFormShearN (m : ℕ) (lam : ℤ) (n : ℕ) (r : ℤ) : ℕ :=
  ((n : ℤ) + lam * r + lam ^ 2 * (m : ℤ)).toNat

/-- Nonnegativity of $n + \lambda r + \lambda^2 m$ on the discriminant cone $4 m n - r^2 \ge 0$. -/
theorem jacForm_shearN_nonneg {m n : ℕ} {r : ℤ} (lam : ℤ) (h : 0 ≤ jacFormDisc m n r) :
    0 ≤ (n : ℤ) + lam * r + lam ^ 2 * (m : ℤ) := by
  unfold jacFormDisc at h
  by_cases hm : m = 0
  · subst hm
    have hr0 : r = 0 := by
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_sub, Left.nonneg_neg_iff] at h
      exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg r))
    subst hr0; simp
  · have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hmul : 0 ≤ 4 * (m : ℤ) * ((n : ℤ) + lam * r + lam ^ 2 * (m : ℤ)) := by
      nlinarith [sq_nonneg (r + 2 * lam * (m : ℤ))]
    nlinarith

/-- Exact integer cast of `jacFormShearN` on $4 m n - r^2 \ge 0$. -/
theorem jacForm_shearN_cast {m n : ℕ} {r : ℤ} (lam : ℤ) (h : 0 ≤ jacFormDisc m n r) :
    (jacFormShearN m lam n r : ℤ) = (n : ℤ) + lam * r + lam ^ 2 * (m : ℤ) :=
  Int.toNat_of_nonneg (jacForm_shearN_nonneg lam h)

/-- Heisenberg shear preserves the discriminant $4 m n - r^2$ identically. -/
theorem jacForm_disc_shear {m n : ℕ} {r : ℤ} (lam : ℤ) (h : 0 ≤ jacFormDisc m n r) :
    jacFormDisc m (jacFormShearN m lam n r) (r + 2 * lam * (m : ℤ)) = jacFormDisc m n r := by
  unfold jacFormDisc; rw [jacForm_shearN_cast lam h]; ring

/-- Elliptic Heisenberg shear (slash) operator $(S_\lambda \phi)(n, r) = \phi(n + \lambda r +
\lambda^2 m, r + 2 \lambda m)$ on the support cone. -/
@[expose]
def jacFormShearOp [Zero R] (m : ℕ) (lam : ℤ) (φ : JacFormExp m R) : JacFormExp m R :=
  ⟨fun n r ↦ if 0 ≤ jacFormDisc m n r then
    φ.coeff (jacFormShearN m lam n r) (r + 2 * lam * (m : ℤ)) else 0⟩

/-- Coefficient formula for the Heisenberg shear operator. -/
theorem jacForm_coeff_shearOp [Zero R] (m : ℕ) (lam : ℤ) (φ : JacFormExp m R)
    (n : ℕ) (r : ℤ) :
    (jacFormShearOp m lam φ).coeff n r =
      if 0 ≤ jacFormDisc m n r then
        φ.coeff (jacFormShearN m lam n r) (r + 2 * lam * (m : ℤ))
      else 0 := rfl

/-- `jacFormShearOp` at $\lambda = 0$ is the identity on supported expansions. -/
theorem jacForm_shearOp_zero [Zero R] {φ : JacFormExp m R} (hφ : JacFormSupported m φ) :
    jacFormShearOp m 0 φ = φ := by
  ext n r; rw [jacForm_coeff_shearOp]
  split_ifs with h
  · have hn : jacFormShearN m 0 n r = n :=
      Int.natCast_inj.mp (by rw [jacForm_shearN_cast 0 h]; ring)
    rw [hn]; simp
  · exact (hφ n r (not_le.mp h)).symm

/-- Exact $\mathbb{Z}$-group composition law
$S_{\lambda_1} \circ S_{\lambda_2} = S_{\lambda_1 + \lambda_2}$. -/
theorem jacForm_shearOp_comp [Zero R] (lam₁ lam₂ : ℤ) (φ : JacFormExp m R) :
    jacFormShearOp m lam₁ (jacFormShearOp m lam₂ φ) =
      jacFormShearOp m (lam₁ + lam₂) φ := by
  ext n r; simp only [jacForm_coeff_shearOp]
  split_ifs with h1 h2
  · have hr : r + 2 * lam₁ * (m : ℤ) + 2 * lam₂ * (m : ℤ) =
        r + 2 * (lam₁ + lam₂) * (m : ℤ) := by ring
    have hn : jacFormShearN m lam₂ (jacFormShearN m lam₁ n r) (r + 2 * lam₁ * (m : ℤ)) =
        jacFormShearN m (lam₁ + lam₂) n r := by
      apply Int.natCast_inj.mp
      rw [jacForm_shearN_cast lam₂ h2, jacForm_shearN_cast lam₁ h1,
        jacForm_shearN_cast (lam₁ + lam₂) h1]; ring
    rw [hn, hr]
  · exact (h2 (jacForm_disc_shear lam₁ h1 ▸ h1)).elim
  · rfl

/-- Theta-decomposition invariance predicate: on $4 m n - r^2 \ge 0$, $c(n, r)$ depends only on
the discriminant $D = 4 m n - r^2$ and the residue class $r \bmod 2m$. -/
@[expose]
def JacFormIsThetaInvariant (m : ℕ) (φ : JacFormExp m R) : Prop :=
  ∀ (n₁ n₂ : ℕ) (r₁ r₂ : ℤ), 0 ≤ jacFormDisc m n₁ r₁ →
    jacFormDisc m n₁ r₁ = jacFormDisc m n₂ r₂ →
    (2 * (m : ℤ)) ∣ (r₂ - r₁) → φ.coeff n₁ r₁ = φ.coeff n₂ r₂

/-- For $m > 0$, theta-decomposition invariance is equivalent to invariance under all elliptic
Heisenberg shears $(n, r) \mapsto (n + \lambda r + \lambda^2 m, r + 2 \lambda m)$. -/
theorem jacForm_isThetaInvariant_iff_shear {m : ℕ} (hm : 0 < m) (φ : JacFormExp m R) :
    JacFormIsThetaInvariant m φ ↔
      ∀ (n : ℕ) (r lam : ℤ), 0 ≤ jacFormDisc m n r →
        φ.coeff (jacFormShearN m lam n r) (r + 2 * lam * (m : ℤ)) = φ.coeff n r := by
  constructor
  · intro hinv n r lam hnn
    exact (hinv n (jacFormShearN m lam n r) r (r + 2 * lam * (m : ℤ)) hnn
      (jacForm_disc_shear lam hnn).symm ⟨lam, by ring⟩).symm
  · intro hshear n₁ n₂ r₁ r₂ hnn hdisc ⟨lam, hlam⟩
    have hr₂ : r₂ = r₁ + 2 * lam * (m : ℤ) := by linarith
    have h4m_pos : (0 : ℤ) < 4 * (m : ℤ) := by positivity
    unfold jacFormDisc at hdisc
    have hmul : 4 * (m : ℤ) *
        ((n₂ : ℤ) - ((n₁ : ℤ) + lam * r₁ + lam ^ 2 * (m : ℤ))) = 0 := by
      rw [hr₂] at hdisc; linarith
    have hn₂_cast : (n₂ : ℤ) = (n₁ : ℤ) + lam * r₁ + lam ^ 2 * (m : ℤ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h4m_pos.ne')
    have hn₂ : n₂ = jacFormShearN m lam n₁ r₁ :=
      Int.natCast_inj.mp (hn₂_cast.trans (jacForm_shearN_cast lam hnn).symm)
    rw [hn₂, hr₂]; exact (hshear n₁ r₁ lam hnn).symm

/-- Supported theta-invariant expansions are fixed points of every Heisenberg shear operator. -/
theorem jacForm_shearOp_eq_self [Zero R] {m : ℕ} (hm : 0 < m) {φ : JacFormExp m R}
    (hsup : JacFormSupported m φ) (hinv : JacFormIsThetaInvariant m φ) (lam : ℤ) :
    jacFormShearOp m lam φ = φ := by
  ext n r; rw [jacForm_coeff_shearOp]
  split_ifs with h
  · exact (jacForm_isThetaInvariant_iff_shear hm φ).mp hinv n r lam h
  · exact (hsup n r (not_le.mp h)).symm

/-- Canonical theta-component coefficient $h_\mu(D)$ extracted from $\phi \in \mathrm{JacFormExp}\
m\ R$ at discriminant $D \in \mathbb{N}$ and residue $\mu \in \mathrm{ZMod}\,(2m)$. -/
@[expose]
def jacFormThetaComp [Zero R] (m : ℕ) (φ : JacFormExp m R)
    (D : ℕ) (μ : ZMod (2 * m)) : R :=
  let r₀ : ℕ := μ.val
  if (4 * m) ∣ (D + r₀ ^ 2) then φ.coeff ((D + r₀ ^ 2) / (4 * m)) (r₀ : ℤ) else 0

/-- **Eichler--Zagier Theta-Decomposition Reconstruction Theorem**: for $m > 0$ and every
theta-invariant expansion $\phi$, every coefficient on $D = 4 m n - r^2 \ge 0$ is recovered
identically from its theta-component function $h_\mu(D)$. -/
theorem jacForm_coeff_eq_thetaComp [Zero R] {m : ℕ} (hm : 0 < m) {φ : JacFormExp m R}
    (hinv : JacFormIsThetaInvariant m φ) {n : ℕ} {r : ℤ} (hnn : 0 ≤ jacFormDisc m n r) :
    φ.coeff n r = jacFormThetaComp m φ (jacFormDisc m n r).toNat (r : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  set D : ℕ := (jacFormDisc m n r).toNat
  have hD_cast : (D : ℤ) = 4 * (m : ℤ) * (n : ℤ) - r ^ 2 := Int.toNat_of_nonneg hnn
  set r₀ : ℕ := (r : ZMod (2 * m)).val
  have hmod : (r₀ : ZMod (2 * m)) = (r : ZMod (2 * m)) := ZMod.natCast_zmod_val _
  have hdvd2m : (2 * (m : ℤ)) ∣ ((r₀ : ℤ) - r) := by
    have hsub : (((r₀ : ℤ) - r : ℤ) : ZMod (2 * m)) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, hmod, sub_self]
    simpa [Nat.cast_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * m)).mp hsub
  rcases hdvd2m with ⟨lam, hlam⟩
  have hr₀_eq : (r₀ : ℤ) = r + 2 * lam * (m : ℤ) := by linarith
  have h4m_dvd_z : ((4 * m : ℕ) : ℤ) ∣ ((D + r₀ ^ 2 : ℕ) : ℤ) := by
    refine ⟨(n : ℤ) + lam * r + lam ^ 2 * (m : ℤ), ?_⟩
    push_cast; rw [hD_cast, hr₀_eq]; ring
  have h4m_dvd : (4 * m) ∣ (D + r₀ ^ 2) := Int.ofNat_dvd.mp h4m_dvd_z
  have hdisc_r₀ : jacFormDisc m ((D + r₀ ^ 2) / (4 * m)) (r₀ : ℤ) = jacFormDisc m n r := by
    unfold jacFormDisc
    have hmul_z : 4 * (m : ℤ) * (((D + r₀ ^ 2) / (4 * m) : ℕ) : ℤ) =
        (D : ℤ) + (r₀ : ℤ) ^ 2 := by
      have := congrArg (Nat.cast (R := ℤ)) (Nat.mul_div_cancel' h4m_dvd)
      push_cast at this ⊢; linarith
    linarith
  change φ.coeff n r =
    if (4 * m) ∣ (D + r₀ ^ 2) then φ.coeff ((D + r₀ ^ 2) / (4 * m)) (r₀ : ℤ) else 0
  rw [ite_eq_left h4m_dvd]
  exact hinv n ((D + r₀ ^ 2) / (4 * m)) r (r₀ : ℤ) hnn hdisc_r₀.symm ⟨lam, hlam⟩

/-- Construct a formal Jacobi expansion of index $m$ directly from a theta-component function
$h : \mathbb{N} \to \mathrm{ZMod}\,(2m) \to R$. -/
@[expose]
def jacFormOfThetaComp [Zero R] (m : ℕ) (h : ℕ → ZMod (2 * m) → R) : JacFormExp m R :=
  ⟨fun n r ↦ if 0 ≤ jacFormDisc m n r then
    h (jacFormDisc m n r).toNat (r : ZMod (2 * m)) else 0⟩

/-- Coefficient formula for `jacFormOfThetaComp`. -/
theorem jacForm_coeff_ofThetaComp [Zero R] (m : ℕ) (h : ℕ → ZMod (2 * m) → R)
    (n : ℕ) (r : ℤ) :
    (jacFormOfThetaComp m h).coeff n r =
      if 0 ≤ jacFormDisc m n r then h (jacFormDisc m n r).toNat (r : ZMod (2 * m)) else 0 := rfl

/-- Coefficient of `jacFormOfThetaComp` on the support cone $4 m n - r^2 \ge 0$. -/
theorem jacForm_coeff_ofThetaComp_of_nonneg [Zero R] (m : ℕ) (h : ℕ → ZMod (2 * m) → R)
    {n : ℕ} {r : ℤ} (hnn : 0 ≤ jacFormDisc m n r) :
    (jacFormOfThetaComp m h).coeff n r = h (jacFormDisc m n r).toNat (r : ZMod (2 * m)) := by
  rw [jacForm_coeff_ofThetaComp, ite_eq_left hnn]

/-- Every expansion built via `jacFormOfThetaComp` is supported on $4 m n - r^2 \ge 0$. -/
theorem jacForm_ofThetaComp_supported [Zero R] (m : ℕ) (h : ℕ → ZMod (2 * m) → R) :
    JacFormSupported m (jacFormOfThetaComp m h) := fun n r hneg ↦ by
  simp only [jacForm_coeff_ofThetaComp, not_le.mpr hneg, ↓reduceIte]

/-- Every expansion built via `jacFormOfThetaComp` is automatically theta-decomposition
invariant. -/
theorem jacForm_ofThetaComp_isThetaInvariant [Zero R] (m : ℕ) (h : ℕ → ZMod (2 * m) → R) :
    JacFormIsThetaInvariant m (jacFormOfThetaComp m h) := by
  intro n₁ n₂ r₁ r₂ hnn hdisc hdvd
  have hnn₂ : 0 ≤ jacFormDisc m n₂ r₂ := hdisc ▸ hnn
  have hz : (r₁ : ZMod (2 * m)) = (r₂ : ZMod (2 * m)) := by
    have h0 : ((r₂ - r₁ : ℤ) : ZMod (2 * m)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (r₂ - r₁) (2 * m)).mpr
        (by simpa [Nat.cast_mul] using hdvd)
    push_cast at h0; exact (sub_eq_zero.mp h0).symm
  simp only [jacForm_coeff_ofThetaComp, hnn₂, ↓reduceIte, hdisc, hz]

/-- **Index-$1$ Discriminant-Only Collapse**: for $m = 1$, theta-decomposition invariance implies
that $c(n, r)$ depends solely on $D = 4 n - r^2$. -/
theorem jacForm_indexOne_depends_only_on_disc {φ : JacFormExp 1 R}
    (hinv : JacFormIsThetaInvariant 1 φ) {n₁ n₂ : ℕ} {r₁ r₂ : ℤ}
    (hnn : 0 ≤ jacFormDisc 1 n₁ r₁)
    (hdisc : jacFormDisc 1 n₁ r₁ = jacFormDisc 1 n₂ r₂) :
    φ.coeff n₁ r₁ = φ.coeff n₂ r₂ := by
  refine hinv n₁ n₂ r₁ r₂ hnn hdisc ?_
  unfold jacFormDisc at hdisc
  have hsq : r₂ ^ 2 - r₁ ^ 2 = 4 * ((n₂ : ℤ) - (n₁ : ℤ)) := by
    push_cast at hdisc; linarith
  have hmod : (r₂ ^ 2 - r₁ ^ 2) % 2 = 0 := by rw [hsq]; omega
  have hpar : (r₂ - r₁) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one r₁ with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one r₂ with h2 | h2
    · omega
    · exfalso
      have ha : r₁ = 2 * (r₁ / 2) := by omega
      have hb : r₂ = 2 * (r₂ / 2) + 1 := by omega
      rw [ha, hb] at hmod
      have : (2 * (r₂ / 2) + 1) ^ 2 - (2 * (r₁ / 2)) ^ 2 =
          2 * (2 * (r₂ / 2) ^ 2 + 2 * (r₂ / 2) - 2 * (r₁ / 2) ^ 2) + 1 := by ring
      rw [this] at hmod; omega
    · exfalso
      have ha : r₁ = 2 * (r₁ / 2) + 1 := by omega
      have hb : r₂ = 2 * (r₂ / 2) := by omega
      rw [ha, hb] at hmod
      have : (2 * (r₂ / 2)) ^ 2 - (2 * (r₁ / 2) + 1) ^ 2 =
          2 * (2 * (r₂ / 2) ^ 2 - 2 * (r₁ / 2) ^ 2 - 2 * (r₁ / 2) - 1) + 1 := by ring
      rw [this] at hmod; omega
    · omega
  simpa using Int.dvd_of_emod_eq_zero hpar

/-- Multiplication by an elliptic power series preserves theta-decomposition invariance. -/
theorem jacForm_ellipticSMul_isThetaInvariant [CommRing R] {m : ℕ} (hm : 0 < m)
    (f : PowerSeries R) {φ : JacFormExp m R} (hsup : JacFormSupported m φ)
    (hinv : JacFormIsThetaInvariant m φ) :
    JacFormIsThetaInvariant m (jacFormEllipticSMul f φ) := by
  rw [jacForm_isThetaInvariant_iff_shear hm]
  intro n r lam hnn
  have hφs := (jacForm_isThetaInvariant_iff_shear hm φ).mp hinv
  rw [jacForm_coeff_ellipticSMul, jacForm_coeff_ellipticSMul]
  set M := max (jacFormShearN m lam n r) n
  have pad : ∀ (N : ℕ) (g : ℕ → R), N ≤ M →
      ∑ k ∈ Finset.range (N + 1), g k =
        ∑ k ∈ Finset.range (M + 1), if k ≤ N then g k else 0 := fun N g hN ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [pad _ _ (le_max_left _ _), pad _ _ (le_max_right _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkn : k ≤ n
  · by_cases hdk : 0 ≤ jacFormDisc m (n - k) r
    · have hcast : (jacFormShearN m lam (n - k) r : ℤ) + (k : ℤ) =
          (jacFormShearN m lam n r : ℤ) := by
        rw [jacForm_shearN_cast lam hdk, jacForm_shearN_cast lam hnn, Nat.cast_sub hkn]; ring
      have hks : k ≤ jacFormShearN m lam n r := by omega
      have hsub : jacFormShearN m lam (n - k) r = jacFormShearN m lam n r - k := by omega
      simp only [hkn, hks, ↓reduceIte, ← hsub, hφs (n - k) r lam hdk]
    · have hlt : jacFormDisc m (n - k) r < 0 := not_le.mp hdk
      rw [ite_eq_left hkn, hsup (n - k) r hlt, mul_zero]
      split_ifs with hks
      · have hlt2 : jacFormDisc m (jacFormShearN m lam n r - k)
            (r + 2 * lam * (m : ℤ)) < 0 := by
          unfold jacFormDisc at hlt ⊢
          rw [Nat.cast_sub hks, jacForm_shearN_cast lam hnn]
          rw [Nat.cast_sub hkn] at hlt; linarith
        rw [hsup _ _ hlt2, mul_zero]
      · rfl
  · rw [ite_eq_right hkn]
    split_ifs with hks
    · have hlt2 : jacFormDisc m (jacFormShearN m lam n r - k)
          (r + 2 * lam * (m : ℤ)) < 0 := by
        unfold jacFormDisc
        rw [Nat.cast_sub hks, jacForm_shearN_cast lam hnn]
        nlinarith [Int.ofNat_lt.mpr (not_le.mp hkn), Int.natCast_pos.mpr hm, sq_nonneg r]
      rw [hsup _ _ hlt2, mul_zero]
    · rfl

end ThetaInvariance

/-! ### 3. Jacobi Cusp vs. Eisenstein Conditions and Discriminant-Parity Vanishing -/

section CuspAndParity

variable {m : ℕ} {R : Type*}

/-- Jacobi cusp condition: supported strictly on positive discriminants $4 m n - r^2 > 0$. -/
@[expose]
def JacFormIsCusp [Zero R] (m : ℕ) (φ : JacFormExp m R) : Prop :=
  JacFormSupported m φ ∧ ∀ (n : ℕ) (r : ℤ), jacFormDisc m n r = 0 → φ.coeff n r = 0

/-- Jacobi Eisenstein nonvanishing condition: supported on $4 m n - r^2 \ge 0$ with nonzero
constant term $c(0, 0) \ne 0$. -/
@[expose]
def JacFormIsEisenstein [Zero R] (m : ℕ) (φ : JacFormExp m R) : Prop :=
  JacFormSupported m φ ∧ φ.coeff 0 0 ≠ 0

/-- A Jacobi cusp form cannot satisfy the Eisenstein nonvanishing condition. -/
theorem jacForm_not_isEisenstein_of_isCusp [Zero R] {φ : JacFormExp m R}
    (h : JacFormIsCusp m φ) : ¬ JacFormIsEisenstein m φ := fun heis ↦
  heis.2 (h.2 0 0 (jacForm_disc_zero_zero m))

/-- Cusp forms are closed under $R$-linear combinations. -/
theorem jacForm_isCusp_add [AddCommGroup R] {φ ψ : JacFormExp m R}
    (hφ : JacFormIsCusp m φ) (hψ : JacFormIsCusp m ψ) : JacFormIsCusp m (φ + ψ) :=
  ⟨jacForm_supported_add hφ.1 hψ.1, fun n r h ↦ by
    simp only [jacForm_coeff_add, hφ.2 n r h, hψ.2 n r h, add_zero]⟩

theorem jacForm_isCusp_smul [CommRing R] (c : R) {φ : JacFormExp m R}
    (hφ : JacFormIsCusp m φ) : JacFormIsCusp m (c • φ) :=
  ⟨jacForm_supported_smul c hφ.1, fun n r h ↦ by
    simp only [jacForm_coeff_smul, hφ.2 n r h, smul_zero]⟩

private lemma jacForm_dvd_of_dvd_sq_squarefree {m k : ℕ} (hm : Squarefree m) (h : m ∣ k ^ 2) :
    m ∣ k := by
  by_cases hm0 : m = 0
  · subst hm0; exact False.elim (hm.ne_zero rfl)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  set d := Nat.gcd m k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm_pos
  have hcop : Nat.Coprime (m / d) (k / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hdk : d * (k / d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have h1 : m / d ∣ d * (k / d) ^ 2 := by
    have h' : d * (m / d) ∣ d * (d * (k / d) ^ 2) := by
      rw [hdm]
      have hkeq : d * (d * (k / d) ^ 2) = k ^ 2 := by
        calc d * (d * (k / d) ^ 2) = (d * (k / d)) ^ 2 := by ring
          _ = k ^ 2 := by rw [hdk]
      rw [hkeq]; exact h
    exact Nat.dvd_of_mul_dvd_mul_left hd_pos h'
  have h2 : m / d ∣ d := (hcop.pow_right 2).dvd_of_dvd_mul_right h1
  have hsq : (m / d) * (m / d) ∣ m := by
    have hmul : (m / d) * (m / d) ∣ (m / d) * d := Nat.mul_dvd_mul_left (m / d) h2
    rwa [mul_comm (m / d) d, hdm] at hmul
  have hu : m / d = 1 := Nat.isUnit_iff.mp (hm (m / d) hsq)
  rw [show m = d by rw [← hdm, hu, mul_one]]
  exact Nat.gcd_dvd_right m k

/-- Squarefree-index lemma: if $m$ is squarefree and $4 m n = r^2$, then $2 m \mid r$. -/
theorem jacForm_two_mul_dvd_of_disc_zero_squarefree {m n : ℕ} {r : ℤ}
    (hm : Squarefree m) (hdisc : jacFormDisc m n r = 0) : (2 * (m : ℤ)) ∣ r := by
  unfold jacFormDisc at hdisc
  have hsq : r ^ 2 = 4 * (m : ℤ) * (n : ℤ) := by linarith
  have hnat : r.natAbs ^ 2 = 4 * m * n := by
    apply Int.natCast_inj.mp
    rw [Nat.cast_pow, Int.natAbs_sq, hsq]; push_cast; ring
  have h2dvd : 2 ∣ r.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * m * n, by rw [hnat]; ring⟩
  rcases h2dvd with ⟨k, hk⟩
  have hk_sq : k ^ 2 = m * n :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by rw [← mul_assoc, ← hnat, hk]; ring)
  have hm_dvd_k : m ∣ k := jacForm_dvd_of_dvd_sq_squarefree hm ⟨n, hk_sq⟩
  have h2m : (2 * m) ∣ r.natAbs := by
    rcases hm_dvd_k with ⟨t, rfl⟩; exact ⟨t, by rw [hk]; ring⟩
  have h2m_z : ((2 * m : ℕ) : ℤ) ∣ (r.natAbs : ℤ) := Int.ofNat_dvd.mpr h2m
  rw [Nat.cast_mul, Nat.cast_ofNat] at h2m_z
  exact Int.dvd_natAbs.mp h2m_z

/-- **Squarefree-Index Cuspidality Criterion**: for squarefree index $m$ (in particular $m = 1$)
and theta-invariant $\phi$, $\phi$ is a Jacobi cusp form iff it is supported and $c(0, 0) = 0$. -/
theorem jacForm_isCusp_iff_coeff_zero_of_squarefree [Zero R] {m : ℕ} (hm : Squarefree m)
    {φ : JacFormExp m R} (hinv : JacFormIsThetaInvariant m φ) :
    JacFormIsCusp m φ ↔ JacFormSupported m φ ∧ φ.coeff 0 0 = 0 := by
  constructor
  · intro hc; exact ⟨hc.1, hc.2 0 0 (jacForm_disc_zero_zero m)⟩
  · rintro ⟨hsup, h0⟩
    refine ⟨hsup, fun n r hd ↦ ?_⟩
    have hdvd : (2 * (m : ℤ)) ∣ (r - 0) := by
      rw [sub_zero]; exact jacForm_two_mul_dvd_of_disc_zero_squarefree hm hd
    have h0d : jacFormDisc m 0 0 = 0 := jacForm_disc_zero_zero m
    exact (hinv 0 n 0 r (by linarith) (h0d.trans hd.symm) hdvd).symm.trans h0

/-- Reflection / parity operator $(P \phi)(n, r) = \phi(n, -r)$ arising from $-I_2 \in
\mathrm{SL}_2(\mathbb{Z})$ acting by $(\tau, z) \mapsto (\tau, -z)$. -/
@[expose]
def jacFormParityOp (φ : JacFormExp m R) : JacFormExp m R :=
  ⟨fun n r ↦ φ.coeff n (-r)⟩

@[simp]
theorem jacForm_coeff_parityOp (φ : JacFormExp m R) (n : ℕ) (r : ℤ) :
    (jacFormParityOp φ).coeff n r = φ.coeff n (-r) := rfl

/-- `jacFormParityOp` is an involution ($P^2 = \mathrm{id}$). -/
@[simp]
theorem jacForm_parityOp_involutive (φ : JacFormExp m R) :
    jacFormParityOp (jacFormParityOp φ) = φ := by
  ext n r; simp

/-- `jacFormParityOp` preserves support, cuspidality, and theta-decomposition invariance. -/
theorem jacForm_parityOp_supported [Zero R] {φ : JacFormExp m R} (h : JacFormSupported m φ) :
    JacFormSupported m (jacFormParityOp φ) := fun n r hneg ↦
  h n (-r) (by rwa [jacForm_disc_neg])

theorem jacForm_parityOp_isCusp [Zero R] {φ : JacFormExp m R} (h : JacFormIsCusp m φ) :
    JacFormIsCusp m (jacFormParityOp φ) :=
  ⟨jacForm_parityOp_supported h.1, fun n r h0 ↦ h.2 n (-r) (by rwa [jacForm_disc_neg])⟩

theorem jacForm_parityOp_isThetaInvariant {φ : JacFormExp m R}
    (h : JacFormIsThetaInvariant m φ) :
    JacFormIsThetaInvariant m (jacFormParityOp φ) := by
  intro n₁ n₂ r₁ r₂ hnn hdisc ⟨k, hk⟩
  exact h n₁ n₂ (-r₁) (-r₂) (by rwa [jacForm_disc_neg])
    (by rwa [jacForm_disc_neg, jacForm_disc_neg]) ⟨-k, by linarith⟩

/-- Exact Heisenberg--Weyl commutation $P \circ S_\lambda = S_{-\lambda} \circ P$. -/
theorem jacForm_parityOp_shearOp [Zero R] (lam : ℤ) (φ : JacFormExp m R) :
    jacFormParityOp (jacFormShearOp m lam φ) =
      jacFormShearOp m (-lam) (jacFormParityOp φ) := by
  ext n r; simp only [jacForm_coeff_parityOp, jacForm_coeff_shearOp, jacForm_disc_neg]
  split_ifs with h
  · have hn : jacFormShearN m lam n (-r) = jacFormShearN m (-lam) n r := by
      unfold jacFormShearN; congr 1; ring
    have hr : -r + 2 * lam * (m : ℤ) = -(r + 2 * (-lam) * (m : ℤ)) := by ring
    rw [hn, hr]
  · rfl

/-- Weight-$k$ parity condition $c(n, -r) = (-1)^k c(n, r)$. -/
@[expose]
def JacFormHasWeightParity [CommRing R] (k m : ℕ) (φ : JacFormExp m R) : Prop :=
  ∀ (n : ℕ) (r : ℤ), φ.coeff n (-r) = (-1 : R) ^ k * φ.coeff n r

/-- **Discriminant-Parity Vanishing on $2$-Torsion Indices**: if $k$ is odd, $\phi$ is
theta-invariant of weight-$k$ parity, and $m \mid r$ on $4 m n - r^2 \ge 0$, then
$2 c(n, r) = 0$. -/
theorem jacForm_two_mul_coeff_eq_zero_of_odd_weight [CommRing R] {k m : ℕ} (hk : Odd k)
    {φ : JacFormExp m R} (hinv : JacFormIsThetaInvariant m φ)
    (hpar : JacFormHasWeightParity k m φ) {n : ℕ} {r : ℤ} (hnn : 0 ≤ jacFormDisc m n r)
    (hmr : (m : ℤ) ∣ r) : (2 : R) * φ.coeff n r = 0 := by
  rcases hmr with ⟨t, rfl⟩
  have heq : φ.coeff n ((m : ℤ) * t) = φ.coeff n (-((m : ℤ) * t)) :=
    hinv n n _ _ hnn (jacForm_disc_neg m n _).symm ⟨-t, by ring⟩
  have hneg : φ.coeff n (-((m : ℤ) * t)) = -φ.coeff n ((m : ℤ) * t) := by
    rw [hpar, hk.neg_one_pow, neg_one_mul]
  rw [two_mul]
  calc φ.coeff n ((m : ℤ) * t) + φ.coeff n ((m : ℤ) * t)
      = φ.coeff n ((m : ℤ) * t) + (-φ.coeff n ((m : ℤ) * t)) := by rw [← hneg, ← heq]
    _ = 0 := add_neg_cancel _

/-- **Index-$1$ Odd-Weight Vanishing Theorem**: over any commutative ring $R$ where $2$ is a
non-zero-divisor, every supported theta-invariant Jacobi form of odd weight $k$ and index $1$
vanishes identically ($J_{k, 1} = 0$). -/
theorem jacForm_eq_zero_of_indexOne_odd_weight [CommRing R] (h2 : IsRegular (2 : R))
    {k : ℕ} (hk : Odd k) {φ : JacFormExp 1 R} (hsup : JacFormSupported 1 φ)
    (hinv : JacFormIsThetaInvariant 1 φ) (hpar : JacFormHasWeightParity k 1 φ) :
    φ = 0 := by
  ext n r; rw [jacForm_coeff_zero]
  by_cases hnn : 0 ≤ jacFormDisc 1 n r
  · have hm := jacForm_two_mul_coeff_eq_zero_of_odd_weight hk hinv hpar hnn (one_dvd r)
    exact h2.left (by simpa using hm)
  · exact hsup n r (not_le.mp hnn)

/-- For any odd weight $k$ and $m > 0$, every $2$-torsion theta component ($2 \mu = 0$ in
$\mathrm{ZMod}\,(2m)$) satisfies $2 \cdot h_\mu(D) = 0$. -/
theorem jacForm_thetaComp_two_torsion_eq_zero [CommRing R] {k m : ℕ} (hm : 0 < m) (hk : Odd k)
    {φ : JacFormExp m R} (hinv : JacFormIsThetaInvariant m φ)
    (hpar : JacFormHasWeightParity k m φ) (D : ℕ) {μ : ZMod (2 * m)}
    (hμ : (2 : ZMod (2 * m)) * μ = 0) :
    (2 : R) * jacFormThetaComp m φ D μ = 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  change (2 : R) * (if (4 * m) ∣ (D + μ.val ^ 2) then
      φ.coeff ((D + μ.val ^ 2) / (4 * m)) (μ.val : ℤ) else 0) = 0
  split_ifs with hdvd
  · have hmul_zero : ((2 * μ.val : ℕ) : ZMod (2 * m)) = 0 := by
      push_cast; simpa using hμ
    have h2m_dvd : (2 * m) ∣ (2 * μ.val) :=
      (ZMod.natCast_eq_zero_iff (2 * μ.val) (2 * m)).mp hmul_zero
    have hm_dvd_z : (m : ℤ) ∣ (μ.val : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2m_dvd)
    have hnn : 0 ≤ jacFormDisc m ((D + μ.val ^ 2) / (4 * m)) (μ.val : ℤ) := by
      unfold jacFormDisc
      have := congrArg (Nat.cast (R := ℤ)) (Nat.mul_div_cancel' hdvd)
      push_cast at this ⊢; linarith [Int.natCast_nonneg D]
    exact jacForm_two_mul_coeff_eq_zero_of_odd_weight hk hinv hpar hnn hm_dvd_z
  · rw [mul_zero]

end CuspAndParity

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
