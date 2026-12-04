module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.Conj.Prod

/-!
# Conjugacy Classes in $\mathrm{GL}(2, \mathbb{Z}/n\mathbb{Z})$

This module classifies and counts the conjugacy classes of the $2 \times 2$ general linear group
$\mathrm{GL}(2, \mathbb{Z}/n\mathbb{Z})$ for every $n \in \mathbb{N}$:

* For a prime power $p^k$ ($k \ge 1$), every element
  $A \in \mathrm{GL}(2, \mathbb{Z}/p^k\mathbb{Z})$ has a maximal level $j \in \{0, 1, \dots, k\}$ at
  which $A$ is congruent to a scalar matrix modulo $p^j$.
  - At $j = 0$ (non-scalar modulo $p$), $A$ admits a cyclic vector among $(1, 0), (0, 1), (1, 1)$
    and is conjugate to the companion matrix $\begin{pmatrix} 0 & -d \\ 1 & t \end{pmatrix}$ of its
    characteristic polynomial, classified uniquely by $(t, d) \in \mathbb{Z}/p^k\mathbb{Z} \times
    (\mathbb{Z}/p^k\mathbb{Z})^\times$.
  - At $1 \le j < k$, writing $A = c I + p^j N$ with $N$ non-scalar modulo $p$, conjugation
    reduces to $\mathrm{GL}(2, \mathbb{Z}/p^{k-j}\mathbb{Z})$-conjugacy on $N$, yielding unique
    normal forms $c I + p^j \iota(C(t, \delta))$ indexed by
    $c \in (\mathbb{Z}/p^j\mathbb{Z})^\times$ and
    $(t, \delta) \in (\mathbb{Z}/p^{k-j}\mathbb{Z})^2$.
  - At $j = k$ (scalar matrices), each element $c I$ is central and forms a singleton class,
    indexed by $c \in (\mathbb{Z}/p^k\mathbb{Z})^\times$.
* Summing over $j$ gives $|\mathrm{ConjClasses}(\mathrm{GL}(2, \mathbb{Z}/p^k\mathbb{Z}))| =
  p^{2k} - p^{k-1} = \varphi(p^k) \sigma_1(p^k)$.
* For $n = 0$, $\mathrm{GL}(2, \mathbb{Z})$ has infinitely many conjugacy classes (witnessed by
  upper-triangular transvections), so `Nat.card` is $0 = \varphi(0) \sigma_1(0)$.
* For general $n \in \mathbb{N}$, Chinese remainder decomposition and multiplicativity yield
  $|\mathrm{ConjClasses}(\mathrm{GL}(2, \mathbb{Z}/n\mathbb{Z}))| = \varphi(n) \sigma_1(n)$.

## Main definitions

* `PaperLib.Matrix.companionTwo`: the $2 \times 2$ companion matrix
  $\begin{pmatrix} 0 & -d \\ 1 & t \end{pmatrix}$.
* `PaperLib.Matrix.IsScalarModPow`: congruence of a $2 \times 2$ matrix over `ZMod (p ^ k)` to a
  scalar matrix modulo `p ^ j`.
* `PaperLib.Matrix.GeneralLinearGroup.companion`: companion matrix in `GL (Fin 2) R`.
* `PaperLib.Matrix.GeneralLinearGroup.conjClassesEquivOfPrimePow`: explicit classification
  equivalence for `ConjClasses (GL (Fin 2) (ZMod (p ^ k)))`.

## Main results

* `PaperLib.Matrix.GeneralLinearGroup.exists_conj_companion_of_not_isScalarModOne`: rational
  canonical form in `GL (Fin 2) (ZMod (p ^ k))` for matrices non-scalar modulo `p`.
* `PaperLib.Matrix.GeneralLinearGroup.natCard_conjClasses_zmod_prime_pow`: prime-power formula
  `p ^ (2 * k) - p ^ (k - 1)`.
* `PaperLib.Matrix.GeneralLinearGroup.natCard_conjClasses_zmod_prime_pow_eq`: arithmetic-function
  form `(p ^ k).totient * ArithmeticFunction.sigma 1 (p ^ k)`.
* `PaperLib.Matrix.GeneralLinearGroup.natCard_conjClasses_zmod_zero`: vanishing of `Nat.card` for
  `n = 0`.
* `PaperLib.Matrix.GeneralLinearGroup.natCard_conjClasses_zmod`,
  `PaperLib.Matrix.GeneralLinearGroup.card_conjClasses_zmod`,
  `PaperLib.Matrix.GeneralLinearGroup.natCard_conjClasses_zmod_two`, and
  `PaperLib.Matrix.GeneralLinearGroup.natCard_conjClasses_zmod_four`: general formula
  `n.totient * ArithmeticFunction.sigma 1 n` and benchmark values.

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics 211, Springer-Verlag, New York, 2002
  (DOI: `10.1007/978-1-4613-0041-0`, ISBN: `978-0-387-95385-4`).
* N. Bourbaki, *Algebra II. Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin, 1990
  (ISBN: `3-540-19375-8`).
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, Providence, RI, 2008 (DOI: `10.1090/gsm/092`, ISBN: `978-0-8218-4344-4`).
* U. Onn, *Representations of automorphism groups of finite $\mathfrak{o}$-modules of rank two*,
  Advances in Mathematics 219 (2008), 2058–2085 (DOI: `10.1016/j.aim.2008.08.003`).
-/

public section

namespace PaperLib

namespace Matrix

section Companion

/-- The $2 \times 2$ companion matrix $\begin{pmatrix} 0 & -d \\ 1 & t \end{pmatrix}$ of the monic
quadratic polynomial $X^2 - t X + d$. -/
def companionTwo {R : Type*} [Ring R] (t d : R) : _root_.Matrix (Fin 2) (Fin 2) R :=
  _root_.Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 0 else -d) else (if j = 0 then 1 else t)

/-- Definitional entry formula for `PaperLib.Matrix.companionTwo`. -/
theorem companionTwo_def {R : Type*} [Ring R] (t d : R) :
    companionTwo t d =
      _root_.Matrix.of fun i j =>
        if i = 0 then (if j = 0 then 0 else -d) else (if j = 0 then 1 else t) := by
  unfold companionTwo
  rfl

/-- The `(0, 0)` entry of `PaperLib.Matrix.companionTwo t d` is `0`. -/
@[simp, grind =]
theorem companionTwo_zero_zero {R : Type*} [Ring R] (t d : R) :
    companionTwo t d 0 0 = 0 := by
  unfold companionTwo
  rfl

/-- The `(0, 1)` entry of `PaperLib.Matrix.companionTwo t d` is `-d`. -/
@[simp, grind =]
theorem companionTwo_zero_one {R : Type*} [Ring R] (t d : R) :
    companionTwo t d 0 1 = -d := by
  unfold companionTwo
  rfl

/-- The `(1, 0)` entry of `PaperLib.Matrix.companionTwo t d` is `1`. -/
@[simp, grind =]
theorem companionTwo_one_zero {R : Type*} [Ring R] (t d : R) :
    companionTwo t d 1 0 = 1 := by
  unfold companionTwo
  rfl

/-- The `(1, 1)` entry of `PaperLib.Matrix.companionTwo t d` is `t`. -/
@[simp, grind =]
theorem companionTwo_one_one {R : Type*} [Ring R] (t d : R) :
    companionTwo t d 1 1 = t := by
  unfold companionTwo
  rfl

/-- The trace of `PaperLib.Matrix.companionTwo t d` is `t`. -/
@[simp, grind =]
theorem trace_companionTwo {R : Type*} [Ring R] (t d : R) :
    (companionTwo t d).trace = t := by
  simp [_root_.Matrix.trace_fin_two]

/-- The determinant of `PaperLib.Matrix.companionTwo t d` is `d`. -/
@[simp, grind =]
theorem det_companionTwo {R : Type*} [CommRing R] (t d : R) :
    (companionTwo t d).det = d := by
  simp [_root_.Matrix.det_fin_two]

/-- A $2 \times 2$ companion matrix `PaperLib.Matrix.companionTwo t d` has unit determinant if and
only if `d` is a unit. -/
theorem isUnit_det_companionTwo_iff {R : Type*} [CommRing R] (t d : R) :
    IsUnit (companionTwo t d).det ↔ IsUnit d := by
  rw [det_companionTwo]

end Companion

section IsScalarModPow

private theorem scalar_eq_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (c : R) : _root_.Matrix.scalar n c = c • (1 : _root_.Matrix n n R) := by
  ext i j
  by_cases hij : i = j <;> simp [_root_.Matrix.scalar_apply, hij]

private theorem gl_conj_scalar {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (P : GL n R) (c : R) :
    (P : _root_.Matrix n n R) * _root_.Matrix.scalar n c * (P : _root_.Matrix n n R)⁻¹ =
      _root_.Matrix.scalar n c := by
  rw [scalar_eq_smul_one, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul, _root_.Matrix.mul_one,
    ← _root_.Matrix.coe_units_inv, ← _root_.Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
    _root_.Matrix.GeneralLinearGroup.coe_one]

/-- Predicate that a $2 \times 2$ matrix `M` over `ZMod (p ^ k)` is congruent to a scalar matrix
modulo `p ^ j`. -/
def IsScalarModPow (p j k : ℕ) (M : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) : Prop :=
  ∃ c : ZMod (p ^ k), ∃ N : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
    M = _root_.Matrix.scalar (Fin 2) c + ((p ^ j : ℕ) : ZMod (p ^ k)) • N

/-- Definitional characterization of `PaperLib.Matrix.IsScalarModPow`. -/
theorem isScalarModPow_def (p j k : ℕ) (M : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :
    IsScalarModPow p j k M ↔
      ∃ c : ZMod (p ^ k), ∃ N : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
        M = _root_.Matrix.scalar (Fin 2) c + ((p ^ j : ℕ) : ZMod (p ^ k)) • N :=
  Iff.rfl

/-- A $2 \times 2$ matrix `M` over `ZMod (p ^ k)` is congruent to a scalar matrix modulo `p ^ j` if
and only if `p ^ j` divides both off-diagonal entries and the difference of the diagonal
entries. -/
@[grind =]
theorem isScalarModPow_iff (p j k : ℕ) (M : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :
    IsScalarModPow p j k M ↔
      ((p ^ j : ℕ) : ZMod (p ^ k)) ∣ M 0 1 ∧
        ((p ^ j : ℕ) : ZMod (p ^ k)) ∣ M 1 0 ∧
        ((p ^ j : ℕ) : ZMod (p ^ k)) ∣ (M 1 1 - M 0 0) := by
  constructor
  · rintro ⟨c, N, rfl⟩
    refine ⟨⟨N 0 1, ?_⟩, ⟨N 1 0, ?_⟩, ⟨N 1 1 - N 0 0, ?_⟩⟩
    · simp [_root_.Matrix.scalar_apply]
    · simp [_root_.Matrix.scalar_apply]
    · simp [_root_.Matrix.scalar_apply]
      ring
  · rintro ⟨⟨q01, h01⟩, ⟨q10, h10⟩, ⟨q11, h11⟩⟩
    simp only [Nat.cast_pow] at h01 h10 h11
    refine ⟨M 0 0, _root_.Matrix.of fun a b =>
      if a = 0 then (if b = 0 then 0 else q01) else (if b = 0 then q10 else q11), ?_⟩
    ext a b
    fin_cases a <;> fin_cases b
    · simp [_root_.Matrix.scalar_apply]
    · simp [_root_.Matrix.scalar_apply, h01]
    · simp [_root_.Matrix.scalar_apply, h10]
    · simp only [_root_.Matrix.add_apply, _root_.Matrix.scalar_apply,
      _root_.Matrix.diagonal_apply_eq,
        _root_.Matrix.smul_apply, _root_.Matrix.of_apply, Fin.mk_one, Fin.isValue, one_ne_zero,
          ↓reduceIte,
        smul_eq_mul]
      rw [sub_eq_iff_eq_add.1 h11, add_comm, Nat.cast_pow]

/-- Congruence to a scalar matrix modulo `p ^ j` is invariant under conjugation by
`GL (Fin 2) (ZMod (p ^ k))`. -/
theorem IsScalarModPow.conj {p j k : ℕ} {M : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))}
    (hM : IsScalarModPow p j k M) (P : GL (Fin 2) (ZMod (p ^ k))) :
    IsScalarModPow p j k
      ((P : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * M *
        (P : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))⁻¹) := by
  obtain ⟨c, N, rfl⟩ := hM
  refine ⟨c, (P : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * N *
    (P : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))⁻¹, ?_⟩
  rw [_root_.Matrix.mul_add, _root_.Matrix.add_mul, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul,
    gl_conj_scalar]

end IsScalarModPow

end Matrix

namespace Matrix.GeneralLinearGroup

section CompanionGL

/-- The $2 \times 2$ companion matrix $\begin{pmatrix} 0 & -d \\ 1 & t \end{pmatrix}$ as an
element of `GL (Fin 2) R` when `d : Rˣ` is a unit. -/
def companion {R : Type*} [CommRing R] (t : R) (d : Rˣ) : GL (Fin 2) R where
  val := Matrix.companionTwo t (d : R)
  inv := _root_.Matrix.of fun i j =>
    if i = 0 then (if j = 0 then t * ((d⁻¹ : Rˣ) : R) else 1)
    else (if j = 0 then -((d⁻¹ : Rˣ) : R) else 0)
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- Definitional characterization of `PaperLib.Matrix.GeneralLinearGroup.companion`. -/
theorem companion_def {R : Type*} [CommRing R] (t : R) (d : Rˣ) :
    companion t d =
      { val := Matrix.companionTwo t (d : R)
        inv := _root_.Matrix.of fun i j =>
          if i = 0 then (if j = 0 then t * ((d⁻¹ : Rˣ) : R) else 1)
          else (if j = 0 then -((d⁻¹ : Rˣ) : R) else 0)
        val_inv := by
          ext i j
          rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
          match i, j with
          | 0, 0 => simp
          | 0, 1 => simp
          | 1, 0 => simp
          | 1, 1 => simp
        inv_val := by
          ext i j
          rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
          match i, j with
          | 0, 0 => simp
          | 0, 1 => simp
          | 1, 0 => simp
          | 1, 1 => simp } := by
  unfold companion
  rfl

/-- The underlying matrix of `PaperLib.Matrix.GeneralLinearGroup.companion t d` is
`PaperLib.Matrix.companionTwo t d`. -/
@[simp, grind =]
theorem coe_companion {R : Type*} [CommRing R] (t : R) (d : Rˣ) :
    ((companion t d : GL (Fin 2) R) : _root_.Matrix (Fin 2) (Fin 2) R) =
      Matrix.companionTwo t (d : R) := by
  unfold companion
  rfl

/-- The trace of `PaperLib.Matrix.GeneralLinearGroup.companion t d` is `t`. -/
theorem trace_companion {R : Type*} [CommRing R] (t : R) (d : Rˣ) :
    _root_.Matrix.trace (companion t d : _root_.Matrix (Fin 2) (Fin 2) R) = t := by
  simp

/-- The determinant of `PaperLib.Matrix.GeneralLinearGroup.companion t d` is `d`. -/
@[simp, grind =]
theorem det_companion {R : Type*} [CommRing R] (t : R) (d : Rˣ) :
    _root_.Matrix.GeneralLinearGroup.det (companion t d) = d := by
  ext
  simp [_root_.Matrix.GeneralLinearGroup.val_det_apply]

/-- Two $2 \times 2$ companion matrices in `GL (Fin 2) R` are conjugate if and only if they have the
same trace and determinant. -/
theorem isConj_companion_iff {R : Type*} [CommRing R] (t₁ t₂ : R) (d₁ d₂ : Rˣ) :
    IsConj (companion t₁ d₁) (companion t₂ d₂) ↔ t₁ = t₂ ∧ d₁ = d₂ := by
  constructor
  · intro hconj
    obtain ⟨P, hP⟩ := isConj_iff.1 hconj
    have htr : _root_.Matrix.trace
          ((companion t₁ d₁ : GL (Fin 2) R) : _root_.Matrix (Fin 2) (Fin 2) R) =
        _root_.Matrix.trace
          ((companion t₂ d₂ : GL (Fin 2) R) : _root_.Matrix (Fin 2) (Fin 2) R) := by
      rw [← hP, _root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.GeneralLinearGroup.coe_mul,
        _root_.Matrix.trace_mul_cycle, ← _root_.Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        _root_.Matrix.GeneralLinearGroup.coe_one, _root_.Matrix.one_mul]
    have hdet : _root_.Matrix.GeneralLinearGroup.det (companion t₁ d₁) =
        _root_.Matrix.GeneralLinearGroup.det (companion t₂ d₂) :=
      isConj_iff_eq.1 (_root_.Matrix.GeneralLinearGroup.det.map_isConj hconj)
    exact ⟨by simpa using htr, by simpa using hdet⟩
  · rintro ⟨rfl, rfl⟩
    exact IsConj.refl _

end CompanionGL

section PrimePowHelpers

private theorem dvd_zmod_prime_pow_iff {p m k : ℕ} (hp : p.Prime) (hm : m ≤ k)
    (x : ZMod (p ^ k)) :
    ((p ^ m : ℕ) : ZMod (p ^ k)) ∣ x ↔ p ^ m ∣ x.val := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  constructor
  · rintro ⟨y, hy⟩
    have hmod : (x.val : ℕ) ≡ p ^ m * y.val [MOD p ^ k] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_mul,
        ZMod.natCast_zmod_val, hy]
    have hmod' : x.val % p ^ m = (p ^ m * y.val) % p ^ m := hmod.of_dvd (Nat.pow_dvd_pow p hm)
    rw [Nat.mul_mod_right] at hmod'
    exact Nat.dvd_of_mod_eq_zero hmod'
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ k)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]

private theorem isUnit_zmod_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (x : ZMod (p ^ k)) :
    IsUnit x ↔ ¬ ((p ^ 1 : ℕ) : ZMod (p ^ k)) ∣ x := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [dvd_zmod_prime_pow_iff hp hk, pow_one, ← ZMod.isUnit_natCast_iff_not_dvd_pow hp hk,
    ZMod.natCast_zmod_val]

private theorem exists_gl_conj_companionTwo_of_not_isScalarModOne {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (M : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
    (hM : ¬ Matrix.IsScalarModPow p 1 k M) :
    ∃ P : GL (Fin 2) (ZMod (p ^ k)),
      (P : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * M *
        (P : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))⁻¹ =
        Matrix.companionTwo M.trace M.det := by
  let cyclicMat : (Fin 2 → ZMod (p ^ k)) → _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
    fun v => _root_.Matrix.of fun i j => if j = 0 then v i else M.mulVec v i
  have hmul : ∀ v : Fin 2 → ZMod (p ^ k),
      M * cyclicMat v = cyclicMat v * Matrix.companionTwo M.trace M.det := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cyclicMat, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct,
        _root_.Matrix.trace_fin_two, _root_.Matrix.det_fin_two, Fin.sum_univ_two] <;>
      ring
  let v₀ : Fin 2 → ZMod (p ^ k) := fun i => if i = 0 then 1 else 0
  let v₁ : Fin 2 → ZMod (p ^ k) := fun i => if i = 0 then 0 else 1
  let v₂ : Fin 2 → ZMod (p ^ k) := fun _ => 1
  have hv_unit : ∃ v : Fin 2 → ZMod (p ^ k), IsUnit (cyclicMat v).det := by
    by_contra! hnot
    simp_rw [isUnit_zmod_prime_pow_iff hp hk, not_not] at hnot
    have h0 : ((p ^ 1 : ℕ) : ZMod (p ^ k)) ∣ M 1 0 := by
      simpa [cyclicMat, _root_.Matrix.det_fin_two, _root_.Matrix.mulVec, dotProduct,
        Fin.sum_univ_two,
        v₀] using hnot v₀
    have h1 : ((p ^ 1 : ℕ) : ZMod (p ^ k)) ∣ M 0 1 := by
      have hneg : ((p ^ 1 : ℕ) : ZMod (p ^ k)) ∣ -M 0 1 := by
        simpa [cyclicMat, _root_.Matrix.det_fin_two, _root_.Matrix.mulVec, dotProduct,
          Fin.sum_univ_two,
          v₁] using hnot v₁
      exact dvd_neg.1 hneg
    have h2 : ((p ^ 1 : ℕ) : ZMod (p ^ k)) ∣ (M 1 0 + M 1 1 - (M 0 0 + M 0 1)) := by
      simpa [cyclicMat, _root_.Matrix.det_fin_two, _root_.Matrix.mulVec, dotProduct,
        Fin.sum_univ_two,
        v₂] using hnot v₂
    have hdiag : ((p ^ 1 : ℕ) : ZMod (p ^ k)) ∣ (M 1 1 - M 0 0) := by
      have hsum := dvd_add (dvd_sub h2 h0) h1
      have hid : M 1 0 + M 1 1 - (M 0 0 + M 0 1) - M 1 0 + M 0 1 = M 1 1 - M 0 0 := by ring
      rwa [hid] at hsum
    exact hM ((Matrix.isScalarModPow_iff p 1 k M).2 ⟨h1, h0, hdiag⟩)
  obtain ⟨v, hv⟩ := hv_unit
  let Q : GL (Fin 2) (ZMod (p ^ k)) := _root_.Matrix.GeneralLinearGroup.mk'' (cyclicMat v) hv
  have hQ_val : (Q : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) = cyclicMat v := rfl
  have hQQ : ((Q⁻¹ : GL (Fin 2) (ZMod (p ^ k))) : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
      cyclicMat v = 1 := by
    rw [← hQ_val, ← _root_.Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      _root_.Matrix.GeneralLinearGroup.coe_one]
  refine ⟨Q⁻¹, ?_⟩
  rw [← _root_.Matrix.coe_units_inv, inv_inv, hQ_val, _root_.Matrix.mul_assoc, hmul v,
    ← _root_.Matrix.mul_assoc, hQQ, _root_.Matrix.one_mul]

/-- If `A ∈ GL (Fin 2) (ZMod (p ^ k))` (with `p` prime and `1 ≤ k`) is not congruent to a
scalar matrix modulo `p`, then `A` is conjugate in `GL (Fin 2) (ZMod (p ^ k))` to the companion
matrix of its characteristic polynomial. -/
theorem exists_conj_companion_of_not_isScalarModOne {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (A : GL (Fin 2) (ZMod (p ^ k)))
    (hA : ¬ Matrix.IsScalarModPow p 1 k (A : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) :
    ∃ P : GL (Fin 2) (ZMod (p ^ k)),
      P * A * P⁻¹ =
        companion (_root_.Matrix.trace (A : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))))
          (_root_.Matrix.GeneralLinearGroup.det A) := by
  obtain ⟨P, hP⟩ := exists_gl_conj_companionTwo_of_not_isScalarModOne hp hk
    (A : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) hA
  refine ⟨P, Units.ext ?_⟩
  rw [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.GeneralLinearGroup.coe_mul,
    _root_.Matrix.coe_units_inv,
    hP, coe_companion, _root_.Matrix.GeneralLinearGroup.val_det_apply]

end PrimePowHelpers

section Classification

/-- Explicit classification of the conjugacy classes of `GL (Fin 2) (ZMod (p ^ k))` for prime `p`
and `1 ≤ k` into:
* $j = 0$ (non-scalar modulo $p$): `ZMod (p ^ k) × (ZMod (p ^ k))ˣ`,
* $1 \le j < k$: `Σ j : Fin (k - 1), (ZMod (p ^ (j.val + 1)))ˣ × ZMod (p ^ (k - (j.val + 1))) ×
  ZMod (p ^ (k - (j.val + 1)))`,
* $j = k$ (scalar): `(ZMod (p ^ k))ˣ`. -/
noncomputable def conjClassesEquivOfPrimePow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    ConjClasses (GL (Fin 2) (ZMod (p ^ k))) ≃
      (ZMod (p ^ k) × (ZMod (p ^ k))ˣ) ⊕
        (Σ j : Fin (k - 1),
          (ZMod (p ^ (j.val + 1)))ˣ × ZMod (p ^ (k - (j.val + 1))) ×
            ZMod (p ^ (k - (j.val + 1)))) ⊕
        (ZMod (p ^ k))ˣ := by
  have hdvd_iff : ∀ {m r : ℕ} (_hm : m ≤ r) (x : ZMod (p ^ r)),
      ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ x ↔ p ^ m ∣ x.val := by
    intro m r hm x
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    constructor
    · rintro ⟨y, hy⟩
      have hmod : (x.val : ℕ) ≡ p ^ m * y.val [MOD p ^ r] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_mul,
          ZMod.natCast_zmod_val, hy]
      have hmod' : x.val % p ^ m = (p ^ m * y.val) % p ^ m := hmod.of_dvd (Nat.pow_dvd_pow p hm)
      rw [Nat.mul_mod_right] at hmod'
      exact Nat.dvd_of_mod_eq_zero hmod'
    · rintro ⟨q, hq⟩
      refine ⟨(q : ZMod (p ^ r)), ?_⟩
      rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]
  have hisUnit_iff : ∀ {r : ℕ} (hr : 1 ≤ r) (x : ZMod (p ^ r)),
      IsUnit x ↔ ¬ ((p ^ 1 : ℕ) : ZMod (p ^ r)) ∣ x := by
    intro r hr x
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    rw [hdvd_iff hr, pow_one, ← ZMod.isUnit_natCast_iff_not_dvd_pow hp hr, ZMod.natCast_zmod_val]
  have hisUnit_castHom : ∀ {s r : ℕ} (_hs : 1 ≤ s) (hsr : s ≤ r) (x : ZMod (p ^ r)),
      IsUnit (ZMod.castHom (Nat.pow_dvd_pow p hsr) (ZMod (p ^ s)) x) → IsUnit x := by
    intro s r hs hsr x hx
    rw [hisUnit_iff (le_trans hs hsr)]
    rintro ⟨q, hq⟩
    have hcast : ZMod.castHom (Nat.pow_dvd_pow p hsr) (ZMod (p ^ s)) x =
        ((p ^ 1 : ℕ) : ZMod (p ^ s)) * ZMod.castHom (Nat.pow_dvd_pow p hsr) (ZMod (p ^ s)) q := by
      rw [hq, map_mul, map_natCast]
    exact (hisUnit_iff hs _).1 hx ⟨_, hcast⟩
  have hcastHom_zero : ∀ {m r : ℕ} (hm : m ≤ r) (x : ZMod (p ^ r)),
      ZMod.castHom (Nat.pow_dvd_pow p hm) (ZMod (p ^ m)) x = 0 ↔
        ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ x := by
    intro m r hm x
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    rw [hdvd_iff hm, ← ZMod.natCast_eq_zero_iff,
      ← ZMod.cast_natCast (Nat.pow_dvd_pow p hm) x.val, ZMod.natCast_zmod_val,
      ZMod.castHom_apply]
  have hcastHom_eq : ∀ {m r : ℕ} (hm : m ≤ r) (x y : ZMod (p ^ r)),
      ZMod.castHom (Nat.pow_dvd_pow p hm) (ZMod (p ^ m)) x =
        ZMod.castHom (Nat.pow_dvd_pow p hm) (ZMod (p ^ m)) y ↔
        ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ (x - y) := by
    intro m r hm x y
    rw [← sub_eq_zero, ← map_sub, hcastHom_zero hm]
  have hcastHom_cast : ∀ {m r : ℕ} (hm : m ≤ r) (x : ZMod (p ^ m)),
      ZMod.castHom (Nat.pow_dvd_pow p hm) (ZMod (p ^ m)) (ZMod.cast x : ZMod (p ^ r)) = x := by
    intro m r hm x
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
    rw [← ZMod.natCast_val x, ZMod.castHom_apply, ZMod.cast_natCast (Nat.pow_dvd_pow p hm),
      ZMod.natCast_zmod_val]
  have hcast_congr : ∀ {a b c : ℕ} (hab : a = b) (x : ZMod (p ^ a)),
      (ZMod.cast (ZMod.ringEquivCongr (congrArg (p ^ ·) hab) x : ZMod (p ^ b)) : ZMod (p ^ c)) =
        (ZMod.cast x : ZMod (p ^ c)) := by
    intro a b c hab x
    have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
    rw [← ZMod.natCast_val, ← ZMod.natCast_val, ZMod.ringEquivCongr_val]
  have hpow_mul : ∀ {m r : ℕ} (_hm : m ≤ r) (x y : ZMod (p ^ r)),
      ((p ^ m : ℕ) : ZMod (p ^ r)) * x = ((p ^ m : ℕ) : ZMod (p ^ r)) * y ↔
        ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le r m)) (ZMod (p ^ (r - m))) x =
          ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le r m)) (ZMod (p ^ (r - m))) y := by
    intro m r hm x y
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    have hr_eq : p ^ r = p ^ m * p ^ (r - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
    have hsub : ((p ^ m : ℕ) : ZMod (p ^ r)) * x = ((p ^ m : ℕ) : ZMod (p ^ r)) * y ↔
        ((p ^ (r - m) : ℕ) : ZMod (p ^ r)) ∣ (x - y) := by
      rw [← sub_eq_zero, ← mul_sub, hdvd_iff (Nat.sub_le r m)]
      constructor
      · intro hmul
        have hdiv : p ^ r ∣ p ^ m * (x - y).val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, hmul]
        have hdiv' : p ^ m * p ^ (r - m) ∣ p ^ m * (x - y).val := hr_eq ▸ hdiv
        exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos m) hdiv'
      · rintro ⟨q, hq⟩
        rw [← ZMod.natCast_zmod_val (x - y), hq, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,
          ← hr_eq, ZMod.natCast_self, zero_mul]
    rw [hsub, hcastHom_eq (Nat.sub_le r m)]
  have hdvd_succ_mul : ∀ {m r : ℕ} (hm : m < r) (x : ZMod (p ^ r)),
      ((p ^ (m + 1) : ℕ) : ZMod (p ^ r)) ∣ ((p ^ m : ℕ) : ZMod (p ^ r)) * x ↔
        ((p ^ 1 : ℕ) : ZMod (p ^ (r - m))) ∣
          ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le r m)) (ZMod (p ^ (r - m))) x := by
    intro m r hm x
    let π := ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le r m)) (ZMod (p ^ (r - m)))
    constructor
    · rintro ⟨y, hy⟩
      rw [pow_succ, Nat.cast_mul, mul_assoc] at hy
      have hxy := (hpow_mul (Nat.le_of_lt hm) x (((p : ℕ) : ZMod (p ^ r)) * y)).1 hy
      rw [map_mul, map_natCast] at hxy
      exact ⟨π y, by simpa [π, pow_one] using hxy⟩
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := ZMod.castHom_surjective (Nat.pow_dvd_pow p (Nat.sub_le r m)) z
      refine ⟨y, ?_⟩
      rw [pow_succ, Nat.cast_mul, mul_assoc]
      refine (hpow_mul (Nat.le_of_lt hm) x (((p : ℕ) : ZMod (p ^ r)) * y)).2 ?_
      rw [map_mul, map_natCast]
      simpa [π, pow_one] using hz
  let intermediateMat : ∀ (j : Fin (k - 1)) (_c : (ZMod (p ^ (j.val + 1)))ˣ),
      ZMod (p ^ (k - (j.val + 1))) → ZMod (p ^ (k - (j.val + 1))) →
      _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
    fun j c t δ =>
      _root_.Matrix.scalar (Fin 2) (ZMod.cast (c : ZMod (p ^ (j.val + 1)))) +
        ((p ^ (j.val + 1) : ℕ) : ZMod (p ^ k)) • (Matrix.companionTwo t δ).map ZMod.cast
  have hintermediate_unit : ∀ (j : Fin (k - 1)) (c : (ZMod (p ^ (j.val + 1)))ˣ)
      (t δ : ZMod (p ^ (k - (j.val + 1)))), IsUnit (intermediateMat j c t δ).det := by
    intro j c t δ
    have h1m : 1 ≤ j.val + 1 := Nat.succ_pos _
    let π₁ := ZMod.castHom (Nat.pow_dvd_pow p hk) (ZMod (p ^ 1))
    refine hisUnit_castHom le_rfl hk _ ?_
    have hp1 : ((p : ZMod (p ^ 1)) ^ (j.val + 1)) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p h1m
    have hmat : (intermediateMat j c t δ).map π₁ =
        _root_.Matrix.scalar (Fin 2) (π₁ (ZMod.cast (c : ZMod (p ^ (j.val + 1))))) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [intermediateMat, _root_.Matrix.scalar_apply, hp1]
    have hdet_sc : (_root_.Matrix.scalar (Fin 2) (π₁ (ZMod.cast (c : ZMod (p ^ (j.val +
      1)))))).det =
        π₁ (ZMod.cast (c : ZMod (p ^ (j.val + 1)))) ^ 2 := by
      simp [_root_.Matrix.scalar_apply, sq]
    rw [π₁.map_det, RingHom.mapMatrix_apply, hmat, hdet_sc]
    have hcunit : IsUnit (π₁ (ZMod.cast (c : ZMod (p ^ (j.val + 1))))) := by
      have : NeZero (p ^ (j.val + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hcast : π₁ (ZMod.cast (c : ZMod (p ^ (j.val + 1)))) =
          ZMod.castHom (Nat.pow_dvd_pow p h1m) (ZMod (p ^ 1)) (c : ZMod (p ^ (j.val + 1))) := by
        have hc_nat : (ZMod.cast (c : ZMod (p ^ (j.val + 1))) : ZMod (p ^ k)) =
            ((c : ZMod (p ^ (j.val + 1))).val : ZMod (p ^ k)) :=
          (ZMod.natCast_val _).symm
        have hc_nat' : (ZMod.cast (c : ZMod (p ^ (j.val + 1))) : ZMod (p ^ 1)) =
            ((c : ZMod (p ^ (j.val + 1))).val : ZMod (p ^ 1)) :=
          (ZMod.natCast_val _).symm
        rw [hc_nat, map_natCast, ZMod.castHom_apply, hc_nat']
      rw [hcast]
      exact c.isUnit.map (ZMod.castHom (Nat.pow_dvd_pow p h1m) (ZMod (p ^ 1)))
    exact hcunit.pow 2
  let intermediateRep : ∀ (j : Fin (k - 1)) (_c : (ZMod (p ^ (j.val + 1)))ˣ),
      ZMod (p ^ (k - (j.val + 1))) → ZMod (p ^ (k - (j.val + 1))) →
      GL (Fin 2) (ZMod (p ^ k)) :=
    fun j c t δ => _root_.Matrix.GeneralLinearGroup.mk'' (intermediateMat j c t δ)
      (hintermediate_unit j c t δ)
  have hbij : Function.Bijective
      (fun x : (ZMod (p ^ k) × (ZMod (p ^ k))ˣ) ⊕
          (Σ j : Fin (k - 1),
            (ZMod (p ^ (j.val + 1)))ˣ × ZMod (p ^ (k - (j.val + 1))) ×
              ZMod (p ^ (k - (j.val + 1)))) ⊕
          (ZMod (p ^ k))ˣ =>
        match x with
        | Sum.inl td => ConjClasses.mk (companion td.1 td.2)
        | Sum.inr (Sum.inl jctd) =>
            ConjClasses.mk (intermediateRep jctd.1 jctd.2.1 jctd.2.2.1 jctd.2.2.2)
        | Sum.inr (Sum.inr c) => ConjClasses.mk (_root_.Matrix.GeneralLinearGroup.scalar (Fin 2) c))
          := by
    have hisConj_sc : ∀ {m : ℕ} {A B : GL (Fin 2) (ZMod (p ^ k))}, IsConj A B →
        (Matrix.IsScalarModPow p m k (A : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) ↔
          Matrix.IsScalarModPow p m k (B : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) := by
      intro m A B hAB
      constructor
      · intro hA
        obtain ⟨P, rfl⟩ := isConj_iff.1 hAB
        simpa [_root_.Matrix.GeneralLinearGroup.coe_mul,
          _root_.Matrix.coe_units_inv] using hA.conj P
      · intro hB
        obtain ⟨P, rfl⟩ := isConj_iff.1 hAB.symm
        simpa [_root_.Matrix.GeneralLinearGroup.coe_mul,
          _root_.Matrix.coe_units_inv] using hB.conj P
    have hsc_le : ∀ {j₁ j₂ : ℕ} (_hj : j₁ ≤ j₂) {M : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))},
        Matrix.IsScalarModPow p j₂ k M → Matrix.IsScalarModPow p j₁ k M := by
      intro j₁ j₂ hj M hM
      rw [Matrix.isScalarModPow_iff] at hM ⊢
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p hj
      have hdvd : ((p ^ j₁ : ℕ) : ZMod (p ^ k)) ∣ ((p ^ j₂ : ℕ) : ZMod (p ^ k)) :=
        ⟨(q : ZMod (p ^ k)), by rw [hq, Nat.cast_mul]⟩
      exact ⟨dvd_trans hdvd hM.1, dvd_trans hdvd hM.2.1, dvd_trans hdvd hM.2.2⟩
    have hconj_scalar : ∀ (P : GL (Fin 2) (ZMod (p ^ k))) (c : ZMod (p ^ k)),
        (P : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) * _root_.Matrix.scalar (Fin 2) c *
          (P : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))⁻¹ =
            _root_.Matrix.scalar (Fin 2) c := by
      intro P c
      have hsc : _root_.Matrix.scalar (Fin 2) c =
        c • (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) := by
        ext a b
        by_cases hab : a = b <;> simp [_root_.Matrix.scalar_apply, hab]
      rw [hsc, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul, _root_.Matrix.mul_one,
        ← _root_.Matrix.coe_units_inv,
        ← _root_.Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          _root_.Matrix.GeneralLinearGroup.coe_one]
    have hinter_sc : ∀ j c t δ, Matrix.IsScalarModPow p (j.val + 1) k
        ((intermediateRep j c t δ : GL (Fin 2) (ZMod (p ^ k))) :
          _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :=
      fun j c t δ =>
        ⟨ZMod.cast (c : ZMod (p ^ (j.val + 1))), (Matrix.companionTwo t δ).map ZMod.cast, rfl⟩
    have hinter_not : ∀ j c t δ, ¬ Matrix.IsScalarModPow p (j.val + 2) k
        ((intermediateRep j c t δ : GL (Fin 2) (ZMod (p ^ k))) :
          _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) := by
      intro j c t δ h
      rw [Matrix.isScalarModPow_iff] at h
      have hm_lt : j.val + 1 < k := Nat.add_lt_of_lt_sub j.isLt
      have hs_pos : 1 ≤ k - (j.val + 1) := Nat.sub_pos_of_lt hm_lt
      have hcast1 : (ZMod.cast (1 : ZMod (p ^ (k - (j.val + 1)))) : ZMod (p ^ k)) = 1 := by
        have : Fact (1 < p ^ (k - (j.val + 1))) :=
          ⟨one_lt_pow₀ hp.one_lt (Nat.sub_ne_zero_of_lt hm_lt)⟩
        rw [← ZMod.natCast_val, ZMod.val_one, Nat.cast_one]
      have h10 : ((intermediateRep j c t δ : GL (Fin 2) (ZMod (p ^ k))) :
          _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0 =
          ((p ^ (j.val + 1) : ℕ) : ZMod (p ^ k)) * 1 := by
        change intermediateMat j c t δ 1 0 = _
        simp [intermediateMat, _root_.Matrix.scalar_apply, hcast1]
      have hdvd : ((p ^ (j.val + 2) : ℕ) : ZMod (p ^ k)) ∣
          ((p ^ (j.val + 1) : ℕ) : ZMod (p ^ k)) * 1 := h10 ▸ h.2.1
      have hdvd1 := (hdvd_succ_mul hm_lt 1).1 hdvd
      rw [map_one] at hdvd1
      exact (hisUnit_iff hs_pos 1).1 isUnit_one hdvd1
    have hcomp_not : ∀ (t : ZMod (p ^ k)) (d : (ZMod (p ^ k))ˣ),
        ¬ Matrix.IsScalarModPow p 1 k
          ((companion t d : GL (Fin 2) (ZMod (p ^ k))) :
            _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) := by
      intro t d h
      rw [Matrix.isScalarModPow_iff] at h
      have h10 : ((companion t d : GL (Fin 2) (ZMod (p ^ k))) :
          _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 1 0 = 1 := by
        simp
      rw [h10] at h
      exact (hisUnit_iff hk 1).1 isUnit_one h.2.1
    have hscal_self : ∀ c : (ZMod (p ^ k))ˣ, Matrix.IsScalarModPow p k k
        ((_root_.Matrix.GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) (ZMod (p ^ k))) :
          _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :=
      fun c => ⟨(c : ZMod (p ^ k)), 0, by simp⟩
    constructor
    · rintro (⟨t₁, d₁⟩ | ⟨j₁, c₁, t₁, δ₁⟩ | c₁) (⟨t₂, d₂⟩ | ⟨j₂, c₂, t₂, δ₂⟩ | c₂) hab
      · simp only [ConjClasses.mk_eq_mk_iff_isConj, isConj_companion_iff] at hab
        rw [hab.1, hab.2]
      · exfalso
        rw [ConjClasses.mk_eq_mk_iff_isConj] at hab
        exact hcomp_not t₁ d₁
          ((hisConj_sc hab).2 (hsc_le (Nat.succ_pos j₂.val) (hinter_sc j₂ c₂ t₂ δ₂)))
      · exfalso
        rw [ConjClasses.mk_eq_mk_iff_isConj] at hab
        exact hcomp_not t₁ d₁ ((hisConj_sc hab).2 (hsc_le hk (hscal_self c₂)))
      · exfalso
        rw [ConjClasses.mk_eq_mk_iff_isConj] at hab
        exact hcomp_not t₂ d₂
          ((hisConj_sc hab).1 (hsc_le (Nat.succ_pos j₁.val) (hinter_sc j₁ c₁ t₁ δ₁)))
      · simp only [ConjClasses.mk_eq_mk_iff_isConj] at hab
        have hj_eq : j₁ = j₂ := by
          ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hinter_not j₁ c₁ t₁ δ₁ ((hisConj_sc hab).2
              (hsc_le (Nat.succ_le_of_lt (Nat.succ_lt_succ hlt)) (hinter_sc j₂ c₂ t₂ δ₂)))
          · exact hinter_not j₂ c₂ t₂ δ₂ ((hisConj_sc hab).1
              (hsc_le (Nat.succ_le_of_lt (Nat.succ_lt_succ hgt)) (hinter_sc j₁ c₁ t₁ δ₁)))
        subst hj_eq
        obtain ⟨P, hP⟩ := isConj_iff.1 hab
        let Pmat : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := P
        let Pinv : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
          ((P⁻¹ : GL (Fin 2) (ZMod (p ^ k))) : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
        have hP_mat : Pmat * intermediateMat j₁ c₁ t₁ δ₁ * Pinv =
            intermediateMat j₁ c₂ t₂ δ₂ := by
          simpa [Pmat, Pinv, _root_.Matrix.GeneralLinearGroup.coe_mul, intermediateRep]
            using congrArg Units.val hP
        have hm_le : j₁.val + 1 ≤ k := Nat.le_of_lt (Nat.add_lt_of_lt_sub j₁.isLt)
        let ι : ZMod (p ^ (k - (j₁.val + 1))) → ZMod (p ^ k) := ZMod.cast
        have hc_eq : c₁ = c₂ := by
          have h00 : (ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k)) -
              (ZMod.cast (c₂ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k)) =
              ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) *
                (((Matrix.companionTwo t₂ δ₂).map ι) 0 0 -
                  (Pmat * (Matrix.companionTwo t₁ δ₁).map ι * Pinv) 0 0) := by
            have h00' := congrFun (congrFun hP_mat 0) 0
            have hcs : Pmat * _root_.Matrix.scalar (Fin 2)
                (ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1)))) * Pinv =
                _root_.Matrix.scalar (Fin 2) (ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1)))) := by
              simpa [Pmat, Pinv, _root_.Matrix.coe_units_inv] using
                hconj_scalar P (ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1))))
            simp only [intermediateMat, _root_.Matrix.mul_add, _root_.Matrix.add_mul,
              _root_.Matrix.mul_smul,
              _root_.Matrix.smul_mul] at h00'
            rw [hcs] at h00'
            simp only [_root_.Matrix.add_apply, _root_.Matrix.scalar_apply,
              _root_.Matrix.diagonal_apply_eq,
              _root_.Matrix.smul_apply, smul_eq_mul] at h00'
            calc (ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k)) -
                  (ZMod.cast (c₂ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k))
                = ((ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k)) +
                    ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) *
                      (Pmat * (Matrix.companionTwo t₁ δ₁).map ι * Pinv) 0 0) -
                    (ZMod.cast (c₂ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k)) -
                    ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) *
                      (Pmat * (Matrix.companionTwo t₁ δ₁).map ι * Pinv) 0 0 := by ring
              _ = ((ZMod.cast (c₂ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k)) +
                    ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) *
                      ((Matrix.companionTwo t₂ δ₂).map ι) 0 0) -
                    (ZMod.cast (c₂ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k)) -
                    ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) *
                      (Pmat * (Matrix.companionTwo t₁ δ₁).map ι * Pinv) 0 0 := by rw [h00']
              _ = ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) *
                    (((Matrix.companionTwo t₂ δ₂).map ι) 0 0 -
                      (Pmat * (Matrix.companionTwo t₁ δ₁).map ι * Pinv) 0 0) := by ring
          have hdvd : ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) ∣
              ((ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k)) -
                (ZMod.cast (c₂ : ZMod (p ^ (j₁.val + 1))) : ZMod (p ^ k))) :=
            ⟨_, h00⟩
          have hcast := (hcastHom_eq hm_le _ _).2 hdvd
          rw [hcastHom_cast hm_le, hcastHom_cast hm_le] at hcast
          exact Units.ext hcast
        subst hc_eq
        have hsmul : ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) •
            (Pmat * (Matrix.companionTwo t₁ δ₁).map ι * Pinv) =
            ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) •
              (Matrix.companionTwo t₂ δ₂).map ι := by
          have hcs : Pmat * _root_.Matrix.scalar (Fin 2)
              (ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1)))) * Pinv =
              _root_.Matrix.scalar (Fin 2) (ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1)))) := by
            simpa [Pmat, Pinv, _root_.Matrix.coe_units_inv] using
              hconj_scalar P (ZMod.cast (c₁ : ZMod (p ^ (j₁.val + 1))))
          simp only [intermediateMat, _root_.Matrix.mul_add, _root_.Matrix.add_mul,
            _root_.Matrix.mul_smul,
            _root_.Matrix.smul_mul] at hP_mat
          rw [hcs] at hP_mat
          exact add_left_cancel hP_mat
        let s := k - (j₁.val + 1)
        let π := ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le k (j₁.val + 1))) (ZMod (p ^ s))
        have hcomp_eq : (P.map π : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) *
            Matrix.companionTwo t₁ δ₁ *
            (((P.map π)⁻¹ : GL (Fin 2) (ZMod (p ^ s))) :
              _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) =
            Matrix.companionTwo t₂ δ₂ := by
          ext a b
          have hab' := congrFun (congrFun hsmul a) b
          simp only [_root_.Matrix.smul_apply, smul_eq_mul] at hab'
          have hcast := (hpow_mul hm_le _ _).1 hab'
          have hc1 : Pmat.map π = ((P.map π : GL (Fin 2) (ZMod (p ^ s))) :
              _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) := rfl
          have hc2 : Pinv.map π = (((P.map π)⁻¹ : GL (Fin 2) (ZMod (p ^ s))) :
              _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) := by
            rw [← _root_.Matrix.GeneralLinearGroup.map_inv]
            rfl
          have hc3 : ((Matrix.companionTwo t₁ δ₁).map ι).map π =
              Matrix.companionTwo t₁ δ₁ := by
            ext u v
            exact hcastHom_cast (Nat.sub_le k (j₁.val + 1)) _
          have hmap1 : π ((Pmat * (Matrix.companionTwo t₁ δ₁).map ι * Pinv) a b) =
              ((P.map π : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) *
                Matrix.companionTwo t₁ δ₁ *
                (((P.map π)⁻¹ : GL (Fin 2) (ZMod (p ^ s))) :
                  _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s)))) a b := by
            change ((Pmat * (Matrix.companionTwo t₁ δ₁).map ι * Pinv).map π) a b = _
            rw [_root_.Matrix.map_mul, _root_.Matrix.map_mul, hc1, hc2, hc3]
          have hmap2 : π (((Matrix.companionTwo t₂ δ₂).map ι) a b) =
              Matrix.companionTwo t₂ δ₂ a b :=
            hcastHom_cast (Nat.sub_le k (j₁.val + 1)) _
          rwa [hmap1, hmap2] at hcast
        have ht_eq : t₁ = t₂ := by
          have htr := congrArg _root_.Matrix.trace hcomp_eq
          rw [_root_.Matrix.trace_mul_cycle, ← _root_.Matrix.GeneralLinearGroup.coe_mul,
            inv_mul_cancel, _root_.Matrix.GeneralLinearGroup.coe_one, _root_.Matrix.one_mul,
            Matrix.trace_companionTwo, Matrix.trace_companionTwo] at htr
          exact htr
        have hδ_eq : δ₁ = δ₂ := by
          have hdet := congrArg _root_.Matrix.det hcomp_eq
          rw [_root_.Matrix.det_mul, _root_.Matrix.det_mul, mul_comm _ (_root_.Matrix.det _),
            ← mul_assoc, ← _root_.Matrix.det_mul, ← _root_.Matrix.GeneralLinearGroup.coe_mul,
              inv_mul_cancel,
            _root_.Matrix.GeneralLinearGroup.coe_one, _root_.Matrix.det_one, one_mul,
            Matrix.det_companionTwo, Matrix.det_companionTwo] at hdet
          exact hdet
        rw [ht_eq, hδ_eq]
      · exfalso
        rw [ConjClasses.mk_eq_mk_iff_isConj] at hab
        have hle : j₁.val + 2 ≤ k := Nat.add_lt_of_lt_sub j₁.isLt
        exact hinter_not j₁ c₁ t₁ δ₁ ((hisConj_sc hab).2 (hsc_le hle (hscal_self c₂)))
      · exfalso
        rw [ConjClasses.mk_eq_mk_iff_isConj] at hab
        exact hcomp_not t₂ d₂ ((hisConj_sc hab).1 (hsc_le hk (hscal_self c₁)))
      · exfalso
        rw [ConjClasses.mk_eq_mk_iff_isConj] at hab
        have hle : j₂.val + 2 ≤ k := Nat.add_lt_of_lt_sub j₂.isLt
        exact hinter_not j₂ c₂ t₂ δ₂ ((hisConj_sc hab).1 (hsc_le hle (hscal_self c₁)))
      · simp only [ConjClasses.mk_eq_mk_iff_isConj] at hab
        have hcenter : _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ ∈
            Subgroup.center (GL (Fin 2) (ZMod (p ^ k))) :=
          Subgroup.mem_center_iff.2 fun g =>
            (_root_.Matrix.GeneralLinearGroup.scalar_commute c₁ g).symm
        have heq := hab.eq_of_left_mem_center hcenter
        have h00 : ((_root_.Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ :
            GL (Fin 2) (ZMod (p ^ k))) : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0 =
            ((_root_.Matrix.GeneralLinearGroup.scalar (Fin 2) c₂ :
            GL (Fin 2) (ZMod (p ^ k))) : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) 0 0 := by
          rw [heq]
        simp only [_root_.Matrix.GeneralLinearGroup.coe_scalar, _root_.Matrix.scalar_apply,
          _root_.Matrix.diagonal_apply_eq] at h00
        rw [Units.ext h00]
    · intro C
      classical
      obtain ⟨A, rfl⟩ := ConjClasses.exists_rep C
      let M : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := A
      let S : Finset ℕ := (Finset.range (k + 1)).filter (fun m => Matrix.IsScalarModPow p m k M)
      have h0 : 0 ∈ S := Finset.mem_filter.2
        ⟨Finset.mem_range.2 (Nat.succ_pos k), by simp [Matrix.isScalarModPow_iff]⟩
      let m := S.max' ⟨0, h0⟩
      have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, h0⟩
      have hm_le : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hm_mem).1)
      have hm_sc : Matrix.IsScalarModPow p m k M := (Finset.mem_filter.1 hm_mem).2
      have hm_max : ∀ r ≤ k, Matrix.IsScalarModPow p r k M → r ≤ m :=
        fun r hr hsc =>
          Finset.le_max' S r (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hr), hsc⟩)
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · have hnot1 : ¬ Matrix.IsScalarModPow p 1 k M := by
          intro h1
          have hle1 := hm_max 1 hk h1
          omega
        obtain ⟨P, hP⟩ := exists_conj_companion_of_not_isScalarModOne hp hk A hnot1
        refine ⟨Sum.inl (M.trace, _root_.Matrix.GeneralLinearGroup.det A), ?_⟩
        exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨P, hP⟩).symm
      · rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
        · rw [hm_eq] at hm_sc
          have hself : M ∈ Set.range (_root_.Matrix.scalar (Fin 2)) := by
            rw [Matrix.isScalarModPow_iff, ZMod.natCast_self] at hm_sc
            simp only [zero_dvd_iff, sub_eq_zero] at hm_sc
            refine ⟨M 0 0, ?_⟩
            ext a b
            fin_cases a <;> fin_cases b <;>
              simp [_root_.Matrix.scalar_apply, hm_sc.1, hm_sc.2.1, hm_sc.2.2]
          obtain ⟨c₀, hc₀⟩ := hself
          have hdet : M.det = c₀ * c₀ := by
            rw [← hc₀]
            simp [_root_.Matrix.scalar_apply, ← sq]
          let u := _root_.Matrix.GeneralLinearGroup.det A
          have hu : (u : ZMod (p ^ k)) = c₀ * c₀ := by
            rw [_root_.Matrix.GeneralLinearGroup.val_det_apply, hdet]
          let c : (ZMod (p ^ k))ˣ :=
            { val := c₀
              inv := c₀ * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
              val_inv := by
                calc c₀ * (c₀ * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)))
                    = (c₀ * c₀) * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by ring
                  _ = (u : ZMod (p ^ k)) * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by
                      rw [← hu]
                  _ = 1 := u.mul_inv
              inv_val := by
                calc (c₀ * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) * c₀
                    = (c₀ * c₀) * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by ring
                  _ = (u : ZMod (p ^ k)) * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by
                      rw [← hu]
                  _ = 1 := u.mul_inv }
          have hA_eq : _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) c = A := by
            ext i j
            rw [_root_.Matrix.GeneralLinearGroup.coe_scalar, hc₀]
          exact ⟨Sum.inr (Sum.inr c), congrArg ConjClasses.mk hA_eq⟩
        · obtain ⟨c₀, N₀, hMN₀⟩ := hm_sc
          have hc₀_unit : IsUnit c₀ := by
            let π₁ := ZMod.castHom (Nat.pow_dvd_pow p hk) (ZMod (p ^ 1))
            refine hisUnit_castHom le_rfl hk c₀ ?_
            have hp1 : ((p : ZMod (p ^ 1)) ^ m) = 0 := by
              rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
              exact pow_dvd_pow p hm_pos
            have hmat : M.map π₁ = _root_.Matrix.scalar (Fin 2) (π₁ c₀) := by
              ext a b
              fin_cases a <;> fin_cases b <;>
                simp [hMN₀, _root_.Matrix.scalar_apply, hp1]
            let u₁ : (ZMod (p ^ 1))ˣ := Units.map π₁ (_root_.Matrix.GeneralLinearGroup.det A)
            have hu₁ : (u₁ : ZMod (p ^ 1)) = π₁ c₀ * π₁ c₀ := by
              have h1 : (u₁ : ZMod (p ^ 1)) = π₁ M.det := by
                rw [← _root_.Matrix.GeneralLinearGroup.val_det_apply]
                rfl
              have h2 : (_root_.Matrix.scalar (Fin 2) (π₁ c₀)).det = π₁ c₀ * π₁ c₀ := by
                simp [_root_.Matrix.scalar_apply, ← sq]
              rw [h1, π₁.map_det, RingHom.mapMatrix_apply, hmat, h2]
            refine ⟨{
              val := π₁ c₀
              inv := π₁ c₀ * ((u₁⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1))
              val_inv := by
                calc π₁ c₀ * (π₁ c₀ * ((u₁⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)))
                    = (π₁ c₀ * π₁ c₀) * ((u₁⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) := by ring
                  _ = (u₁ : ZMod (p ^ 1)) * ((u₁⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) := by
                      rw [← hu₁]
                  _ = 1 := u₁.mul_inv
              inv_val := by
                calc (π₁ c₀ * ((u₁⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1))) * π₁ c₀
                    = (π₁ c₀ * π₁ c₀) * ((u₁⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) := by ring
                  _ = (u₁ : ZMod (p ^ 1)) * ((u₁⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) := by
                      rw [← hu₁]
                  _ = 1 := u₁.mul_inv }, rfl⟩
          let c₀u : (ZMod (p ^ k))ˣ := hc₀_unit.unit
          have hc₀u : (c₀u : ZMod (p ^ k)) = c₀ := hc₀_unit.unit_spec
          let c : (ZMod (p ^ m))ˣ :=
            Units.map (ZMod.castHom (Nat.pow_dvd_pow p hm_le) (ZMod (p ^ m))) c₀u
          have hc_sub : ((p ^ m : ℕ) : ZMod (p ^ k)) ∣
              ((c₀ : ZMod (p ^ k)) - (ZMod.cast (c : ZMod (p ^ m)) : ZMod (p ^ k))) := by
            rw [← hcastHom_eq hm_le, hcastHom_cast hm_le, ← hc₀u]
            rfl
          obtain ⟨r, hr⟩ := hc_sub
          let N₁ : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
            N₀ + _root_.Matrix.scalar (Fin 2) r
          have hMN₁ : M = _root_.Matrix.scalar (Fin 2) (ZMod.cast (c : ZMod (p ^ m))) +
              ((p ^ m : ℕ) : ZMod (p ^ k)) • N₁ := by
            have hc₀_eq : c₀ =
                (ZMod.cast (c : ZMod (p ^ m)) : ZMod (p ^ k)) +
                  ((p ^ m : ℕ) : ZMod (p ^ k)) * r :=
              eq_add_of_sub_eq' hr
            ext a b
            fin_cases a <;> fin_cases b <;>
              simp [hMN₀, N₁, hc₀_eq, _root_.Matrix.scalar_apply] <;>
              ring
          let s := k - m
          have hs_pos : 1 ≤ s := Nat.sub_pos_of_lt hm_lt
          let πs := ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le k m)) (ZMod (p ^ s))
          let Nbar : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s)) := N₁.map πs
          have hNbar_not : ¬ Matrix.IsScalarModPow p 1 s Nbar := by
            intro hsc1
            rw [Matrix.isScalarModPow_iff] at hsc1
            have hm1_le : m + 1 ≤ k := hm_lt
            have hm1_sc : Matrix.IsScalarModPow p (m + 1) k M := by
              rw [Matrix.isScalarModPow_iff]
              have h01 : M 0 1 = ((p ^ m : ℕ) : ZMod (p ^ k)) * N₁ 0 1 := by
                simp [hMN₁, _root_.Matrix.scalar_apply]
              have h10 : M 1 0 = ((p ^ m : ℕ) : ZMod (p ^ k)) * N₁ 1 0 := by
                simp [hMN₁, _root_.Matrix.scalar_apply]
              have h11 : M 1 1 - M 0 0 = ((p ^ m : ℕ) : ZMod (p ^ k)) * (N₁ 1 1 - N₁ 0 0) := by
                simp [hMN₁, _root_.Matrix.scalar_apply]
                ring
              rw [h01, h10, h11, hdvd_succ_mul hm_lt, hdvd_succ_mul hm_lt,
                hdvd_succ_mul hm_lt, map_sub]
              exact hsc1
            have hle := hm_max (m + 1) hm1_le hm1_sc
            omega
          have hgl_conj : ∃ Qbar : GL (Fin 2) (ZMod (p ^ s)),
              (Qbar : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) * Nbar *
                (Qbar : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s)))⁻¹ =
                Matrix.companionTwo Nbar.trace Nbar.det := by
            let cyclicMat : (Fin 2 → ZMod (p ^ s)) → _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s)) :=
              fun v => _root_.Matrix.of fun i j => if j = 0 then v i else Nbar.mulVec v i
            have hmul : ∀ v : Fin 2 → ZMod (p ^ s),
                Nbar * cyclicMat v = cyclicMat v * Matrix.companionTwo Nbar.trace Nbar.det := by
              intro v
              ext a b
              fin_cases a <;> fin_cases b <;>
                simp [cyclicMat, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct,
                  _root_.Matrix.trace_fin_two, _root_.Matrix.det_fin_two, Fin.sum_univ_two] <;>
                ring
            let v₀ : Fin 2 → ZMod (p ^ s) := fun i => if i = 0 then 1 else 0
            let v₁ : Fin 2 → ZMod (p ^ s) := fun i => if i = 0 then 0 else 1
            let v₂ : Fin 2 → ZMod (p ^ s) := fun _ => 1
            have hv_unit : ∃ v : Fin 2 → ZMod (p ^ s), IsUnit (cyclicMat v).det := by
              by_contra! hnot
              simp_rw [hisUnit_iff hs_pos, not_not] at hnot
              have h0 : ((p ^ 1 : ℕ) : ZMod (p ^ s)) ∣ Nbar 1 0 := by
                simpa [cyclicMat, _root_.Matrix.det_fin_two, _root_.Matrix.mulVec, dotProduct,
                  Fin.sum_univ_two,
                  v₀] using hnot v₀
              have h1 : ((p ^ 1 : ℕ) : ZMod (p ^ s)) ∣ Nbar 0 1 := by
                have hneg : ((p ^ 1 : ℕ) : ZMod (p ^ s)) ∣ -Nbar 0 1 := by
                  simpa [cyclicMat, _root_.Matrix.det_fin_two, _root_.Matrix.mulVec, dotProduct,
                    Fin.sum_univ_two,
                    v₁] using hnot v₁
                exact dvd_neg.1 hneg
              have h2 : ((p ^ 1 : ℕ) : ZMod (p ^ s)) ∣
                  (Nbar 1 0 + Nbar 1 1 - (Nbar 0 0 + Nbar 0 1)) := by
                simpa [cyclicMat, _root_.Matrix.det_fin_two, _root_.Matrix.mulVec, dotProduct,
                  Fin.sum_univ_two,
                  v₂] using hnot v₂
              have hdiag : ((p ^ 1 : ℕ) : ZMod (p ^ s)) ∣ (Nbar 1 1 - Nbar 0 0) := by
                have hsum := dvd_add (dvd_sub h2 h0) h1
                have hid : Nbar 1 0 + Nbar 1 1 - (Nbar 0 0 + Nbar 0 1) - Nbar 1 0 + Nbar 0 1 =
                    Nbar 1 1 - Nbar 0 0 := by ring
                rwa [hid] at hsum
              exact hNbar_not ((Matrix.isScalarModPow_iff p 1 s Nbar).2 ⟨h1, h0, hdiag⟩)
            obtain ⟨v, hv⟩ := hv_unit
            let Q : GL (Fin 2) (ZMod (p ^ s)) :=
              _root_.Matrix.GeneralLinearGroup.mk'' (cyclicMat v) hv
            have hQ_val : (Q : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) = cyclicMat v := rfl
            have hQQ : ((Q⁻¹ : GL (Fin 2) (ZMod (p ^ s))) :
                _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) * cyclicMat v = 1 := by
              rw [← hQ_val, ← _root_.Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
                _root_.Matrix.GeneralLinearGroup.coe_one]
            refine ⟨Q⁻¹, ?_⟩
            rw [← _root_.Matrix.coe_units_inv, inv_inv, hQ_val, _root_.Matrix.mul_assoc, hmul v,
              ← _root_.Matrix.mul_assoc, hQQ, _root_.Matrix.one_mul]
          obtain ⟨Qbar, hQbar⟩ := hgl_conj
          let Q0 : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
            (Qbar : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))).map ZMod.cast
          have hQ0_map : Q0.map πs = (Qbar : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) := by
            ext a b
            exact hcastHom_cast (Nat.sub_le k m) _
          have hQ0_det : IsUnit Q0.det := by
            refine hisUnit_castHom hs_pos (Nat.sub_le k m) Q0.det ?_
            rw [πs.map_det, RingHom.mapMatrix_apply, hQ0_map,
              ← _root_.Matrix.GeneralLinearGroup.val_det_apply]
            exact Qbar.det.isUnit
          let Q : GL (Fin 2) (ZMod (p ^ k)) := _root_.Matrix.GeneralLinearGroup.mk'' Q0 hQ0_det
          have hQ_map : Q.map πs = Qbar := by
            ext a b
            exact hcastHom_cast (Nat.sub_le k m) _
          let j : Fin (k - 1) := ⟨m - 1, Nat.sub_lt_sub_right hm_pos hm_lt⟩
          have hj_val : j.val + 1 = m := Nat.sub_add_cancel hm_pos
          have hj_pow : p ^ m = p ^ (j.val + 1) := congrArg (p ^ ·) hj_val.symm
          have hs_pow : p ^ s = p ^ (k - (j.val + 1)) := congrArg (fun x => p ^ (k - x)) hj_val.symm
          let c' : (ZMod (p ^ (j.val + 1)))ˣ :=
            Units.mapEquiv (ZMod.ringEquivCongr hj_pow).toMulEquiv c
          let t : ZMod (p ^ (k - (j.val + 1))) := ZMod.ringEquivCongr hs_pow Nbar.trace
          let δ : ZMod (p ^ (k - (j.val + 1))) := ZMod.ringEquivCongr hs_pow Nbar.det
          refine ⟨Sum.inr (Sum.inl ⟨j, c', t, δ⟩), ?_⟩
          rw [ConjClasses.mk_eq_mk_iff_isConj]
          refine (isConj_iff.2 ⟨Q, Units.ext ?_⟩).symm
          rw [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.GeneralLinearGroup.coe_mul,
            _root_.Matrix.coe_units_inv]
          let Qmat : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := Q
          let Qinv : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
            ((Q⁻¹ : GL (Fin 2) (ZMod (p ^ k))) : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
          have hQ_N₁ : ((p ^ m : ℕ) : ZMod (p ^ k)) • (Qmat * N₁ * Qinv) =
              ((p ^ m : ℕ) : ZMod (p ^ k)) •
                (Matrix.companionTwo Nbar.trace Nbar.det).map ZMod.cast := by
            ext a b
            simp only [_root_.Matrix.smul_apply, smul_eq_mul]
            refine (hpow_mul hm_le _ _).2 ?_
            have hQmap : Qmat.map πs = (Qbar : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) :=
              congrArg Units.val hQ_map
            have hQinvmap : Qinv.map πs =
              (Qbar : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s)))⁻¹ := by
              change (((Q⁻¹).map πs : GL (Fin 2) (ZMod (p ^ s))) :
                _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ s))) = _
              rw [_root_.Matrix.GeneralLinearGroup.map_inv, hQ_map, _root_.Matrix.coe_units_inv]
            have hL : πs ((Qmat * N₁ * Qinv) a b) =
                Matrix.companionTwo Nbar.trace Nbar.det a b := by
              change ((Qmat * N₁ * Qinv).map πs) a b = _
              rw [_root_.Matrix.map_mul, _root_.Matrix.map_mul, hQmap, hQinvmap, hQbar]
            have hR : πs (((Matrix.companionTwo Nbar.trace Nbar.det).map ZMod.cast) a b) =
                Matrix.companionTwo Nbar.trace Nbar.det a b :=
              hcastHom_cast (Nat.sub_le k m) _
            rw [hL, hR]
          have hc_cast : (ZMod.cast (c' : ZMod (p ^ (j.val + 1))) : ZMod (p ^ k)) =
              (ZMod.cast (c : ZMod (p ^ m)) : ZMod (p ^ k)) :=
            hcast_congr hj_val.symm _
          have hcomp_cast : ((Matrix.companionTwo t δ).map ZMod.cast :
              _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) =
              (Matrix.companionTwo Nbar.trace Nbar.det).map ZMod.cast := by
            ext a b
            fin_cases a <;> fin_cases b <;>
              simp only [_root_.Matrix.map_apply, Matrix.companionTwo_def, _root_.Matrix.of_apply,
                Fin.ext_iff,
                Fin.val_zero, Nat.one_ne_zero, ↓reduceIte]
            · rw [← map_zero (ZMod.ringEquivCongr hs_pow)]
              exact hcast_congr (by omega) 0
            · dsimp only [δ]
              rw [← map_neg]
              exact hcast_congr (by omega) (-Nbar.det)
            · rw [← map_one (ZMod.ringEquivCongr hs_pow)]
              exact hcast_congr (by omega) 1
            · exact hcast_congr (by omega) Nbar.trace
          change Qmat * M * Qinv = intermediateMat j c' t δ
          dsimp only [intermediateMat]
          rw [hMN₁, _root_.Matrix.mul_add, _root_.Matrix.add_mul, _root_.Matrix.mul_smul,
            _root_.Matrix.smul_mul]
          have hQ_sc : Qmat * _root_.Matrix.scalar (Fin 2) (ZMod.cast (c : ZMod (p ^ m))) * Qinv =
              _root_.Matrix.scalar (Fin 2) (ZMod.cast (c : ZMod (p ^ m))) := by
            simpa [Qmat, Qinv, _root_.Matrix.coe_units_inv] using
              hconj_scalar Q (ZMod.cast (c : ZMod (p ^ m)))
          rw [hQ_sc, hQ_N₁, hc_cast, hcomp_cast, hj_val]
  exact (Equiv.ofBijective _ hbij).symm

/-- Inverse of `PaperLib.Matrix.GeneralLinearGroup.conjClassesEquivOfPrimePow` on the $j = 0$
(non-scalar modulo $p$) branch. -/
@[simp]
theorem conjClassesEquivOfPrimePow_symm_inl (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (t : ZMod (p ^ k)) (d : (ZMod (p ^ k))ˣ) :
    (conjClassesEquivOfPrimePow p k hp hk).symm (Sum.inl (t, d)) =
      ConjClasses.mk (companion t d) := by
  unfold conjClassesEquivOfPrimePow
  rfl

/-- Inverse of `PaperLib.Matrix.GeneralLinearGroup.conjClassesEquivOfPrimePow` on the $j = k$
(scalar) branch. -/
@[simp]
theorem conjClassesEquivOfPrimePow_symm_inr_inr (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (c : (ZMod (p ^ k))ˣ) :
    (conjClassesEquivOfPrimePow p k hp hk).symm (Sum.inr (Sum.inr c)) =
      ConjClasses.mk (_root_.Matrix.GeneralLinearGroup.scalar (Fin 2) c) := by
  unfold conjClassesEquivOfPrimePow
  rfl

/-- Inverse of `PaperLib.Matrix.GeneralLinearGroup.conjClassesEquivOfPrimePow` on the intermediate
branch $1 \le j < k$, realized by $c I + p^{j+1} \iota(C(t, \delta))$. -/
theorem conjClassesEquivOfPrimePow_symm_inr_inl (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (j : Fin (k - 1)) (c : (ZMod (p ^ (j.val + 1)))ˣ)
    (t δ : ZMod (p ^ (k - (j.val + 1)))) :
    ∃ A : GL (Fin 2) (ZMod (p ^ k)),
      (A : _root_.Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) =
        _root_.Matrix.scalar (Fin 2) (ZMod.cast (c : ZMod (p ^ (j.val + 1)))) +
          ((p ^ (j.val + 1) : ℕ) : ZMod (p ^ k)) •
            (Matrix.companionTwo t δ).map ZMod.cast ∧
      (conjClassesEquivOfPrimePow p k hp hk).symm (Sum.inr (Sum.inl ⟨j, c, t, δ⟩)) =
        ConjClasses.mk A := by
  unfold conjClassesEquivOfPrimePow
  exact ⟨_, rfl, rfl⟩

end Classification

section PrimePowCount

private theorem geomSum_mul_sub_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) * (p - 1) = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp
    have h2 : 1 ≤ p * p ^ n := by
      rw [← pow_succ']
      exact Nat.one_le_pow (n + 1) p hp
    rw [pow_succ']
    zify [hp, h1, h2]
    ring

private theorem pow_sub_one_mul_geomSum {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    p ^ (k - 1) * (p - 1) * (∑ i ∈ Finset.range (k + 1), p ^ i) =
      p ^ (2 * k) - p ^ (k - 1) := by
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (k + 1), p ^ i) = p ^ (k + 1) - 1 := by
    rw [mul_comm, geomSum_mul_sub_one hp (k + 1)]
  rw [mul_assoc, hgeom, Nat.mul_sub_left_distrib, mul_one, ← pow_add,
    show (k - 1) + (k + 1) = 2 * k by omega]

/-- For prime `p` and `1 ≤ k`, the number of conjugacy classes in `GL (Fin 2) (ZMod (p ^ k))` is
`p ^ (2 * k) - p ^ (k - 1)`. -/
theorem natCard_conjClasses_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card (ConjClasses (GL (Fin 2) (ZMod (p ^ k)))) = p ^ (2 * k) - p ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have : ∀ d : ℕ, NeZero (p ^ d) := fun d => ⟨pow_ne_zero d hp.ne_zero⟩
  have hfiber : ∀ j : Fin m,
      Nat.card ((ZMod (p ^ (j.val + 1)))ˣ × ZMod (p ^ ((m + 1) - (j.val + 1))) ×
        ZMod (p ^ ((m + 1) - (j.val + 1)))) = p ^ (2 * m - j.val) * (p - 1) := by
    intro j
    rw [Nat.card_prod, Nat.card_prod]
    simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ZMod.card,
      Nat.totient_prime_pow hp (Nat.succ_pos j.val), Nat.add_sub_add_right]
    have hexp : j.val + ((m - j.val) + (m - j.val)) = 2 * m - j.val := by
      have hj := j.isLt
      omega
    calc
      p ^ j.val * (p - 1) * (p ^ (m - j.val) * p ^ (m - j.val))
          = (p ^ j.val * (p ^ (m - j.val) * p ^ (m - j.val))) * (p - 1) := by ring
      _ = p ^ (j.val + ((m - j.val) + (m - j.val))) * (p - 1) := by
          rw [← pow_add, ← pow_add]
      _ = p ^ (2 * m - j.val) * (p - 1) := by rw [hexp]
  rw [Nat.card_congr (conjClassesEquivOfPrimePow p (m + 1) hp hk), Nat.card_sum, Nat.card_sum,
    Nat.card_prod, Nat.card_sigma, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk,
    show m.succ - 1 = m from rfl]
  simp_rw [hfiber]
  have hsum_mid : (∑ j : Fin m, p ^ (2 * m - j.val) * (p - 1)) =
      (∑ i ∈ Finset.range m, p ^ (m + 1 + i)) * (p - 1) := by
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => p ^ (2 * m - j)) m]
    have href : (∑ j ∈ Finset.range m, p ^ (2 * m - j)) =
        ∑ i ∈ Finset.range m, p ^ (m + 1 + i) := by
      have href' := Finset.sum_range_reflect (fun i => p ^ (m + 1 + i)) m
      refine Eq.trans ?_ href'
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      congr 1
      omega
    rw [href]
  have hsum_tot : p ^ (m + 1) * (p ^ m * (p - 1)) +
      ((∑ i ∈ Finset.range m, p ^ (m + 1 + i)) * (p - 1) + p ^ m * (p - 1)) =
      p ^ m * (p - 1) * (∑ i ∈ Finset.range (m + 2), p ^ i) := by
    have hsplit : (∑ i ∈ Finset.range (m + 2), p ^ i) =
        1 + (∑ i ∈ Finset.range m, p ^ (i + 1)) + p ^ (m + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [pow_zero]
      ring
    rw [hsplit]
    have hmul_sum : p ^ m * (∑ i ∈ Finset.range m, p ^ (i + 1)) =
        ∑ i ∈ Finset.range m, p ^ (m + 1 + i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_add]
      congr 1
      omega
    calc
      p ^ (m + 1) * (p ^ m * (p - 1)) +
          ((∑ i ∈ Finset.range m, p ^ (m + 1 + i)) * (p - 1) + p ^ m * (p - 1))
          = (p ^ m + (∑ i ∈ Finset.range m, p ^ (m + 1 + i)) + p ^ (2 * m + 1)) * (p - 1) := by
            rw [show p ^ (m + 1) * (p ^ m * (p - 1)) = p ^ (2 * m + 1) * (p - 1) by
              rw [← mul_assoc, ← pow_add, show (m + 1) + m = 2 * m + 1 by omega]]
            ring
      _ = (p ^ m * 1 + p ^ m * (∑ i ∈ Finset.range m, p ^ (i + 1)) +
            p ^ m * p ^ (m + 1)) * (p - 1) := by
          rw [mul_one, hmul_sum, ← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
      _ = p ^ m * (p - 1) * (1 + (∑ i ∈ Finset.range m, p ^ (i + 1)) + p ^ (m + 1)) := by
          ring
  rw [hsum_mid, show m.succ = m + 1 from rfl, hsum_tot]
  exact pow_sub_one_mul_geomSum hp.one_le hk

/-- For prime `p` and `1 ≤ k`, the number of conjugacy classes in `GL (Fin 2) (ZMod (p ^ k))`
equals `(p ^ k).totient * ArithmeticFunction.sigma 1 (p ^ k)`. -/
theorem natCard_conjClasses_zmod_prime_pow_eq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card (ConjClasses (GL (Fin 2) (ZMod (p ^ k)))) =
      (p ^ k).totient * ArithmeticFunction.sigma 1 (p ^ k) := by
  rw [natCard_conjClasses_zmod_prime_pow hp hk, Nat.totient_prime_pow hp hk,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  exact (pow_sub_one_mul_geomSum hp.one_le hk).symm

end PrimePowCount

section GeneralModulus

private def transvectionZero (m : ℕ) : GL (Fin 2) (ZMod 0) where
  val := _root_.Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else (m : ZMod 0)) else (if j = 0 then 0 else 1)
  inv := _root_.Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else -(m : ZMod 0)) else (if j = 0 then 0 else 1)
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

private theorem dvd_of_isConj_transvectionZero {m₁ m₂ : ℕ}
    (h : IsConj (transvectionZero m₁) (transvectionZero m₂)) : m₁ ∣ m₂ := by
  obtain ⟨P, hP⟩ := isConj_iff.1 h
  let E : _root_.Matrix (Fin 2) (Fin 2) (ZMod 0) :=
    _root_.Matrix.of fun i j => if i = 0 then (if j = 0 then 0 else 1) else 0
  have hT : ∀ m : ℕ, ((transvectionZero m : GL (Fin 2) (ZMod 0)) :
      _root_.Matrix (Fin 2) (Fin 2) (ZMod 0)) = 1 + (m : ZMod 0) • E := by
    intro m
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transvectionZero, E]
  have hP_mat := congrArg Units.val hP
  rw [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.GeneralLinearGroup.coe_mul,
    _root_.Matrix.coe_units_inv, hT m₁, hT m₂, _root_.Matrix.mul_add, _root_.Matrix.add_mul,
    _root_.Matrix.mul_one, ← _root_.Matrix.coe_units_inv,
      ← _root_.Matrix.GeneralLinearGroup.coe_mul,
    mul_inv_cancel, _root_.Matrix.GeneralLinearGroup.coe_one, _root_.Matrix.mul_smul,
      _root_.Matrix.smul_mul] at hP_mat
  have hsmul : (m₁ : ZMod 0) •
      ((P : _root_.Matrix (Fin 2) (Fin 2) (ZMod 0)) * E *
        ((P⁻¹ : GL (Fin 2) (ZMod 0)) : _root_.Matrix (Fin 2) (Fin 2) (ZMod 0))) =
      (m₂ : ZMod 0) • E :=
    add_left_cancel hP_mat
  have h01 := congrFun (congrFun hsmul 0) 1
  simp only [_root_.Matrix.smul_apply, smul_eq_mul, E, _root_.Matrix.of_apply, ↓reduceIte,
    one_ne_zero,
    mul_one] at h01
  exact Int.natCast_dvd_natCast.1 ⟨_, h01.symm⟩

/-- `ConjClasses (GL (Fin 2) (ZMod 0))` is infinite, witnessed by upper-triangular
transvections. -/
theorem infinite_conjClasses_zmod_zero :
    Infinite (ConjClasses (GL (Fin 2) (ZMod 0))) := by
  refine Infinite.of_injective (fun m : ℕ => ConjClasses.mk (transvectionZero m)) fun m₁ m₂ h => ?_
  rw [ConjClasses.mk_eq_mk_iff_isConj] at h
  exact Nat.dvd_antisymm (dvd_of_isConj_transvectionZero h)
    (dvd_of_isConj_transvectionZero h.symm)

/-- For `n = 0`, `Nat.card (ConjClasses (GL (Fin 2) (ZMod 0))) = 0`. -/
theorem natCard_conjClasses_zmod_zero :
    Nat.card (ConjClasses (GL (Fin 2) (ZMod 0))) = 0 := by
  have : Infinite (ConjClasses (GL (Fin 2) (ZMod 0))) := infinite_conjClasses_zmod_zero
  exact Nat.card_eq_zero_of_infinite

private def glProdEquiv {R S : Type*} [CommRing R] [CommRing S] :
    GL (Fin 2) (R × S) ≃* GL (Fin 2) R × GL (Fin 2) S where
  toFun g := (g.map (RingHom.fst R S), g.map (RingHom.snd R S))
  invFun gh :=
    { val := _root_.Matrix.of fun i j => (gh.1 i j, gh.2 i j)
      inv := _root_.Matrix.of fun i j => (gh.1⁻¹ i j, gh.2⁻¹ i j)
      val_inv := by
        ext i j
        · have h : ((gh.1 * gh.1⁻¹ : GL (Fin 2) R) : _root_.Matrix (Fin 2) (Fin 2) R) i j =
              (1 : _root_.Matrix (Fin 2) (Fin 2) R) i j := by
            rw [mul_inv_cancel, _root_.Matrix.GeneralLinearGroup.coe_one]
          simp only [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.mul_apply,
            Fin.sum_univ_two,
            _root_.Matrix.of_apply, _root_.Matrix.one_apply, Prod.fst_add, Prod.fst_mul] at h ⊢
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, Prod.fst_one] at h ⊢
            exact h
          · simp only [hij, ↓reduceIte, Prod.fst_zero] at h ⊢
            exact h
        · have h : ((gh.2 * gh.2⁻¹ : GL (Fin 2) S) : _root_.Matrix (Fin 2) (Fin 2) S) i j =
              (1 : _root_.Matrix (Fin 2) (Fin 2) S) i j := by
            rw [mul_inv_cancel, _root_.Matrix.GeneralLinearGroup.coe_one]
          simp only [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.mul_apply,
            Fin.sum_univ_two,
            _root_.Matrix.of_apply, _root_.Matrix.one_apply, Prod.snd_add, Prod.snd_mul] at h ⊢
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, Prod.snd_one] at h ⊢
            exact h
          · simp only [hij, ↓reduceIte, Prod.snd_zero] at h ⊢
            exact h
      inv_val := by
        ext i j
        · have h : ((gh.1⁻¹ * gh.1 : GL (Fin 2) R) : _root_.Matrix (Fin 2) (Fin 2) R) i j =
              (1 : _root_.Matrix (Fin 2) (Fin 2) R) i j := by
            rw [inv_mul_cancel, _root_.Matrix.GeneralLinearGroup.coe_one]
          simp only [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.mul_apply,
            Fin.sum_univ_two,
            _root_.Matrix.of_apply, _root_.Matrix.one_apply, Prod.fst_add, Prod.fst_mul] at h ⊢
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, Prod.fst_one] at h ⊢
            exact h
          · simp only [hij, ↓reduceIte, Prod.fst_zero] at h ⊢
            exact h
        · have h : ((gh.2⁻¹ * gh.2 : GL (Fin 2) S) : _root_.Matrix (Fin 2) (Fin 2) S) i j =
              (1 : _root_.Matrix (Fin 2) (Fin 2) S) i j := by
            rw [inv_mul_cancel, _root_.Matrix.GeneralLinearGroup.coe_one]
          simp only [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.mul_apply,
            Fin.sum_univ_two,
            _root_.Matrix.of_apply, _root_.Matrix.one_apply, Prod.snd_add, Prod.snd_mul] at h ⊢
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, Prod.snd_one] at h ⊢
            exact h
          · simp only [hij, ↓reduceIte, Prod.snd_zero] at h ⊢
            exact h }
  left_inv g := by
    ext i j <;> rfl
  right_inv gh := by
    ext <;> rfl
  map_mul' g₁ g₂ := by
    ext <;> rfl

/-- For `n = 1`, `Nat.card (ConjClasses (GL (Fin 2) (ZMod 1))) = 1`. -/
theorem natCard_conjClasses_zmod_one :
    Nat.card (ConjClasses (GL (Fin 2) (ZMod 1))) = 1 := by
  have : Subsingleton (ConjClasses (GL (Fin 2) (ZMod 1))) :=
    ⟨fun C D => by
      obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
      obtain ⟨b, rfl⟩ := ConjClasses.exists_rep D
      rw [Subsingleton.elim a b]⟩
  exact Nat.card_of_subsingleton (ConjClasses.mk 1)

/-- For every `n : ℕ`, the number of conjugacy classes in `GL (Fin 2) (ZMod n)` equals
`n.totient * ArithmeticFunction.sigma 1 n`. -/
theorem natCard_conjClasses_zmod (n : ℕ) :
    Nat.card (ConjClasses (GL (Fin 2) (ZMod n))) =
      n.totient * ArithmeticFunction.sigma 1 n := by
  induction n using Nat.recOnPrimePow with
  | zero =>
    rw [natCard_conjClasses_zmod_zero, Nat.totient_zero, zero_mul]
  | one =>
    rw [natCard_conjClasses_zmod_one, Nat.totient_one, ArithmeticFunction.sigma_one, mul_one]
  | prime_pow_mul a p k hp hpa hk iha =>
    have hcop : (p ^ k).Coprime a := (hp.coprime_iff_not_dvd.2 hpa).pow_left k
    have e : GL (Fin 2) (ZMod (p ^ k * a)) ≃*
        GL (Fin 2) (ZMod (p ^ k)) × GL (Fin 2) (ZMod a) :=
      (_root_.Matrix.GeneralLinearGroup.mapEquiv (Fin 2) (ZMod.chineseRemainder hcop)).trans
        glProdEquiv
    rw [Nat.card_congr e.conjClassesEquiv, ConjClasses.natCard_prod,
      natCard_conjClasses_zmod_prime_pow_eq hp hk, iha,
      Nat.totient_mul hcop, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    ring

/-- For every positive modulus `n : ℕ`, `Fintype.card (ConjClasses (GL (Fin 2) (ZMod n)))`
equals `n.totient * ArithmeticFunction.sigma 1 n`. -/
theorem card_conjClasses_zmod (n : ℕ) [NeZero n] :
    Fintype.card (ConjClasses (GL (Fin 2) (ZMod n))) =
      n.totient * ArithmeticFunction.sigma 1 n := by
  rw [Fintype.card_eq_nat_card, natCard_conjClasses_zmod]

/-- For `n = 2`, `GL (Fin 2) (ZMod 2)` has `3` conjugacy classes. -/
theorem natCard_conjClasses_zmod_two :
    Nat.card (ConjClasses (GL (Fin 2) (ZMod 2))) = 3 := by
  simpa using natCard_conjClasses_zmod_prime_pow Nat.prime_two le_rfl

/-- For `n = 4`, `GL (Fin 2) (ZMod 4)` has `14` conjugacy classes. -/
theorem natCard_conjClasses_zmod_four :
    Nat.card (ConjClasses (GL (Fin 2) (ZMod 4))) = 14 := by
  have h := natCard_conjClasses_zmod_prime_pow Nat.prime_two (by decide : 1 ≤ 2)
  simpa using h

end GeneralModulus

end Matrix.GeneralLinearGroup

end PaperLib
