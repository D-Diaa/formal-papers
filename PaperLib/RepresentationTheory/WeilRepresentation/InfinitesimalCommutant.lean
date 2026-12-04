module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinitesimal Double-Commutant Duality on Polynomial Fock Modules

This module formalizes Roger Howe's polynomial Fock Weyl-algebra operators, infinitesimal
unitary dual-pair realizations for $(U(p, q), U(r, s))$, associative double-commutant
multiplicity-free block splitting, and lowest-$K'$-type harmonic generation in characteristic zero.

## References

* R. Howe (1989), *Transcending classical invariant theory*, J. Amer. Math. Soc. 2, 535-552,
  Thm. 1, Thm. 2, and Sec. 3-4.
* R. Howe (1989), *Remarks on classical invariant theory*, Trans. Amer. Math. Soc. 313,
  539-570, Thm. 7 and Thm. 8.
-/

@[expose] public section

namespace RepresentationTheory.WeilRepresentation.InfinitesimalCommutant

/-! ### Section 1: Polynomial Fock Weyl Algebra and Scalar Commutant Rigidity -/

private theorem by_eq_ne {α : Type*} {P : Prop} (x y : α) (h₁ : x = y → P) (h₂ : x ≠ y → P) :
    P := (eq_or_ne x y).elim h₁ h₂
/-- Coordinate creation operator $P \mapsto X_i P$ on `MvPolynomial σ K`. -/
noncomputable def fockMulOp {K σ : Type*} [CommSemiring K] (i : σ) :
    Module.End K (MvPolynomial σ K) := LinearMap.mulLeft K (MvPolynomial.X i)
/-- Evaluation of `fockMulOp` on a multivariate polynomial. -/
@[scoped simp] theorem fockMulOp_apply {K σ : Type*} [CommSemiring K] (i : σ)
    (P : MvPolynomial σ K) : fockMulOp i P = MvPolynomial.X i * P := rfl
/-- Coordinate partial-derivative annihilation operator $P \mapsto \partial_i P$. -/
noncomputable def fockDerivOp {K σ : Type*} [CommSemiring K] (i : σ) :
    Module.End K (MvPolynomial σ K) := (MvPolynomial.pderiv i).toLinearMap
/-- Evaluation of `fockDerivOp` on a multivariate polynomial. -/
@[scoped simp] theorem fockDerivOp_apply {K σ : Type*} [CommSemiring K] (i : σ)
    (P : MvPolynomial σ K) : fockDerivOp i P = MvPolynomial.pderiv i P := rfl
/-- Associative Lie commutator $[A, B] = A B - B A$ in `Module.End K V`. -/
def endoBracket {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (A B : Module.End K V) : Module.End K V := A * B - B * A
/-- Pointwise evaluation of `endoBracket`. -/
@[scoped simp] theorem endoBracket_apply {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (A B : Module.End K V) (v : V) : endoBracket A B v = A (B v) - B (A v) := rfl
/-- Jacobi identity for `endoBracket` on `Module.End K V`. -/
theorem endoBracket_jacobi {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (A B C : Module.End K V) : endoBracket A (endoBracket B C) +
      endoBracket B (endoBracket C A) + endoBracket C (endoBracket A B) = 0 := by
  simp only [endoBracket, mul_sub, sub_mul, mul_assoc]
  abel

section BracketHelpers
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
private theorem bracket_skew (A B : Module.End K V) : endoBracket A B = -endoBracket B A :=
  (neg_sub (B * A) (A * B)).symm
private theorem bracket_add_left (A₁ A₂ B : Module.End K V) :
    endoBracket (A₁ + A₂) B = endoBracket A₁ B + endoBracket A₂ B := by
  simp only [endoBracket, add_mul, mul_add]
  abel
private theorem bracket_add_right (A B₁ B₂ : Module.End K V) :
    endoBracket A (B₁ + B₂) = endoBracket A B₁ + endoBracket A B₂ := by
  simp only [endoBracket, add_mul, mul_add]
  abel
private theorem bracket_sub_left (A₁ A₂ B : Module.End K V) :
    endoBracket (A₁ - A₂) B = endoBracket A₁ B - endoBracket A₂ B := by
  simp only [endoBracket, sub_mul, mul_sub]
  abel
private theorem bracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → Module.End K V)
    (B : Module.End K V) : endoBracket (∑ i ∈ s, f i) B = ∑ i ∈ s, endoBracket (f i) B := by
  classical
  exact s.induction_on (by simp [endoBracket]) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, bracket_add_left, ih, Finset.sum_insert ha]
private theorem bracket_sum_right {ι : Type*} (A : Module.End K V) (s : Finset ι)
    (f : ι → Module.End K V) : endoBracket A (∑ i ∈ s, f i) = ∑ i ∈ s, endoBracket A (f i) := by
  classical
  exact s.induction_on (by simp [endoBracket]) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, bracket_add_right, ih, Finset.sum_insert ha]
private theorem bracket_mul_right (A B C : Module.End K V) :
    endoBracket A (B * C) = endoBracket A B * C + B * endoBracket A C := by
  simp only [endoBracket, sub_mul, mul_sub, mul_assoc]
  abel
private theorem bracket_mul_left (A B C : Module.End K V) :
    endoBracket (A * B) C = A * endoBracket B C + endoBracket A C * B := by
  simp only [endoBracket, sub_mul, mul_sub, mul_assoc]
  abel
private theorem bracket_sum_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : ι₁ → Module.End K V) (g : ι₂ → Module.End K V)
    (h : ∀ i j, endoBracket (f i) (g j) = 0) : endoBracket (∑ i, f i) (∑ j, g j) = 0 := by
  rw [bracket_sum_left]
  exact Finset.sum_eq_zero fun i _ ↦ (bracket_sum_right _ _ _).trans
    (Finset.sum_eq_zero fun j _ ↦ h i j)
end BracketHelpers

/-- Coordinate creation operators commute pairwise: $[X_i, X_j] = 0$. -/
@[scoped simp] theorem weyl_comm_mul {K σ : Type*} [CommRing K] (i j : σ) :
    endoBracket (fockMulOp (K := K) i) (fockMulOp j) = 0 :=
  LinearMap.ext fun P ↦ sub_eq_zero.mpr (mul_left_comm _ _ P)
/-- Partial-derivative annihilation operators commute pairwise: $[\partial_i, \partial_j] = 0$. -/
@[scoped simp] theorem weyl_comm_deriv {K σ : Type*} [CommRing K] (i j : σ) :
    endoBracket (fockDerivOp (K := K) i) (fockDerivOp j) = 0 :=
  LinearMap.ext fun P ↦ sub_eq_zero.mpr (MvPolynomial.pderiv_comm i j P)
private theorem weyl_comm_same {K σ : Type*} [CommRing K] (i : σ) :
    endoBracket (fockDerivOp (K := K) i) (fockMulOp i) = 1 := LinearMap.ext fun P ↦ by
  simp only [endoBracket_apply, fockDerivOp_apply, fockMulOp_apply, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_self, one_apply_eq_self]
  ring
private theorem weyl_comm_ne {K σ : Type*} [CommRing K] {i j : σ} (hij : i ≠ j) :
    endoBracket (fockDerivOp (K := K) i) (fockMulOp j) = 0 := LinearMap.ext fun P ↦ by
  simp only [endoBracket_apply, fockDerivOp_apply, fockMulOp_apply, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_of_ne hij.symm, LinearMap.zero_apply]
  ring
/-- Canonical Heisenberg-Weyl commutation relation $[\partial_i, X_j] = \delta_{i, j} \cdot 1$. -/
theorem weyl_comm_deriv_mul {K σ : Type*} [CommRing K] [DecidableEq σ] (i j : σ) :
    endoBracket (fockDerivOp (K := K) i) (fockMulOp j) =
      if i = j then (1 : Module.End K (MvPolynomial σ K)) else 0 :=
  by_eq_ne i j (fun h ↦ by simp [h, weyl_comm_same]) (fun h ↦ by simp [h, weyl_comm_ne h])
/-- Euler degree operator $E = \sum_{i \in \sigma} X_i \partial_i$ on `MvPolynomial σ K`. -/
noncomputable def fockEulerOp {K σ : Type*} [CommSemiring K] [Fintype σ] :
    Module.End K (MvPolynomial σ K) := ∑ i : σ, fockMulOp i * fockDerivOp i
/-- `fockEulerOp` acts by scalar multiplication by $d$ on degree-$d$ homogeneous polynomials. -/
theorem fockEulerOp_homog {K σ : Type*} [CommSemiring K] [Fintype σ]
    {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d) : fockEulerOp P = d • P := by
  simpa [fockEulerOp] using hP.sum_X_mul_pderiv
/-- `fockDerivOp i` sends homogeneous polynomials of degree $d \ge 1$ to degree $d - 1$. -/
theorem fockDerivOp_homog {K σ : Type*} [CommSemiring K] (i : σ)
    {P : MvPolynomial σ K} {d : ℕ} (hd : 1 ≤ d) (hP : P.IsHomogeneous d) :
    (fockDerivOp i P).IsHomogeneous (d - 1) :=
  MvPolynomial.IsWeightedHomogeneous.pderiv hP (Nat.sub_add_cancel hd)
/-- Positive Euler grading $[E, X_i] = X_i$ of coordinate creation operators. -/
theorem euler_comm_mul {K σ : Type*} [CommRing K] [Fintype σ] (i : σ) :
    endoBracket (fockEulerOp (K := K) (σ := σ)) (fockMulOp i) = fockMulOp i := by
  classical
  rw [fockEulerOp, bracket_sum_left]
  have hterm (j : σ) : endoBracket (fockMulOp (K := K) j * fockDerivOp j) (fockMulOp i) =
      if j = i then fockMulOp (K := K) i else 0 := by
    rw [bracket_mul_left, weyl_comm_mul, zero_mul, add_zero, weyl_comm_deriv_mul]
    exact by_eq_ne j i (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  simp [hterm]
/-- Negative Euler grading $[E, \partial_i] = -\partial_i$ of annihilation operators. -/
theorem euler_comm_deriv {K σ : Type*} [CommRing K] [Fintype σ] (i : σ) :
    endoBracket (fockEulerOp (K := K) (σ := σ)) (fockDerivOp i) = -(fockDerivOp (K := K) i) := by
  classical
  rw [fockEulerOp, bracket_sum_left]
  have hterm (j : σ) : endoBracket (fockMulOp (K := K) j * fockDerivOp j) (fockDerivOp i) =
      -(if i = j then fockDerivOp (K := K) i else 0) := by
    rw [bracket_mul_left, weyl_comm_deriv, mul_zero, zero_add,
      bracket_skew (fockMulOp (K := K) j) (fockDerivOp (K := K) i), weyl_comm_deriv_mul]
    exact by_eq_ne i j (fun h ↦ LinearMap.ext fun P ↦ by simp [h]) (fun h ↦ by simp [h])
  simp [hterm, Finset.sum_neg_distrib]
/-- In characteristic zero, all partial derivatives vanish iff $P$ is a constant polynomial. -/
theorem forall_deriv_zero_iff {K σ : Type*} [Field K] [CharZero K] {P : MvPolynomial σ K} :
    (∀ i : σ, fockDerivOp i P = 0) ↔ P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
  refine ⟨fun hP ↦ ?_, fun hP i ↦ by rw [hP, fockDerivOp_apply, MvPolynomial.pderiv_C]⟩
  ext m
  refine by_eq_ne m 0 (fun hm ↦ by simp [hm, MvPolynomial.constantCoeff_eq]) fun hm ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i : σ, m i ≠ 0 := by
    by_contra hall
    exact hm (Finsupp.ext fun j ↦ not_ne_iff.mp (forall_not_of_not_exists hall j))
  obtain ⟨k, hmi⟩ := Nat.exists_eq_succ_of_ne_zero hi
  classical
  let m₀ : σ →₀ ℕ := m.update i k
  have hm₀_i : m₀ i = k := by simp [m₀]
  have hm_eq : m₀ + Finsupp.single i 1 = m := Finsupp.ext fun j ↦
    by_eq_ne j i (fun h ↦ by simp [h, m₀, hmi]) (fun h ↦ by simp [m₀, h])
  have hcoeff := congr_arg (fun Q ↦ Q.coeff m₀) (hP i)
  simp only [fockDerivOp_apply, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero,
    hm_eq, hm₀_i] at hcoeff
  have hne : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [(mul_eq_zero.mp hcoeff).resolve_right hne, MvPolynomial.coeff_C]
  simp [Ne.symm hm]
/-- Associative commutant subalgebra $\{T \mid \forall A \in S,\, A T = T A\}$. -/
def endCommutant {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (S : Subalgebra K (Module.End K V)) : Subalgebra K (Module.End K V) :=
  Subalgebra.centralizer K (S : Set (Module.End K V))
/-- Membership characterization for `endCommutant`. -/
@[scoped simp] theorem mem_endCommutant_iff {K V : Type*} [CommSemiring K] [AddCommMonoid V]
    [Module K V] {S : Subalgebra K (Module.End K V)} {T : Module.End K V} :
    T ∈ endCommutant S ↔ ∀ A ∈ S, A * T = T * A := by
  rw [endCommutant, Subalgebra.mem_centralizer_iff]
  rfl
/-- Inclusion of every operator subalgebra in its double commutant and triple stabilization. -/
theorem triple_commutant_eq {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (S : Subalgebra K (Module.End K V)) : S ≤ endCommutant (endCommutant S) ∧
      endCommutant (endCommutant (endCommutant S)) = endCommutant S := by
  have hle (R : Subalgebra K (Module.End K V)) : R ≤ endCommutant (endCommutant R) :=
    fun A hA ↦ mem_endCommutant_iff.mpr fun _ hT ↦ (mem_endCommutant_iff.mp hT A hA).symm
  exact ⟨hle S, le_antisymm (fun _ hT ↦ mem_endCommutant_iff.mpr fun A hA ↦
    mem_endCommutant_iff.mp hT A (hle S hA)) (hle (endCommutant S))⟩
/-- Polynomial Weyl subalgebra generated by all creation and annihilation operators. -/
noncomputable def weylSubalg (K σ : Type*) [CommSemiring K] :
    Subalgebra K (Module.End K (MvPolynomial σ K)) :=
  Algebra.adjoin K (Set.range (fockMulOp (K := K) (σ := σ)) ∪
    Set.range (fockDerivOp (K := K) (σ := σ)))
private theorem comm_mul_eq {K σ : Type*} [CommSemiring K] {T : Module.End K (MvPolynomial σ K)}
    (hT : ∀ i : σ, fockMulOp i * T = T * fockMulOp i) (P : MvPolynomial σ K) : T P = P * T 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : MvPolynomial.C a = a • (1 : MvPolynomial σ K) := by
      rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
    rw [h1, map_smul, smul_mul_assoc, one_mul]
  | add p q hp hq => rw [map_add, hp, hq, add_mul]
  | mul_X p i ih =>
    have hcomm := LinearMap.congr_fun (hT i) p
    simp only [mul_apply_eq_comp, fockMulOp_apply] at hcomm
    rw [mul_comm p (MvPolynomial.X i), ← hcomm, ih]
    ring
/-- Schur scalar rigidity of the polynomial Weyl algebra in characteristic zero. -/
theorem mem_commutant_weyl_iff {K σ : Type*} [Field K] [CharZero K]
    {T : Module.End K (MvPolynomial σ K)} : T ∈ endCommutant (weylSubalg K σ) ↔
      ∃ c : K, T = c • (1 : Module.End K (MvPolynomial σ K)) := by
  refine ⟨fun hT ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ mem_endCommutant_iff.mpr fun _ _ ↦
    LinearMap.ext fun P ↦ by simp⟩
  have hmul (i : σ) :=
    mem_endCommutant_iff.mp hT _ (Algebra.subset_adjoin (Set.mem_union_left _ ⟨i, rfl⟩))
  have hder (i : σ) :=
    mem_endCommutant_iff.mp hT _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩))
  have hT1 (i : σ) : fockDerivOp i (T 1) = 0 := by
    simpa only [mul_apply_eq_comp, fockDerivOp_apply, MvPolynomial.pderiv_one, map_zero] using
      LinearMap.congr_fun (hder i) 1
  have hT1_const := forall_deriv_zero_iff.mp hT1
  refine ⟨MvPolynomial.constantCoeff (T 1), LinearMap.ext fun P ↦ ?_⟩
  rw [comm_mul_eq hmul P, LinearMap.smul_apply, one_apply_eq_self, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, ← hT1_const, mul_comm]
/-- Positive-characteristic sharpness of Weyl commutant rigidity over `ZMod 2`. -/
theorem sharp_zmod2_weyl_comm :
    LinearMap.mulLeft (ZMod 2) ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ^ 2) ∈
      endCommutant (weylSubalg (ZMod 2) (Fin 2)) ∧ ¬∃ c : ZMod 2,
        LinearMap.mulLeft (ZMod 2) ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2) =
          c • (1 : Module.End (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))) := by
  set Q : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 ^ 2
  set M : Module.End (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) := LinearMap.mulLeft (ZMod 2) Q
  have hQ_der (i : Fin 2) : MvPolynomial.pderiv i Q = 0 := by
    have hz : ((2 : ZMod 2) : ZMod 2) = 0 := rfl
    have htwo : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congr_arg (MvPolynomial.C (R := ZMod 2) (σ := Fin 2)) hz
    rw [MvPolynomial.pderiv_pow, Nat.cast_ofNat, htwo, zero_mul, zero_mul]
  constructor
  · refine mem_endCommutant_iff.mpr fun A hA ↦ Algebra.adjoin_induction ?_ ?_ ?_ ?_ hA
    · rintro B (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine LinearMap.ext fun P ↦ ?_
        simp only [mul_apply_eq_comp, fockMulOp_apply, M, LinearMap.mulLeft_apply]
        ring
      · exact LinearMap.ext fun P ↦ by simp [mul_apply_eq_comp, M, hQ_der]
    · exact fun r ↦ LinearMap.ext fun P ↦ by simp [Algebra.algebraMap_eq_smul_one]
    · exact fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, h₁, h₂]
    · exact fun _ _ _ _ h₁ h₂ ↦ by rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
  · rintro ⟨c, hc⟩
    have h1 := LinearMap.congr_fun hc 1
    rw [LinearMap.smul_apply, one_apply_eq_self, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      mul_one] at h1
    have hm : M 1 = Q := by simp [M]
    rw [hm] at h1
    have hcf := congr_arg (fun R : MvPolynomial (Fin 2) (ZMod 2) ↦
      R.coeff (Finsupp.single (0 : Fin 2) 2)) h1
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 2 := fun h0 ↦ by
      simpa using Finsupp.ext_iff.mp h0 0
    simp only [Q, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ↓reduceIte,
      MvPolynomial.coeff_C, hne] at hcf
    exact one_ne_zero hcf

/-! ### Section 2: Unitary Dual Pair $(U(p, q), U(r, s))$ Infinitesimal Realization -/
/-- Signature rank quadruple $(p, q, r, s)$ of a unitary dual pair $(U(p, q), U(r, s))$. -/
structure UnitaryDualRank where
  /-- Positive Hermitian rank $p$ of $U(p, q)$. -/
  posLeft : ℕ
  /-- Negative Hermitian rank $q$ of $U(p, q)$. -/
  negLeft : ℕ
  /-- Positive Hermitian rank $r$ of $U(r, s)$. -/
  posRight : ℕ
  /-- Negative Hermitian rank $s$ of $U(r, s)$. -/
  negRight : ℕ
/-- Extensionality for `UnitaryDualRank`. -/
@[scoped ext] theorem unitaryDualRank_ext {R₁ R₂ : UnitaryDualRank}
    (hp : R₁.posLeft = R₂.posLeft) (hq : R₁.negLeft = R₂.negLeft)
    (hr : R₁.posRight = R₂.posRight) (hs : R₁.negRight = R₂.negRight) : R₁ = R₂ := by
  cases R₁
  cases R₂
  simp_all
/-- Concrete ground signature quadruple $(2, 1, 2, 2)$ for $(U(2, 1), U(2, 2))$. -/
def dualRankTwo : UnitaryDualRank := ⟨2, 1, 2, 2⟩
/-- Concrete ground signature quadruple $(3, 2, 3, 1)$ for $(U(3, 2), U(3, 1))$. -/
def dualRankThree : UnitaryDualRank := ⟨3, 2, 3, 1⟩
/-- Non-degeneracy condition $p + q \ge 1$ and $r + s \ge 1$ on unitary dual-pair ranks. -/
def IsPositiveRank (R : UnitaryDualRank) : Prop :=
  1 ≤ R.posLeft + R.negLeft ∧ 1 ≤ R.posRight + R.negRight
/-- Positive holomorphic ranks $p \ge 1$ and $r \ge 1$ imply `IsPositiveRank`. -/
theorem isPositiveRank_of_pos {R : UnitaryDualRank} (hp : 1 ≤ R.posLeft) (hr : 1 ≤ R.posRight) :
    IsPositiveRank R :=
  ⟨le_trans hp (Nat.le_add_right _ _), le_trans hr (Nat.le_add_right _ _)⟩
/-- Ground verification for `dualRankTwo` across all fields and `IsPositiveRank`. -/
theorem dualRankTwo_ground : IsPositiveRank dualRankTwo ∧
    dualRankTwo.posLeft + dualRankTwo.negLeft = 3 ∧
      dualRankTwo.posRight = 2 ∧ dualRankTwo.negRight = 2 :=
  ⟨isPositiveRank_of_pos (by decide) (by decide), rfl, rfl, rfl⟩
/-- Ground verification for `dualRankThree` across all fields and `IsPositiveRank`. -/
theorem dualRankThree_ground : IsPositiveRank dualRankThree ∧
    dualRankThree.posLeft + dualRankThree.negLeft = 5 ∧
      dualRankThree.posRight = 3 ∧ dualRankThree.negRight = 1 :=
  ⟨isPositiveRank_of_pos (by decide) (by decide), rfl, rfl, rfl⟩
/-- Complex Fock dimension $n m = (p + q)(r + s)$ of $(U(p, q), U(r, s))$. -/
def fockComplexDim (R : UnitaryDualRank) : ℕ := (R.posLeft + R.negLeft) * (R.posRight + R.negRight)
/-- Real symplectic phase-space dimension $N = 2(p + q)(r + s)$ of $(U(p, q), U(r, s))$. -/
def symplecticPhaseDim (R : UnitaryDualRank) : ℕ := 2 * fockComplexDim R
/-- Unitary metaplectic determinant-character shift $(m - n)/2 \in K$. -/
noncomputable def metaplecticShift (K : Type*) [Field K] [CharZero K] (R : UnitaryDualRank) : K :=
  (((R.posRight + R.negRight : ℕ) : K) - ((R.posLeft + R.negLeft : ℕ) : K)) *
    ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ)
/-- Signed unitary complementary Witt rank $2(p + q) - (r + s) \in \mathbb{Z}$. -/
def unitaryWittRank (R : UnitaryDualRank) : ℤ :=
  2 * ((R.posLeft + R.negLeft : ℕ) : ℤ) - ((R.posRight + R.negRight : ℕ) : ℤ)
/-- Positive Fock dimension, symplectic rank $\ge 2$, and coordinate cardinality of `R`. -/
theorem dualRank_dims_pos {R : UnitaryDualRank} (hR : IsPositiveRank R) :
    1 ≤ fockComplexDim R ∧ 2 ≤ symplecticPhaseDim R ∧
      Fintype.card ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) =
        fockComplexDim R :=
  ⟨Nat.mul_le_mul hR.1 hR.2, Nat.mul_le_mul_left 2 (Nat.mul_le_mul hR.1 hR.2),
    by simp [fockComplexDim, Fintype.card_prod, Fintype.card_sum]⟩
/-- Under $r + s \le 2(p + q)$, `unitaryWittRank` coincides with $2(p + q) - (r + s)$. -/
theorem unitaryWittRank_eq_nat (R : UnitaryDualRank)
    (hm : R.posRight + R.negRight ≤ 2 * (R.posLeft + R.negLeft)) :
    unitaryWittRank R = ((2 * (R.posLeft + R.negLeft) - (R.posRight + R.negRight) : ℕ) : ℤ) ∧
      (2 * (R.posLeft + R.negLeft) - (R.posRight + R.negRight)) +
        (R.posRight + R.negRight) = 2 * (R.posLeft + R.negLeft) :=
  ⟨by rw [unitaryWittRank, Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat], Nat.sub_add_cancel hm⟩
/-- Doubling `metaplecticShift` recovers the exact rank difference $m - n$ in $K$. -/
theorem two_mul_metaplecticShift (K : Type*) [Field K] [CharZero K] (R : UnitaryDualRank) :
    (2 : K) * metaplecticShift K R =
      ((R.posRight + R.negRight : ℕ) : K) - ((R.posLeft + R.negLeft : ℕ) : K) := by
  rw [metaplecticShift, Units.val_inv_eq_inv_val, Units.val_mk0, mul_comm (2 : K), mul_assoc,
    inv_mul_cancel₀ two_ne_zero, mul_one]
/-- Compact $\mathfrak{gl}_p$ neutral degree-$0$ operator $K^+_{a, b}$. -/
noncomputable def compactLeftPos {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (a b : Fin R.posLeft) : Module.End K
      (MvPolynomial ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) K) :=
  (∑ u, fockMulOp (.inl a, .inl u) * fockDerivOp (.inl b, .inl u)) -
    ∑ v, fockMulOp (.inl b, .inr v) * fockDerivOp (.inl a, .inr v)
/-- Compact $\mathfrak{gl}_q$ neutral degree-$0$ operator $K^-_{\alpha, \beta}$. -/
noncomputable def compactLeftNeg {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (α β : Fin R.negLeft) : Module.End K
      (MvPolynomial ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) K) :=
  (∑ v, fockMulOp (.inr α, .inr v) * fockDerivOp (.inr β, .inr v)) -
    ∑ u, fockMulOp (.inr β, .inl u) * fockDerivOp (.inr α, .inl u)
/-- Compact partner $\mathfrak{gl}_r$ neutral degree-$0$ operator $K'^+_{u_1, u_2}$. -/
noncomputable def compactRightPos {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (u₁ u₂ : Fin R.posRight) : Module.End K
      (MvPolynomial ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) K) :=
  (∑ a, fockMulOp (.inl a, .inl u₁) * fockDerivOp (.inl a, .inl u₂)) +
    ∑ α, fockMulOp (.inr α, .inl u₁) * fockDerivOp (.inr α, .inl u₂)
/-- Compact partner $\mathfrak{gl}_s$ neutral degree-$0$ operator $K'^-_{v_1, v_2}$. -/
noncomputable def compactRightNeg {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (v₁ v₂ : Fin R.negRight) : Module.End K
      (MvPolynomial ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) K) :=
  (∑ a, fockMulOp (.inl a, .inr v₁) * fockDerivOp (.inl a, .inr v₂)) +
    ∑ α, fockMulOp (.inr α, .inr v₁) * fockDerivOp (.inr α, .inr v₂)
/-- Holomorphic raising operator $E'^+_{u, v} \in \mathfrak{p}'_+$. -/
noncomputable def fockRaiseOp {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (u : Fin R.posRight) (v : Fin R.negRight) : Module.End K
      (MvPolynomial ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) K) :=
  (∑ a, fockMulOp (.inl a, .inl u) * fockMulOp (.inl a, .inr v)) +
    ∑ α, fockMulOp (.inr α, .inl u) * fockMulOp (.inr α, .inr v)
/-- Anti-holomorphic lowering operator $E'^-_{v, u} \in \mathfrak{p}'_-$. -/
noncomputable def fockLowerOp {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (v : Fin R.negRight) (u : Fin R.posRight) : Module.End K
      (MvPolynomial ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) K) :=
  (∑ a, fockDerivOp (.inl a, .inr v) * fockDerivOp (.inl a, .inl u)) +
    ∑ α, fockDerivOp (.inr α, .inr v) * fockDerivOp (.inr α, .inl u)
private theorem homog_sum {K σ ι : Type*} [CommSemiring K] (s : Finset ι)
    (f : ι → MvPolynomial σ K) (d : ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous d) :
    (∑ i ∈ s, f i).IsHomogeneous d := by
  classical
  exact s.induction_on (fun _ ↦ MvPolynomial.isHomogeneous_zero σ K d) (fun a s ha ih hfs ↦ by
    rw [Finset.sum_insert ha]
    exact (hfs a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hfs i (Finset.mem_insert_of_mem hi))) hf
/-- `fockRaiseOp R u v` maps homogeneous polynomials of degree $d$ to homogeneous degree $d + 2$. -/
theorem fockRaiseOp_homog {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (u : Fin R.posRight) (v : Fin R.negRight)
    {P : MvPolynomial ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) K}
    {d : ℕ} (hP : P.IsHomogeneous d) : (fockRaiseOp R u v P).IsHomogeneous (d + 2) := by
  have h12 : 1 + (1 + d) = d + 2 := by omega
  simp only [fockRaiseOp, LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    fockMulOp_apply]
  refine (homog_sum _ _ _ fun _ _ ↦ ?_).add (homog_sum _ _ _ fun _ _ ↦ ?_)
  all_goals
    rw [← h12]
    exact (MvPolynomial.isHomogeneous_X K _).mul ((MvPolynomial.isHomogeneous_X K _).mul hP)
/-- `fockLowerOp R v u` maps homogeneous polynomials of degree $d \ge 2$ to degree $d - 2$. -/
theorem fockLowerOp_homog {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (v : Fin R.negRight) (u : Fin R.posRight)
    {P : MvPolynomial ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) K}
    {d : ℕ} (hd : 2 ≤ d) (hP : P.IsHomogeneous d) :
    (fockLowerOp R v u P).IsHomogeneous (d - 2) := by
  have hd1 : (d - 1) + 1 = d := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hd)
  have hd2 : (d - 2) + 1 = d - 1 := by omega
  simp only [fockLowerOp, LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    fockDerivOp_apply]
  exact (homog_sum _ _ _ fun _ _ ↦ MvPolynomial.IsWeightedHomogeneous.pderiv
    (MvPolynomial.IsWeightedHomogeneous.pderiv hP hd1) hd2).add
    (homog_sum _ _ _ fun _ _ ↦ MvPolynomial.IsWeightedHomogeneous.pderiv
      (MvPolynomial.IsWeightedHomogeneous.pderiv hP hd1) hd2)

section OscillatorHelpers
variable {K σ : Type*} [CommRing K]
private theorem bracket_polar_mul [DecidableEq σ] (i j k l : σ) :
    endoBracket (fockMulOp (K := K) i * fockDerivOp j) (fockMulOp k * fockMulOp l) =
      (if j = k then fockMulOp i * fockMulOp l else 0) +
        (if j = l then fockMulOp k * fockMulOp i else 0) := by
  rw [bracket_mul_right, bracket_mul_left, bracket_mul_left, weyl_comm_mul, zero_mul, add_zero,
    weyl_comm_mul, zero_mul, add_zero, weyl_comm_deriv_mul, weyl_comm_deriv_mul]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
private theorem bracket_polar_deriv [DecidableEq σ] (i j k l : σ) :
    endoBracket (fockMulOp (K := K) i * fockDerivOp j) (fockDerivOp k * fockDerivOp l) =
      (if k = i then -(fockDerivOp j * fockDerivOp l) else 0) +
        (if l = i then -(fockDerivOp k * fockDerivOp j) else 0) := by
  rw [bracket_mul_right, bracket_mul_left, bracket_mul_left, weyl_comm_deriv, mul_zero, zero_add,
    weyl_comm_deriv, mul_zero, zero_add, bracket_skew (fockMulOp i) (fockDerivOp k),
    bracket_skew (fockMulOp i) (fockDerivOp l), weyl_comm_deriv_mul, weyl_comm_deriv_mul]
  exact LinearMap.ext fun P ↦ by_eq_ne k i
    (fun hk ↦ by_eq_ne l i (fun hl ↦ by simp [hk, hl]) (fun hl ↦ by simp [hk, hl]))
    (fun hk ↦ by_eq_ne l i (fun hl ↦ by simp [hk, hl]) (fun hl ↦ by simp [hk, hl]))
private theorem bracket_polar_polar [DecidableEq σ] (i j k l : σ) :
    endoBracket (fockMulOp (K := K) i * fockDerivOp j) (fockMulOp k * fockDerivOp l) =
      (if j = k then fockMulOp i * fockDerivOp l else 0) -
        (if l = i then fockMulOp k * fockDerivOp j else 0) := by
  rw [bracket_mul_right, bracket_mul_left, bracket_mul_left, weyl_comm_mul, zero_mul, add_zero,
    weyl_comm_deriv, mul_zero, zero_add, bracket_skew (fockMulOp i) (fockDerivOp l),
    weyl_comm_deriv_mul, weyl_comm_deriv_mul]
  exact LinearMap.ext fun P ↦ by_eq_ne j k
    (fun hjk ↦ by_eq_ne l i (fun hli ↦ by simp [hjk, hli, sub_eq_add_neg])
      (fun hli ↦ by simp [hjk, hli]))
    (fun hjk ↦ by_eq_ne l i (fun hli ↦ by simp [hjk, hli]) (fun hli ↦ by simp [hjk, hli]))
private theorem sum_polar_mul {α μ : Type*} [Fintype α] [Fintype μ]
    (z : α → μ → σ) (w : α → σ) (hz : ∀ a₁ u₁ a₂ u₂, z a₁ u₁ = z a₂ u₂ ↔ a₁ = a₂ ∧ u₁ = u₂)
    (hzw : ∀ a₁ u₁ c, z a₁ u₁ ≠ w c) (a b : α) (u : μ) :
    endoBracket (∑ u' : μ, fockMulOp (K := K) (z a u') * fockDerivOp (z b u'))
      (∑ c : α, fockMulOp (z c u) * fockMulOp (w c)) = fockMulOp (z a u) * fockMulOp (w b) := by
  classical
  rw [bracket_sum_left]
  have h1 (u' : μ) : endoBracket (fockMulOp (K := K) (z a u') * fockDerivOp (z b u'))
      (∑ c : α, fockMulOp (z c u) * fockMulOp (w c)) =
        if u' = u then fockMulOp (z a u) * fockMulOp (w b) else 0 := by
    rw [bracket_sum_right]
    exact by_eq_ne u' u (fun h ↦ by simp [bracket_polar_mul, hz, hzw, h])
      (fun h ↦ by simp [bracket_polar_mul, hz, hzw, h])
  simp [h1]
private theorem comm_sector_raise {α μ ν : Type*} [Fintype α] [Fintype μ] [Fintype ν]
    (z : α → μ → σ) (w : α → ν → σ) (hz : ∀ a₁ u₁ a₂ u₂, z a₁ u₁ = z a₂ u₂ ↔ a₁ = a₂ ∧ u₁ = u₂)
    (hw : ∀ a₁ v₁ a₂ v₂, w a₁ v₁ = w a₂ v₂ ↔ a₁ = a₂ ∧ v₁ = v₂)
    (hzw : ∀ a₁ u₁ a₂ v₂, z a₁ u₁ ≠ w a₂ v₂) (a b : α) (u : μ) (v : ν) :
    endoBracket ((∑ u' : μ, fockMulOp (K := K) (z a u') * fockDerivOp (z b u')) -
      (∑ v' : ν, fockMulOp (K := K) (w b v') * fockDerivOp (w a v')))
      (∑ c : α, fockMulOp (z c u) * fockMulOp (w c v)) = 0 := by
  have hswap : (∑ c : α, fockMulOp (K := K) (z c u) * fockMulOp (w c v)) =
      ∑ c : α, fockMulOp (w c v) * fockMulOp (z c u) :=
    Finset.sum_congr rfl fun _ _ ↦ sub_eq_zero.mp (weyl_comm_mul _ _)
  rw [bracket_sub_left, sum_polar_mul z (fun c ↦ w c v) hz (fun a₁ u₁ c ↦ hzw a₁ u₁ c v) a b u,
    hswap, sum_polar_mul w (fun c ↦ z c u) hw (fun a₁ v₁ c h ↦ hzw c u a₁ v₁ h.symm) b a v,
    sub_eq_zero.mp (weyl_comm_mul (z a u) (w b v)), sub_self]
private theorem sum_polar_deriv {α μ : Type*} [Fintype α] [Fintype μ] (z : α → μ → σ) (w : α → σ)
    (hz : ∀ a₁ u₁ a₂ u₂, z a₁ u₁ = z a₂ u₂ ↔ a₁ = a₂ ∧ u₁ = u₂)
    (hwz : ∀ c a₁ u₁, w c ≠ z a₁ u₁) (a b : α) (u : μ) :
    endoBracket (∑ u' : μ, fockMulOp (K := K) (z a u') * fockDerivOp (z b u'))
      (∑ c : α, fockDerivOp (w c) * fockDerivOp (z c u)) =
        -(fockDerivOp (w a) * fockDerivOp (z b u)) := by
  classical
  rw [bracket_sum_left]
  have h1 (u' : μ) : endoBracket (fockMulOp (K := K) (z a u') * fockDerivOp (z b u'))
      (∑ c : α, fockDerivOp (w c) * fockDerivOp (z c u)) =
        if u' = u then -(fockDerivOp (w a) * fockDerivOp (z b u)) else 0 := by
    rw [bracket_sum_right]
    exact by_eq_ne u' u (fun h ↦ by simp [bracket_polar_deriv, hz, hwz, h])
      (fun h ↦ by simp [bracket_polar_deriv, hz, hwz, h, Ne.symm h])
  simp [h1]
private theorem comm_sector_lower {α μ ν : Type*} [Fintype α] [Fintype μ] [Fintype ν]
    (z : α → μ → σ) (w : α → ν → σ) (hz : ∀ a₁ u₁ a₂ u₂, z a₁ u₁ = z a₂ u₂ ↔ a₁ = a₂ ∧ u₁ = u₂)
    (hw : ∀ a₁ v₁ a₂ v₂, w a₁ v₁ = w a₂ v₂ ↔ a₁ = a₂ ∧ v₁ = v₂)
    (hzw : ∀ a₁ u₁ a₂ v₂, z a₁ u₁ ≠ w a₂ v₂) (a b : α) (v : ν) (u : μ) :
    endoBracket ((∑ u' : μ, fockMulOp (K := K) (z a u') * fockDerivOp (z b u')) -
      (∑ v' : ν, fockMulOp (K := K) (w b v') * fockDerivOp (w a v')))
      (∑ c : α, fockDerivOp (w c v) * fockDerivOp (z c u)) = 0 := by
  have hswap : (∑ c : α, fockDerivOp (K := K) (w c v) * fockDerivOp (z c u)) =
      ∑ c : α, fockDerivOp (z c u) * fockDerivOp (w c v) :=
    Finset.sum_congr rfl fun _ _ ↦ sub_eq_zero.mp (weyl_comm_deriv _ _)
  rw [bracket_sub_left,
    sum_polar_deriv z (fun c ↦ w c v) hz (fun c a₁ u₁ h ↦ hzw a₁ u₁ c v h.symm) a b u,
    hswap, sum_polar_deriv w (fun c ↦ z c u) hw (fun c a₁ v₁ ↦ hzw c u a₁ v₁) b a v,
    sub_eq_zero.mp (weyl_comm_deriv (w a v) (z b u)), sub_self]
private theorem comm_grid_polar {α μ : Type*} [Fintype α] [Fintype μ] (z : α → μ → σ)
    (hz : ∀ a₁ u₁ a₂ u₂, z a₁ u₁ = z a₂ u₂ ↔ a₁ = a₂ ∧ u₁ = u₂) (a b : α) (u₁ u₂ : μ) :
    endoBracket (∑ u : μ, fockMulOp (K := K) (z a u) * fockDerivOp (z b u))
      (∑ c : α, fockMulOp (z c u₁) * fockDerivOp (z c u₂)) = 0 := by
  classical
  rw [bracket_sum_left]
  have h1 (u : μ) : endoBracket (fockMulOp (K := K) (z a u) * fockDerivOp (z b u))
      (∑ c : α, fockMulOp (z c u₁) * fockDerivOp (z c u₂)) =
        (if u = u₁ then fockMulOp (z a u₁) * fockDerivOp (z b u₂) else 0) -
          (if u = u₂ then fockMulOp (z a u₁) * fockDerivOp (z b u₂) else 0) := by
    rw [bracket_sum_right]
    simp_rw [bracket_polar_polar, hz, Finset.sum_sub_distrib]
    exact congr_arg₂ HSub.hSub
      (by_eq_ne u u₁ (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
      (by_eq_ne u u₂ (fun h ↦ by simp [h]) (fun h ↦ by simp [h, Ne.symm h]))
  simp [h1, Finset.sum_sub_distrib]
private theorem bracket_pair_mul [DecidableEq σ] {z₁ w₁ z₂ w₂ : σ} (hzw₁ : w₁ ≠ z₂)
    (hwz₁ : z₁ ≠ w₂) :
    endoBracket (fockDerivOp (K := K) w₁ * fockDerivOp z₁) (fockMulOp z₂ * fockMulOp w₂) =
      (if w₁ = w₂ then fockMulOp z₂ * fockDerivOp z₁ else 0) +
        (if z₁ = z₂ then fockMulOp w₂ * fockDerivOp w₁ else 0) +
          (if z₁ = z₂ ∧ w₁ = w₂ then (1 : Module.End K (MvPolynomial σ K)) else 0) := by
  rw [bracket_mul_left, bracket_mul_right, bracket_mul_right, weyl_comm_ne hzw₁, zero_mul,
    zero_add, weyl_comm_ne hwz₁, mul_zero, add_zero, weyl_comm_deriv_mul, weyl_comm_deriv_mul]
  refine by_eq_ne z₁ z₂ (fun hz ↦ by_eq_ne w₁ w₂ (fun hw ↦ ?_) fun hw ↦ ?_) fun hz ↦
    by_eq_ne w₁ w₂ (fun hw ↦ by simp [hz, hw]) (fun hw ↦ by simp [hz, hw])
  · simp only [hz, hw, and_self, ↓reduceIte, mul_one, one_mul]
    rw [sub_eq_iff_eq_add.mp (weyl_comm_same (K := K) w₂)]
    abel
  · simp only [hz, hw, and_false, ↓reduceIte, mul_zero, zero_mul, zero_add, add_zero, one_mul]
    rw [sub_eq_zero.mp (weyl_comm_ne hw)]
private theorem comm_lower_sector {n : ℕ} {μ ν : Type*} [DecidableEq μ] [DecidableEq ν]
    (z : Fin n → μ → σ) (w : Fin n → ν → σ)
    (hz : ∀ a₁ u₁ a₂ u₂, z a₁ u₁ = z a₂ u₂ ↔ a₁ = a₂ ∧ u₁ = u₂)
    (hw : ∀ a₁ v₁ a₂ v₂, w a₁ v₁ = w a₂ v₂ ↔ a₁ = a₂ ∧ v₁ = v₂)
    (hzw : ∀ a₁ u₁ a₂ v₂, z a₁ u₁ ≠ w a₂ v₂) (v₁ v₂ : ν) (u₁ u₂ : μ) :
    endoBracket (∑ a : Fin n, fockDerivOp (K := K) (w a v₁) * fockDerivOp (z a u₁))
      (∑ c : Fin n, fockMulOp (z c u₂) * fockMulOp (w c v₂)) =
      (if v₁ = v₂ then ∑ a : Fin n, fockMulOp (z a u₂) * fockDerivOp (z a u₁) else 0) +
        (if u₁ = u₂ then ∑ a : Fin n, fockMulOp (w a v₂) * fockDerivOp (w a v₁) else 0) +
          (if u₁ = u₂ ∧ v₁ = v₂ then (n : K) • (1 : Module.End K (MvPolynomial σ K)) else 0) := by
  classical
  rw [bracket_sum_left]
  have ha (a : Fin n) : endoBracket (fockDerivOp (K := K) (w a v₁) * fockDerivOp (z a u₁))
      (∑ c : Fin n, fockMulOp (z c u₂) * fockMulOp (w c v₂)) =
        (if v₁ = v₂ then fockMulOp (z a u₂) * fockDerivOp (z a u₁) else 0) +
          (if u₁ = u₂ then fockMulOp (w a v₂) * fockDerivOp (w a v₁) else 0) +
            (if u₁ = u₂ ∧ v₁ = v₂ then 1 else 0) := by
    rw [bracket_sum_right]
    have hc (c : Fin n) :=
      bracket_pair_mul (K := K) (fun h ↦ hzw c u₂ a v₁ h.symm) (hzw a u₁ c v₂)
    simp_rw [hc, hz, hw, Finset.sum_add_distrib]
    refine congr_arg₂ HAdd.hAdd (congr_arg₂ HAdd.hAdd
      (by_eq_ne v₁ v₂ (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
      (by_eq_ne u₁ u₂ (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))) ?_
    by_cases huv : u₁ = u₂ ∧ v₁ = v₂
    · simp [huv.1, huv.2]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (huv h)]
      exact Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (huv ⟨h.1.2, h.2.2⟩)
  simp_rw [ha, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact congr_arg _ (by_cases (p := u₁ = u₂ ∧ v₁ = v₂)
    (fun huv ↦ by simp [huv, Nat.cast_smul_eq_nsmul]) (fun huv ↦ by simp [huv]))
private theorem disj_polar_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {i j : ι₁ → σ} {k l : ι₂ → σ} (hjk : ∀ x y, j x ≠ k y) (hjl : ∀ x y, j x ≠ l y) :
    endoBracket (∑ x : ι₁, fockMulOp (K := K) (i x) * fockDerivOp (j x))
      (∑ y : ι₂, fockMulOp (k y) * fockMulOp (l y)) = 0 := by
  classical
  exact bracket_sum_zero _ _ fun x y ↦ by simp [bracket_polar_mul, hjk x y, hjl x y]
private theorem disj_polar_deriv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {i j : ι₁ → σ} {k l : ι₂ → σ} (hki : ∀ x y, k y ≠ i x) (hli : ∀ x y, l y ≠ i x) :
    endoBracket (∑ x : ι₁, fockMulOp (K := K) (i x) * fockDerivOp (j x))
      (∑ y : ι₂, fockDerivOp (k y) * fockDerivOp (l y)) = 0 := by
  classical
  exact bracket_sum_zero _ _ fun x y ↦ by simp [bracket_polar_deriv, hki x y, hli x y]
private theorem disj_polar_polar {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {i j : ι₁ → σ} {k l : ι₂ → σ} (hjk : ∀ x y, j x ≠ k y) (hli : ∀ x y, l y ≠ i x) :
    endoBracket (∑ x : ι₁, fockMulOp (K := K) (i x) * fockDerivOp (j x))
      (∑ y : ι₂, fockMulOp (k y) * fockDerivOp (l y)) = 0 := by
  classical
  exact bracket_sum_zero _ _ fun x y ↦ by simp [bracket_polar_polar, hjk x y, hli x y]
private theorem disj_deriv_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {w₁ z₁ : ι₁ → σ} {z₂ w₂ : ι₂ → σ} (h1 : ∀ x y, w₁ x ≠ z₂ y) (h2 : ∀ x y, z₁ x ≠ w₂ y)
    (h3 : ∀ x y, w₁ x ≠ w₂ y) (h4 : ∀ x y, z₁ x ≠ z₂ y) :
    endoBracket (∑ x : ι₁, fockDerivOp (K := K) (w₁ x) * fockDerivOp (z₁ x))
      (∑ y : ι₂, fockMulOp (z₂ y) * fockMulOp (w₂ y)) = 0 := by
  classical
  exact bracket_sum_zero _ _ fun x y ↦ by simp [bracket_pair_mul (h1 x y) (h2 x y), h3 x y, h4 x y]
private theorem sub_add_bracket {V₀ : Type*} [AddCommGroup V₀] [Module K V₀]
    {A₁ A₂ B₁ B₂ : Module.End K V₀} (h11 : endoBracket A₁ B₁ = 0) (h12 : endoBracket A₁ B₂ = 0)
    (h21 : endoBracket A₂ B₁ = 0) (h22 : endoBracket A₂ B₂ = 0) :
    endoBracket (A₁ - A₂) (B₁ + B₂) = 0 := by
  rw [bracket_sub_left, bracket_add_right, bracket_add_right, h11, h12, h21, h22, add_zero,
    sub_self]
end OscillatorHelpers

/-- Invariance of raising $E'^+_{u, v}$ under $\mathfrak{gl}_p \oplus \mathfrak{gl}_q$. -/
theorem comm_left_raise {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (a b : Fin R.posLeft) (α β : Fin R.negLeft) (u : Fin R.posRight) (v : Fin R.negRight) :
    endoBracket (compactLeftPos (K := K) R a b) (fockRaiseOp R u v) = 0 ∧
      endoBracket (compactLeftNeg (K := K) R α β) (fockRaiseOp R u v) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [compactLeftPos, fockRaiseOp, bracket_add_right,
      comm_sector_raise (fun c u' ↦ (Sum.inl c, Sum.inl u')) (fun c v' ↦ (Sum.inl c, Sum.inr v'))
        (by simp) (by simp) (by simp) a b u v, zero_add, bracket_sub_left,
      disj_polar_mul (by simp) (by simp), disj_polar_mul (by simp) (by simp), sub_self]
  · have hswap : (∑ γ : Fin R.negLeft, fockMulOp (K := K) (Sum.inr (α := Fin R.posLeft) γ,
        Sum.inl u) * fockMulOp (Sum.inr γ, Sum.inr v)) =
        ∑ γ, fockMulOp (Sum.inr γ, Sum.inr v) * fockMulOp (Sum.inr γ, Sum.inl u) :=
      Finset.sum_congr rfl fun _ _ ↦ sub_eq_zero.mp (weyl_comm_mul _ _)
    rw [compactLeftNeg, fockRaiseOp, bracket_add_right, hswap,
      comm_sector_raise (fun γ v' ↦ (Sum.inr γ, Sum.inr v')) (fun γ u' ↦ (Sum.inr γ, Sum.inl u'))
        (by simp) (by simp) (by simp) α β v u, add_zero, bracket_sub_left,
      disj_polar_mul (by simp) (by simp), disj_polar_mul (by simp) (by simp), sub_self]
/-- Exact $\mathfrak{gl}_p \oplus \mathfrak{gl}_q$-invariance of lowering $E'^-_{v, u}$. -/
theorem comm_left_lower {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (a b : Fin R.posLeft) (α β : Fin R.negLeft) (v : Fin R.negRight) (u : Fin R.posRight) :
    endoBracket (compactLeftPos (K := K) R a b) (fockLowerOp R v u) = 0 ∧
      endoBracket (compactLeftNeg (K := K) R α β) (fockLowerOp R v u) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [compactLeftPos, fockLowerOp, bracket_add_right,
      comm_sector_lower (fun c u' ↦ (Sum.inl c, Sum.inl u')) (fun c v' ↦ (Sum.inl c, Sum.inr v'))
        (by simp) (by simp) (by simp) a b v u, zero_add, bracket_sub_left,
      disj_polar_deriv (by simp) (by simp), disj_polar_deriv (by simp) (by simp), sub_self]
  · have hswap : (∑ γ : Fin R.negLeft, fockDerivOp (K := K) (Sum.inr (α := Fin R.posLeft) γ,
        Sum.inr v) * fockDerivOp (Sum.inr γ, Sum.inl u)) =
        ∑ γ, fockDerivOp (Sum.inr γ, Sum.inl u) * fockDerivOp (Sum.inr γ, Sum.inr v) :=
      Finset.sum_congr rfl fun _ _ ↦ sub_eq_zero.mp (weyl_comm_deriv _ _)
    rw [compactLeftNeg, fockLowerOp, bracket_add_right, hswap,
      comm_sector_lower (fun γ v' ↦ (Sum.inr γ, Sum.inr v')) (fun γ u' ↦ (Sum.inr γ, Sum.inl u'))
        (by simp) (by simp) (by simp) α β u v, add_zero, bracket_sub_left,
      disj_polar_deriv (by simp) (by simp), disj_polar_deriv (by simp) (by simp), sub_self]
/-- Mutual commutation between $\mathfrak{gl}_p \oplus \mathfrak{gl}_q$ and partner compact ops. -/
theorem comm_left_right {K : Type*} [CommRing K] (R : UnitaryDualRank) (a b : Fin R.posLeft)
    (α β : Fin R.negLeft) (u₁ u₂ : Fin R.posRight) (v₁ v₂ : Fin R.negRight) :
    endoBracket (compactLeftPos (K := K) R a b) (compactRightPos R u₁ u₂) = 0 ∧
      endoBracket (compactLeftNeg (K := K) R α β) (compactRightPos R u₁ u₂) = 0 ∧
      endoBracket (compactLeftPos (K := K) R a b) (compactRightNeg R v₁ v₂) = 0 ∧
      endoBracket (compactLeftNeg (K := K) R α β) (compactRightNeg R v₁ v₂) = 0 :=
  ⟨sub_add_bracket (comm_grid_polar (fun c u ↦ (Sum.inl c, Sum.inl u)) (by simp) a b u₁ u₂)
    (disj_polar_polar (by simp) (by simp)) (disj_polar_polar (by simp) (by simp))
    (disj_polar_polar (by simp) (by simp)),
   sub_add_bracket (disj_polar_polar (by simp) (by simp)) (disj_polar_polar (by simp) (by simp))
    (disj_polar_polar (by simp) (by simp))
    (comm_grid_polar (fun γ u ↦ (Sum.inr γ, Sum.inl u)) (by simp) β α u₁ u₂),
   sub_add_bracket (disj_polar_polar (by simp) (by simp)) (disj_polar_polar (by simp) (by simp))
    (comm_grid_polar (fun c v ↦ (Sum.inl c, Sum.inr v)) (by simp) b a v₁ v₂)
    (disj_polar_polar (by simp) (by simp)),
   sub_add_bracket (disj_polar_polar (by simp) (by simp))
    (comm_grid_polar (fun γ v ↦ (Sum.inr γ, Sum.inr v)) (by simp) α β v₁ v₂)
    (disj_polar_polar (by simp) (by simp)) (disj_polar_polar (by simp) (by simp))⟩
/-- Closure of $[E'^-_{v_1, u_1}, E'^+_{u_2, v_2}]$ in $\mathfrak{u}(r, s)_{\mathbb{C}}$. -/
theorem comm_lower_raise {K : Type*} [CommRing K] (R : UnitaryDualRank)
    (v₁ v₂ : Fin R.negRight) (u₁ u₂ : Fin R.posRight) :
    endoBracket (fockLowerOp (K := K) R v₁ u₁) (fockRaiseOp R u₂ v₂) =
      (if v₁ = v₂ then compactRightPos R u₂ u₁ else 0) +
        (if u₁ = u₂ then compactRightNeg R v₂ v₁ else 0) +
          (if u₁ = u₂ ∧ v₁ = v₂ then ((R.posLeft + R.negLeft : ℕ) : K) •
            (1 : Module.End K (MvPolynomial
              ((Fin R.posLeft ⊕ Fin R.negLeft) × (Fin R.posRight ⊕ Fin R.negRight)) K))
            else 0) := by
  rw [fockLowerOp, fockRaiseOp, compactRightPos, compactRightNeg, bracket_add_left,
    bracket_add_right, bracket_add_right,
    comm_lower_sector (fun a u ↦ (Sum.inl a, Sum.inl u)) (fun a v ↦ (Sum.inl a, Sum.inr v))
      (by simp) (by simp) (by simp) v₁ v₂ u₁ u₂,
    comm_lower_sector (fun α u ↦ (Sum.inr α, Sum.inl u)) (fun α v ↦ (Sum.inr α, Sum.inr v))
      (by simp) (by simp) (by simp) v₁ v₂ u₁ u₂,
    disj_deriv_mul (by simp) (by simp) (by simp) (by simp),
    disj_deriv_mul (by simp) (by simp) (by simp) (by simp), add_zero, zero_add]
  refine by_eq_ne v₁ v₂ (fun hv ↦ by_eq_ne u₁ u₂ (fun hu ↦ ?_) fun hu ↦ by simp [hv, hu])
    fun hv ↦ by_eq_ne u₁ u₂ (fun hu ↦ by simp [hv, hu]) (fun hu ↦ by simp [hv, hu])
  simp only [hv, hu, and_self, ↓reduceIte, Nat.cast_add, add_smul]
  abel
/-- Infinitesimal central seesaw identity matching the central traces of $\mathfrak{u}(p, q)$
and $\mathfrak{u}(r, s)$. -/
theorem seesaw_central_eq {K : Type*} [CommRing K] (R : UnitaryDualRank) :
    (∑ a : Fin R.posLeft, compactLeftPos (K := K) R a a) -
      (∑ α : Fin R.negLeft, compactLeftNeg (K := K) R α α) =
    (∑ u : Fin R.posRight, compactRightPos (K := K) R u u) -
      (∑ v : Fin R.negRight, compactRightNeg (K := K) R v v) := by
  simp only [compactLeftPos, compactLeftNeg, compactRightPos, compactRightNeg,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a u ↦
      fockMulOp (K := K) (Sum.inl a, Sum.inl u) * fockDerivOp (Sum.inl a, Sum.inl u)),
    Finset.sum_comm (f := fun a v ↦
      fockMulOp (K := K) (Sum.inl a, Sum.inr v) * fockDerivOp (Sum.inl a, Sum.inr v)),
    Finset.sum_comm (f := fun α v ↦
      fockMulOp (K := K) (Sum.inr α, Sum.inr v) * fockDerivOp (Sum.inr α, Sum.inr v)),
    Finset.sum_comm (f := fun α u ↦
      fockMulOp (K := K) (Sum.inr α, Sum.inl u) * fockDerivOp (Sum.inr α, Sum.inl u))]
  abel

/-! ### Section 3: Associative Double-Commutant and Multiplicity-Free K-Isotypic Splitting -/
/-- Center $Z(S) = S \cap S'$ of an operator subalgebra $S \subseteq \mathrm{End}_K(V)$. -/
def subalgCenter {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (S : Subalgebra K (Module.End K V)) : Subalgebra K (Module.End K V) := S ⊓ endCommutant S
/-- Block-diagonal compact algebra homomorphism $\prod_s M_{d_s}(K) \to \mathrm{End}_K(W)$. -/
def compactBlockHom (K : Type*) [CommRing K] {t : ℕ} (d mult : Fin t → ℕ) :
    (∀ s : Fin t, Matrix (Fin (d s)) (Fin (d s)) K) →ₐ[K]
      Module.End K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K) where
  toFun M :=
    { toFun := fun v idx ↦ ∑ j : Fin (d idx.1), M idx.1 idx.2.1 j * v ⟨idx.1, (j, idx.2.2)⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  map_one' := LinearMap.ext fun _ ↦ funext fun ⟨_, (_, _)⟩ ↦ by simp [Matrix.one_apply]
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun ⟨_, (_, _)⟩ ↦ by
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Matrix.mul_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  map_zero' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  commutes' _ := LinearMap.ext fun _ ↦ funext fun ⟨_, (_, _)⟩ ↦ by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
/-- Factor-swapping linear map on `(Σ s : Fin t, Fin (d s) × Fin (mult s)) → K`. -/
def swapBlockLin (K : Type*) [CommRing K] {t : ℕ} (d mult : Fin t → ℕ) :
    ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K) →ₗ[K]
      ((Σ s : Fin t, Fin (mult s) × Fin (d s)) → K) where
  toFun v x := v ⟨x.1, (x.2.2, x.2.1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Algebra equivalence conjugating block operators by `swapBlockLin`. -/
def swapBlockEquiv (K : Type*) [CommRing K] {t : ℕ} (d mult : Fin t → ℕ) :
    Module.End K ((Σ s : Fin t, Fin (mult s) × Fin (d s)) → K) ≃ₐ[K]
      Module.End K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K) where
  toFun T := (swapBlockLin K mult d).comp (T.comp (swapBlockLin K d mult))
  invFun T := (swapBlockLin K d mult).comp (T.comp (swapBlockLin K mult d))
  left_inv _ := LinearMap.ext fun _ ↦ rfl
  right_inv _ := LinearMap.ext fun _ ↦ rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  commutes' _ := LinearMap.ext fun _ ↦ rfl
/-- Block-diagonal partner algebra homomorphism $\prod_s M_{m_s}(K) \to \mathrm{End}_K(W)$. -/
def partnerBlockHom (K : Type*) [CommRing K] {t : ℕ} (d mult : Fin t → ℕ) :
    (∀ s : Fin t, Matrix (Fin (mult s)) (Fin (mult s)) K) →ₐ[K]
      Module.End K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K) :=
  (swapBlockEquiv K d mult).toAlgHom.comp (compactBlockHom K mult d)
/-- Compact block subalgebra $\prod_s (\mathrm{End}_K(V_s) \otimes I_{M(s)})$. -/
def compactBlockAlg (K : Type*) [CommRing K] {t : ℕ} (d mult : Fin t → ℕ) :
    Subalgebra K (Module.End K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K)) :=
  (compactBlockHom K d mult).range
/-- Dual partner block subalgebra $\prod_s (I_{V_s} \otimes \mathrm{End}_K(M(s)))$. -/
def partnerBlockAlg (K : Type*) [CommRing K] {t : ℕ} (d mult : Fin t → ℕ) :
    Subalgebra K (Module.End K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K)) :=
  (partnerBlockHom K d mult).range
/-- Central projection operator onto the $s$-th $K$-isotypic component $V_s \otimes M(s)$. -/
def sectorProjOp (K : Type*) [CommRing K] {t : ℕ} (d mult : Fin t → ℕ) (s : Fin t) :
    Module.End K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K) :=
  compactBlockHom K d mult (fun b ↦ if b = s then 1 else 0)

section BlockHelpers
/-- Matrix-row evaluation of `compactBlockHom` on the `(s, i, m)`-th coordinate. -/
theorem compactHom_apply {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    {M : ∀ s, Matrix (Fin (d s)) (Fin (d s)) K} {v : (Σ s, Fin (d s) × Fin (mult s)) → K}
    {s : Fin t} {i : Fin (d s)} {m : Fin (mult s)} :
    compactBlockHom K d mult M v ⟨s, (i, m)⟩ = ∑ j : Fin (d s), M s i j * v ⟨s, (j, m)⟩ := rfl
/-- Conjugation evaluation of `swapBlockEquiv` via `swapBlockLin`. -/
theorem swapBlockEquiv_apply {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    (T : Module.End K ((Σ s, Fin (mult s) × Fin (d s)) → K))
    (v : (Σ s, Fin (d s) × Fin (mult s)) → K) :
    swapBlockEquiv K d mult T v = swapBlockLin K mult d (T (swapBlockLin K d mult v)) := rfl
/-- Matrix-row evaluation of `partnerBlockHom` on the `(s, i, m)`-th coordinate. -/
theorem partnerHom_apply {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    {N : ∀ s, Matrix (Fin (mult s)) (Fin (mult s)) K} {v : (Σ s, Fin (d s) × Fin (mult s)) → K}
    {s : Fin t} {i : Fin (d s)} {m : Fin (mult s)} :
    partnerBlockHom K d mult N v ⟨s, (i, m)⟩ = ∑ n : Fin (mult s), N s m n * v ⟨s, (i, n)⟩ := rfl
private theorem sectorProj_apply {K : Type*} [CommRing K] {t : ℕ} (d mult : Fin t → ℕ)
    (s : Fin t) (v : (Σ s : Fin t, Fin (d s) × Fin (mult s)) → K)
    (idx : Σ s : Fin t, Fin (d s) × Fin (mult s)) :
    sectorProjOp K d mult s v idx = if idx.1 = s then v idx else 0 := by
  rcases idx with ⟨s', i, m⟩
  rw [sectorProjOp, compactHom_apply]
  exact by_eq_ne s' s (fun h ↦ by simp [h, Matrix.one_apply]) (fun h ↦ by simp [h])
private theorem sectorProj_partner {K : Type*} [CommRing K] {t : ℕ} (d mult : Fin t → ℕ)
    (s : Fin t) :
    sectorProjOp K d mult s = partnerBlockHom K d mult (fun b ↦ if b = s then 1 else 0) :=
  LinearMap.ext fun _ ↦ funext fun ⟨s', (_, _)⟩ ↦ by
    rw [sectorProj_apply, partnerHom_apply]
    exact by_eq_ne s' s (fun h ↦ by simp [h, Matrix.one_apply]) (fun h ↦ by simp [h])
private theorem sectorProj_single {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    (s : Fin t) (p : Fin (d s) × Fin (mult s)) :
    sectorProjOp K d mult s (Pi.single ⟨s, p⟩ 1) = Pi.single ⟨s, p⟩ 1 :=
  funext fun ⟨s', _⟩ ↦ by_eq_ne s' s (fun h ↦ by simp [sectorProj_apply, h])
    (fun h ↦ by simp [sectorProj_apply, h, Sigma.ext_iff])
private theorem compact_comm_partner {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    (M : ∀ s, Matrix (Fin (d s)) (Fin (d s)) K)
    (N : ∀ s, Matrix (Fin (mult s)) (Fin (mult s)) K) :
    compactBlockHom K d mult M * partnerBlockHom K d mult N =
      partnerBlockHom K d mult N * compactBlockHom K d mult M :=
  LinearMap.ext fun _ ↦ funext fun ⟨_, (_, _)⟩ ↦ by
    simp only [mul_apply_eq_comp, compactHom_apply, partnerHom_apply]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
private theorem pi_ext_single {K ι : Type*} [CommRing K] [Finite ι] [DecidableEq ι]
    {S T : Module.End K (ι → K)} (h : ∀ x : ι, S (Pi.single x 1) = T (Pi.single x 1)) : S = T :=
  LinearMap.ext fun v ↦ by
    cases nonempty_fintype ι
    have hv : v = ∑ x : ι, v x • Pi.single x (1 : K) := funext fun _ ↦ by simp [Pi.single_apply]
    rw [hv, map_sum, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, map_smul, h x]
private theorem univ_sum_single {M ι : Type*} [AddCommMonoid M] [Fintype ι] (a : ι)
    (f : ι → M) (h : ∀ b : ι, b ≠ a → f b = 0) : (∑ b : ι, f b) = f a :=
  Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hb ↦ h b hb
end BlockHelpers

/-- Howe's associative commutant theorem: `endCommutant compactBlockAlg = partnerBlockAlg`. -/
theorem commutant_compact_eq {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    (hd : ∀ s : Fin t, 0 < d s) :
    endCommutant (compactBlockAlg K d mult) = partnerBlockAlg K d mult := by
  refine le_antisymm (fun T hT ↦ ?_) ?_
  · let i₀ (s : Fin t) : Fin (d s) := ⟨0, hd s⟩
    let N (s : Fin t) : Matrix (Fin (mult s)) (Fin (mult s)) K := fun m n ↦
      (T (Pi.single ⟨s, (i₀ s, n)⟩ 1)) ⟨s, (i₀ s, m)⟩
    refine ⟨N, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine pi_ext_single fun ⟨s₂, (j, n)⟩ ↦ funext fun ⟨s₁, (i, m)⟩ ↦ ?_
    rcases eq_or_ne s₁ s₂ with rfl | hs
    · let E (s : Fin t) : Matrix (Fin (d s)) (Fin (d s)) K := fun a b ↦
        if h : s = s₁ then if h ▸ a = j ∧ h ▸ b = i₀ s₁ then 1 else 0 else 0
      have hEc := mem_endCommutant_iff.mp hT (compactBlockHom K d mult E) ⟨E, rfl⟩
      have hEn : compactBlockHom K d mult E (Pi.single ⟨s₁, (i₀ s₁, n)⟩ 1) =
          Pi.single ⟨s₁, (j, n)⟩ 1 := funext fun ⟨s', (i', m')⟩ ↦ by
        rw [compactHom_apply]
        refine by_eq_ne s' s₁ (fun hs' ↦ ?_) (fun hs' ↦ by simp [E, hs', Sigma.ext_iff])
        subst hs'
        rw [univ_sum_single (i₀ s') _ fun k hk ↦ by simp [E, hk]]
        exact by_eq_ne i' j (fun hij ↦ by_eq_ne m' n (fun hmn ↦ by simp [E, hij, hmn])
          (fun hmn ↦ by simp [E, hij, hmn])) (fun hij ↦ by simp [E, hij])
      have hval := congr_fun (LinearMap.congr_fun hEc (Pi.single ⟨s₁, (i₀ s₁, n)⟩ 1)) ⟨s₁, (i, m)⟩
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hEn, compactHom_apply] at hval
      rw [partnerHom_apply, ← hval, univ_sum_single n _ fun n' hn' ↦ by simp [hn'],
        univ_sum_single (i₀ s₁) _ fun k hk ↦ by simp [E, hk]]
      exact by_eq_ne i j (fun hij ↦ by simp [E, N, hij]) (fun hij ↦ by simp [E, hij])
    · have hP := mem_endCommutant_iff.mp hT (sectorProjOp K d mult s₂)
        ⟨fun b ↦ if b = s₂ then 1 else 0, rfl⟩
      have hval := congr_fun (LinearMap.congr_fun hP (Pi.single ⟨s₂, (j, n)⟩ 1)) ⟨s₁, (i, m)⟩
      simp only [mul_apply_eq_comp, sectorProj_apply, hs, ↓reduceIte, sectorProj_single] at hval
      rw [partnerHom_apply, ← hval]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Sigma.ext_iff, hs]
  · rintro _ ⟨N, rfl⟩
    refine mem_endCommutant_iff.mpr ?_
    rintro _ ⟨M, rfl⟩
    exact compact_comm_partner M N
/-- Symmetric double-commutant recovery: `endCommutant partnerBlockAlg = compactBlockAlg`. -/
theorem commutant_partner_eq {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    (hm : ∀ s : Fin t, 0 < mult s) :
    endCommutant (partnerBlockAlg K d mult) = compactBlockAlg K d mult := by
  ext T
  let e := swapBlockEquiv K d mult
  have he (N) : e.symm (partnerBlockHom K d mult N) = compactBlockHom K mult d N :=
    LinearMap.ext fun _ ↦ rfl
  have h1 : T ∈ endCommutant (partnerBlockAlg K d mult) ↔
      e.symm T ∈ endCommutant (compactBlockAlg K mult d) := by
    simp only [mem_endCommutant_iff]
    refine ⟨fun h _ ⟨N, hN⟩ ↦ ?_, fun h _ ⟨N, hN⟩ ↦ ?_⟩
    · rw [← hN]
      simpa [map_mul, he N] using congr_arg e.symm (h (partnerBlockHom K d mult N) ⟨N, rfl⟩)
    · rw [← hN]
      simpa [map_mul] using congr_arg e (h _ ⟨N, (he N).symm⟩)
  rw [h1, commutant_compact_eq hm]
  have heM (M) : e (partnerBlockHom K mult d M) = compactBlockHom K d mult M :=
    LinearMap.ext fun _ ↦ rfl
  have heM' (M) : e.symm (compactBlockHom K d mult M) = partnerBlockHom K mult d M :=
    LinearMap.ext fun _ ↦ rfl
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hM ⊢
    rw [← heM M, hM, AlgEquiv.apply_symm_apply]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hM ⊢
    rw [← heM' M, hM]
/-- Dimension sum-of-squares $\dim_K \mathrm{compactBlockAlg} = \sum_s d_s^2$. -/
theorem finrank_compactBlockAlg {K : Type*} [Field K] {t : ℕ} {d mult : Fin t → ℕ}
    (hm : ∀ s : Fin t, 0 < mult s) :
    Module.finrank K (compactBlockAlg K d mult) = ∑ s : Fin t, d s ^ 2 := by
  have hinj : Function.Injective (compactBlockHom K d mult).toLinearMap := fun M₁ M₂ hM ↦ by
    ext s i j
    have hv := congr_fun (LinearMap.congr_fun hM (Pi.single ⟨s, (j, ⟨0, hm s⟩)⟩ 1))
      ⟨s, (i, ⟨0, hm s⟩)⟩
    simp only [AlgHom.toLinearMap_apply, compactHom_apply] at hv
    rw [univ_sum_single j _ fun k hk ↦ by simp [hk],
      univ_sum_single j _ fun k hk ↦ by simp [hk]] at hv
    simpa using hv
  have hrange : LinearMap.range (compactBlockHom K d mult).toLinearMap =
      (compactBlockAlg K d mult).toSubmodule := rfl
  rw [← Subalgebra.finrank_toSubmodule, ← hrange,
    ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj), Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
/-- Dimension sum-of-squares $\dim_K \mathrm{partnerBlockAlg} = \sum_s m_s^2$. -/
theorem finrank_partnerBlockAlg {K : Type*} [Field K] {t : ℕ} {d mult : Fin t → ℕ}
    (hd : ∀ s : Fin t, 0 < d s) :
    Module.finrank K (partnerBlockAlg K d mult) = ∑ s : Fin t, mult s ^ 2 := by
  let e := (swapBlockEquiv K d mult).toLinearEquiv
  have hsub : Submodule.map (e : _ →ₗ[K] _) (compactBlockAlg K mult d).toSubmodule =
      (partnerBlockAlg K d mult).toSubmodule := by
    ext T
    exact ⟨fun ⟨_, ⟨N, hN⟩, hT⟩ ↦ ⟨N, hT ▸ hN ▸ rfl⟩,
      fun ⟨N, hN⟩ ↦ ⟨compactBlockHom K mult d N, ⟨N, rfl⟩, hN⟩⟩
  rw [← Subalgebra.finrank_toSubmodule, ← hsub,
    LinearEquiv.finrank_eq (e.submoduleMap (compactBlockAlg K mult d).toSubmodule).symm,
    Subalgebra.finrank_toSubmodule, finrank_compactBlockAlg hd]
/-- Joint commutant operators act by a single scalar $c_s$ on each isotypic sector $s$. -/
theorem joint_commutant_scalar {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    (hd : ∀ s : Fin t, 0 < d s) (hm : ∀ s : Fin t, 0 < mult s)
    {T : Module.End K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K)}
    (hTc : T ∈ endCommutant (compactBlockAlg K d mult))
    (hTp : T ∈ endCommutant (partnerBlockAlg K d mult)) :
    ∃ c : Fin t → K, T = ∑ s : Fin t, c s • sectorProjOp K d mult s := by
  rw [commutant_compact_eq hd] at hTc
  rw [commutant_partner_eq hm] at hTp
  obtain ⟨N, hN⟩ := hTc
  obtain ⟨M, hM⟩ := hTp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hN hM
  have hMN : compactBlockHom K d mult M = partnerBlockHom K d mult N := hM.trans hN.symm
  let c (s : Fin t) : K := N s ⟨0, hm s⟩ ⟨0, hm s⟩
  have hM_eq : M = ∑ s : Fin t, c s • (fun b ↦ if b = s then 1 else 0) := by
    ext s i j
    have h1 := congr_fun (LinearMap.congr_fun hMN (Pi.single ⟨s, (j, ⟨0, hm s⟩)⟩ 1))
      ⟨s, (i, ⟨0, hm s⟩)⟩
    rw [compactHom_apply, partnerHom_apply, univ_sum_single j _ fun k hk ↦ by simp [hk]] at h1
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [univ_sum_single s _ fun b hb ↦ by simp [Ne.symm hb]]
    refine by_eq_ne i j (fun hij ↦ ?_) (fun hij ↦ ?_)
    · subst hij
      rw [univ_sum_single ⟨0, hm s⟩ _ fun k hk ↦ by simp [hk]] at h1
      simpa [c] using h1
    · rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hij]] at h1
      simpa [Matrix.one_apply, hij] using h1
  refine ⟨c, ?_⟩
  rw [← hM, hM_eq, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (compactBlockHom K d mult).toLinearMap.map_smul (c s) _
/-- Dimension of the common center $Z(\mathrm{compactBlockAlg}) = t$. -/
theorem finrank_block_center {K : Type*} [Field K] {t : ℕ} {d mult : Fin t → ℕ}
    (hd : ∀ s : Fin t, 0 < d s) (hm : ∀ s : Fin t, 0 < mult s) :
    Module.finrank K (subalgCenter (compactBlockAlg K d mult)) = t := by
  let φ : (Fin t → K) →ₗ[K] Module.End K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K) :=
    { toFun := fun c ↦ ∑ s : Fin t, c s • sectorProjOp K d mult s
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hinj : Function.Injective φ := fun c₁ c₂ hc ↦ funext fun s ↦ by
    have hv := congr_fun (LinearMap.congr_fun hc (Pi.single ⟨s, (⟨0, hd s⟩, ⟨0, hm s⟩)⟩ 1))
      ⟨s, (⟨0, hd s⟩, ⟨0, hm s⟩)⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, sectorProj_apply] at hv
    rw [univ_sum_single s _ fun b hb ↦ by simp [Ne.symm hb],
      univ_sum_single s _ fun b hb ↦ by simp [Ne.symm hb]] at hv
    simpa using hv
  have hrange : LinearMap.range φ = (subalgCenter (compactBlockAlg K d mult)).toSubmodule := by
    ext T
    simp only [LinearMap.mem_range, Subalgebra.mem_toSubmodule, subalgCenter, Algebra.mem_inf]
    refine ⟨?_, fun ⟨hTm, hTc⟩ ↦ ?_⟩
    · rintro ⟨c, rfl⟩
      change ∑ s : Fin t, c s • sectorProjOp K d mult s ∈ compactBlockAlg K d mult ∧
        ∑ s : Fin t, c s • sectorProjOp K d mult s ∈ endCommutant (compactBlockAlg K d mult)
      have hsec (s : Fin t) : sectorProjOp K d mult s ∈ compactBlockAlg K d mult ∧
          sectorProjOp K d mult s ∈ endCommutant (compactBlockAlg K d mult) :=
        ⟨⟨fun b ↦ if b = s then 1 else 0, rfl⟩, (commutant_compact_eq (K := K) hd).symm ▸
          ⟨fun b ↦ if b = s then 1 else 0, (sectorProj_partner d mult s).symm⟩⟩
      exact ⟨sum_mem fun s _ ↦ Subalgebra.smul_mem _ (hsec s).1 _,
        sum_mem fun s _ ↦ Subalgebra.smul_mem _ (hsec s).2 _⟩
    · obtain ⟨c, hc⟩ :=
        joint_commutant_scalar hd hm hTc ((commutant_partner_eq (K := K) hm).symm ▸ hTm)
      exact ⟨c, hc.symm⟩
  rw [← Subalgebra.finrank_toSubmodule, ← hrange,
    ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective φ hinj), Module.finrank_pi, Fintype.card_fin]
/-- Every nonzero vector in $M(s)$ generates $M(s)$ under `partnerBlockAlg`. -/
theorem partner_sector_irred {K : Type*} [Field K] {t : ℕ} {d mult : Fin t → ℕ}
    (s : Fin t) (i₀ : Fin (d s)) {u : Fin (mult s) → K} (hu : u ≠ 0) (w : Fin (mult s) → K) :
    ∃ B ∈ partnerBlockAlg K d mult,
      B (fun idx ↦ if h : idx.1 = s then if idx.2.1 = h.symm ▸ i₀ then u (h ▸ idx.2.2) else 0
          else 0) =
        (fun idx ↦ if h : idx.1 = s then if idx.2.1 = h.symm ▸ i₀ then w (h ▸ idx.2.2) else 0
          else 0) := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin (mult s), u m₀ ≠ 0 := by
    by_contra hall
    exact hu (funext fun m ↦ not_ne_iff.mp (forall_not_of_not_exists hall m))
  let N (b : Fin t) : Matrix (Fin (mult b)) (Fin (mult b)) K := fun m n ↦
    if hb : b = s then if hb ▸ n = m₀ then w (hb ▸ m) * (u m₀)⁻¹ else 0 else 0
  refine ⟨partnerBlockHom K d mult N, ⟨N, rfl⟩, funext fun ⟨s', (i', m')⟩ ↦ ?_⟩
  rw [partnerHom_apply]
  refine by_eq_ne s' s (fun hs ↦ ?_) (fun hs ↦ by simp [N, hs])
  subst hs
  rw [univ_sum_single m₀ _ fun n hn ↦ by simp [N, hn]]
  exact by_eq_ne i' i₀ (fun hi ↦ by simp [N, hi, mul_assoc, inv_mul_cancel₀ hm₀])
    (fun hi ↦ by simp [N, hi])
/-- Distinct isotypic sectors have no nonzero `partnerBlockAlg`-intertwiners ($s_1 \ne s_2$). -/
theorem partner_sectors_disjoint {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    {s₁ s₂ : Fin t} (hs : s₁ ≠ s₂)
    (Φ : Module.End K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K))
    (hΦ : ∀ B ∈ partnerBlockAlg K d mult, B * Φ = Φ * B)
    (v : (Σ s : Fin t, Fin (d s) × Fin (mult s)) → K) :
    sectorProjOp K d mult s₂ (Φ (sectorProjOp K d mult s₁ v)) = 0 := by
  have hv := LinearMap.congr_fun (hΦ (sectorProjOp K d mult s₁)
    ⟨fun b ↦ if b = s₁ then 1 else 0, (sectorProj_partner d mult s₁).symm⟩) v
  simp only [mul_apply_eq_comp] at hv
  rw [← hv]
  exact funext fun idx ↦ by_eq_ne idx.1 s₂
    (fun h₂ ↦ by simp [sectorProj_apply, h₂, hs.symm]) (fun h₂ ↦ by simp [sectorProj_apply, h₂])
/-- Central projector family and dual compact/partner subalgebras on an isotypic module. -/
structure IsotypicBlockSplit (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    (t : ℕ) where
  /-- Compact group operator subalgebra. -/
  compactAlg : Subalgebra K (Module.End K V)
  /-- Dual partner operator subalgebra. -/
  partnerAlg : Subalgebra K (Module.End K V)
  /-- Central projections onto the $t$ isotypic sectors. -/
  sectorProj : Fin t → Module.End K V
/-- Extensionality for `IsotypicBlockSplit`. -/
@[scoped ext] theorem isotypicBlockSplit_ext {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {t : ℕ} {B₁ B₂ : IsotypicBlockSplit K V t} (hc : B₁.compactAlg = B₂.compactAlg)
    (hp : B₁.partnerAlg = B₂.partnerAlg) (hs : B₁.sectorProj = B₂.sectorProj) : B₁ = B₂ := by
  cases B₁
  cases B₂
  simp_all
/-- Canonical `IsotypicBlockSplit` on `(Σ s : Fin t, Fin (d s) × Fin (mult s)) → K`. -/
def fockBlockSplit (K : Type*) [CommRing K] {t : ℕ} (d mult : Fin t → ℕ) :
    IsotypicBlockSplit K ((Σ s : Fin t, Fin (d s) × Fin (mult s)) → K) t :=
  ⟨compactBlockAlg K d mult, partnerBlockAlg K d mult, sectorProjOp K d mult⟩
/-- Mutual commutant duality and orthogonal central partition of unity for `IsotypicBlockSplit`. -/
def IsBicommutantSplit {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {t : ℕ}
    (B : IsotypicBlockSplit K V t) : Prop :=
  endCommutant B.compactAlg = B.partnerAlg ∧ endCommutant B.partnerAlg = B.compactAlg ∧
    ∑ s : Fin t, B.sectorProj s = (1 : Module.End K V) ∧
    ∀ s₁ s₂ : Fin t, B.sectorProj s₁ * B.sectorProj s₂ = if s₁ = s₂ then B.sectorProj s₁ else 0
/-- Every positive-rank `fockBlockSplit` satisfies `IsBicommutantSplit`. -/
theorem isBicommutant_fockSplit {K : Type*} [CommRing K] {t : ℕ} {d mult : Fin t → ℕ}
    (hd : ∀ s : Fin t, 0 < d s) (hm : ∀ s : Fin t, 0 < mult s) :
    IsBicommutantSplit (fockBlockSplit K d mult) := by
  refine ⟨commutant_compact_eq hd, commutant_partner_eq hm,
    LinearMap.ext fun v ↦ funext fun ⟨s, _⟩ ↦ ?_, fun s₁ s₂ ↦ ?_⟩
  · simp only [fockBlockSplit, LinearMap.sum_apply, Finset.sum_apply, sectorProj_apply,
      one_apply_eq_self]
    rw [univ_sum_single s _ fun b hb ↦ by simp [Ne.symm hb]]
    simp
  · refine by_eq_ne s₁ s₂ (fun h12 ↦ h12 ▸ LinearMap.ext fun _ ↦ funext fun ⟨s, _⟩ ↦
      by_eq_ne s s₁ (fun hs ↦ by simp [fockBlockSplit, sectorProj_apply, hs])
        (fun hs ↦ by simp [fockBlockSplit, sectorProj_apply, hs]))
      (fun h12 ↦ LinearMap.ext fun _ ↦ funext fun ⟨s, _⟩ ↦
        by_eq_ne s s₂ (fun hs ↦ by simp [fockBlockSplit, sectorProj_apply, h12, hs, Ne.symm h12])
          (fun hs ↦ by simp [fockBlockSplit, sectorProj_apply, h12, hs]))
/-- Two-sector ground `IsotypicBlockSplit` over `ℚ` with dimensions $(2, 3)$ and $(3, 2)$. -/
def dyadicSplitRat :
    IsotypicBlockSplit ℚ ((Σ s : Fin 2, Fin (![2, 3] s) × Fin (![3, 2] s)) → ℚ) 2 :=
  fockBlockSplit ℚ ![2, 3] ![3, 2]
/-- Three-sector ground `IsotypicBlockSplit` over `ℚ` of dimensions $(2, 2, 3)$ and $(2, 3, 2)$. -/
def triadicSplitRat :
    IsotypicBlockSplit ℚ ((Σ s : Fin 3, Fin (![2, 2, 3] s) × Fin (![2, 3, 2] s)) → ℚ) 3 :=
  fockBlockSplit ℚ ![2, 2, 3] ![2, 3, 2]
/-- Ground verification of `dyadicSplitRat` across all fields and `finrank = 13`. -/
theorem dyadicSplit_ground :
    IsBicommutantSplit dyadicSplitRat ∧ Module.finrank ℚ dyadicSplitRat.compactAlg = 13 ∧
      Module.finrank ℚ dyadicSplitRat.partnerAlg = 13 ∧
      dyadicSplitRat.sectorProj 0 + dyadicSplitRat.sectorProj 1 = 1 := by
  have hd : ∀ s : Fin 2, 0 < (![2, 3] : Fin 2 → ℕ) s := by decide
  have hm : ∀ s : Fin 2, 0 < (![3, 2] : Fin 2 → ℕ) s := by decide
  have hbi := isBicommutant_fockSplit (K := ℚ) hd hm
  exact ⟨hbi, (finrank_compactBlockAlg (K := ℚ) hm).trans (by decide),
    (finrank_partnerBlockAlg (K := ℚ) hd).trans (by decide),
    by simpa [dyadicSplitRat, Fin.sum_univ_two] using hbi.2.2.1⟩
/-- Ground verification of `triadicSplitRat` across all fields and `finrank = 17`. -/
theorem triadicSplit_ground :
    IsBicommutantSplit triadicSplitRat ∧ Module.finrank ℚ triadicSplitRat.compactAlg = 17 ∧
      Module.finrank ℚ triadicSplitRat.partnerAlg = 17 ∧
      (triadicSplitRat.sectorProj 0) * triadicSplitRat.sectorProj 1 = 0 := by
  have hd : ∀ s : Fin 3, 0 < (![2, 2, 3] : Fin 3 → ℕ) s := by decide
  have hm : ∀ s : Fin 3, 0 < (![2, 3, 2] : Fin 3 → ℕ) s := by decide
  have hbi := isBicommutant_fockSplit (K := ℚ) hd hm
  exact ⟨hbi, (finrank_compactBlockAlg (K := ℚ) hm).trans (by decide),
    (finrank_partnerBlockAlg (K := ℚ) hd).trans (by decide),
    by simpa [triadicSplitRat] using hbi.2.2.2 0 1⟩

/-! ### Section 4: Planar Oscillator Pair, Harmonic Vacuum, and Compact-Only Sharpness -/
/-- Infinitesimal oscillator quadruple of Euler, compact-charge, raising, and lowering operators. -/
structure FockOscillatorPair (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] where
  /-- Neutral Euler grading operator. -/
  eulerOp : Module.End K V
  /-- Compact $K$-charge operator commuting with raising and lowering. -/
  chargeOp : Module.End K V
  /-- Holomorphic degree-$+2$ raising operator. -/
  raiseOp : Module.End K V
  /-- Anti-holomorphic degree-$-2$ lowering operator. -/
  lowerOp : Module.End K V
/-- Extensionality for `FockOscillatorPair`. -/
@[scoped ext] theorem fockOscillatorPair_ext {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {P₁ P₂ : FockOscillatorPair K V} (he : P₁.eulerOp = P₂.eulerOp)
    (hc : P₁.chargeOp = P₂.chargeOp) (hr : P₁.raiseOp = P₂.raiseOp)
    (hl : P₁.lowerOp = P₂.lowerOp) : P₁ = P₂ := by
  cases P₁
  cases P₂
  simp_all
/-- Bidegree oscillator commutation laws $[Q, E^\pm] = 0$ and $[E, E^\pm] = \pm 2 E^\pm$. -/
def IsBidegreePair {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (P : FockOscillatorPair K V) : Prop :=
  endoBracket P.chargeOp P.raiseOp = 0 ∧ endoBracket P.chargeOp P.lowerOp = 0 ∧
    endoBracket P.eulerOp P.raiseOp = (2 : K) • P.raiseOp ∧
    endoBracket P.eulerOp P.lowerOp = -((2 : K) • P.lowerOp)
/-- Planar $(U(1, 0), U(1, 1))$ oscillator quadruple on `MvPolynomial (Fin 2) K`. -/
noncomputable def planarOscPair (K : Type*) [CommRing K] :
    FockOscillatorPair K (MvPolynomial (Fin 2) K) :=
  ⟨fockEulerOp, (fockMulOp 0) * fockDerivOp 0 - fockMulOp 1 * fockDerivOp 1,
    (fockMulOp 0) * fockMulOp 1, fockDerivOp 1 * fockDerivOp 0⟩
/-- Contragredient $(U(0, 1), U(1, 1))$ oscillator quadruple on `MvPolynomial (Fin 2) K`. -/
noncomputable def contragredPair (K : Type*) [CommRing K] :
    FockOscillatorPair K (MvPolynomial (Fin 2) K) :=
  ⟨fockEulerOp, fockMulOp 1 * fockDerivOp 1 - (fockMulOp 0) * fockDerivOp 0,
    fockMulOp 1 * fockMulOp 0, (fockDerivOp 0) * fockDerivOp 1⟩
/-- Ground $(U(1, 0), U(1, 1))$ oscillator quadruple on `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def planarPairRat : FockOscillatorPair ℚ (MvPolynomial (Fin 2) ℚ) := planarOscPair ℚ
/-- Ground $(U(0, 1), U(1, 1))$ oscillator quadruple on `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def contragredPairRat : FockOscillatorPair ℚ (MvPolynomial (Fin 2) ℚ) :=
  contragredPair ℚ

section OscPairHelpers
private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ p : Fin 2, P p
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
private theorem euler_comm_pair {K σ : Type*} [CommRing K] [Fintype σ] (i j : σ) :
    endoBracket (fockEulerOp (K := K) (σ := σ)) (fockMulOp i * fockMulOp j) =
      (2 : K) • (fockMulOp i * fockMulOp j) ∧
    endoBracket (fockEulerOp (K := K) (σ := σ)) (fockDerivOp i * fockDerivOp j) =
      -((2 : K) • (fockDerivOp i * fockDerivOp j)) := by
  refine ⟨?_, LinearMap.ext fun P ↦ ?_⟩
  · rw [bracket_mul_right, euler_comm_mul, euler_comm_mul, ← two_smul K]
  · rw [LinearMap.congr_fun (bracket_mul_right (fockEulerOp (K := K) (σ := σ))
      (fockDerivOp i) (fockDerivOp j)) P, euler_comm_deriv, euler_comm_deriv]
    simp only [LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp, map_neg, two_smul]
    abel
private theorem charge_comm_pair {K σ : Type*} [CommRing K] {i j : σ} (hij : i ≠ j) :
    endoBracket (fockMulOp (K := K) i * fockDerivOp i - fockMulOp j * fockDerivOp j)
      (fockMulOp i * fockMulOp j) = 0 ∧
    endoBracket (fockMulOp (K := K) i * fockDerivOp i - fockMulOp j * fockDerivOp j)
      (fockDerivOp j * fockDerivOp i) = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [bracket_sub_left, bracket_polar_mul, bracket_polar_mul]
    simp [hij, hij.symm]
  · rw [bracket_sub_left, bracket_polar_deriv, bracket_polar_deriv]
    simp [hij, hij.symm, sub_eq_zero.mp (weyl_comm_deriv j i)]
end OscPairHelpers

/-- `planarOscPair K` satisfies `IsBidegreePair` and $[\partial_1 \partial_0, X_0 X_1] = E + 1$. -/
theorem planarOsc_isBideg (K : Type*) [CommRing K] :
    IsBidegreePair (planarOscPair K) ∧
      endoBracket (planarOscPair K).lowerOp (planarOscPair K).raiseOp =
        (planarOscPair K).eulerOp + 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨⟨(charge_comm_pair h01).1, (charge_comm_pair h01).2,
    (euler_comm_pair 0 1).1, (euler_comm_pair 1 0).2⟩, ?_⟩
  change endoBracket (fockDerivOp (1 : Fin 2) * fockDerivOp 0) ((fockMulOp 0) * fockMulOp 1) =
    fockEulerOp + 1
  rw [bracket_pair_mul h01.symm h01, fockEulerOp, Fin.sum_univ_two]
  simp [add_comm]
/-- `contragredPair K` satisfies `IsBidegreePair` over every commutative ring `K`. -/
theorem contragredOsc_isBideg (K : Type*) [CommRing K] : IsBidegreePair (contragredPair K) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  exact ⟨(charge_comm_pair h10).1, (charge_comm_pair h10).2,
    (euler_comm_pair 1 0).1, (euler_comm_pair 0 1).2⟩
/-- Ground verification of `planarPairRat` across all four operator fields. -/
theorem planarPair_ground :
    IsBidegreePair planarPairRat ∧
      planarPairRat.eulerOp ((MvPolynomial.X 0) * MvPolynomial.X 1) =
        2 • ((MvPolynomial.X 0) * MvPolynomial.X 1) ∧
      planarPairRat.chargeOp (MvPolynomial.X 0) = MvPolynomial.X 0 ∧
      planarPairRat.lowerOp (planarPairRat.raiseOp 1) = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact ⟨(planarOsc_isBideg ℚ).1, fockEulerOp_homog ((MvPolynomial.isHomogeneous_X ℚ 0).mul
    (MvPolynomial.isHomogeneous_X ℚ 1)),
    by simp [planarPairRat, planarOscPair, mul_apply_eq_comp],
    by simp [planarPairRat, planarOscPair, mul_apply_eq_comp, MvPolynomial.pderiv_X_of_ne h01.symm]⟩
/-- Ground verification of `contragredPairRat` across all four operator fields. -/
theorem contragredPair_ground :
    IsBidegreePair contragredPairRat ∧
      contragredPairRat.eulerOp (MvPolynomial.X 1) = MvPolynomial.X 1 ∧
      contragredPairRat.chargeOp (MvPolynomial.X 0) = -MvPolynomial.X 0 ∧
      contragredPairRat.lowerOp (contragredPairRat.raiseOp 1) = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨⟨(charge_comm_pair h10).1, (charge_comm_pair h10).2,
    (euler_comm_pair 1 0).1, (euler_comm_pair 0 1).2⟩, ?_,
    by simp [contragredPairRat, contragredPair, mul_apply_eq_comp],
    by simp [contragredPairRat, contragredPair, mul_apply_eq_comp,
      MvPolynomial.pderiv_X_of_ne h10.symm]⟩
  simpa only [contragredPairRat, contragredPair, one_smul] using
    fockEulerOp_homog (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))
/-- Planar harmonic vacuum predicate $\partial_1 \partial_0 P = 0$ on `MvPolynomial (Fin 2) K`. -/
def IsPlanarHarmonic {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) : Prop :=
  (planarOscPair K).lowerOp P = 0
/-- Pure holomorphic $X_0^k$ and anti-holomorphic $X_1^k$ monomials are planar $K$-harmonics. -/
theorem isPlanarHarmonic_pure {K : Type*} [CommRing K] (k : ℕ) :
    IsPlanarHarmonic ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ k) ∧
      IsPlanarHarmonic ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ k) := by
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨?_, ?_⟩
  · simp only [IsPlanarHarmonic, planarOscPair, mul_apply_eq_comp, fockDerivOp_apply]
    rw [MvPolynomial.pderiv_comm 1 0 _, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne hne01, mul_zero, map_zero]
  · simp only [IsPlanarHarmonic, planarOscPair, mul_apply_eq_comp, fockDerivOp_apply,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hne01.symm, mul_zero, map_zero]
/-- In characteristic zero, $P \in K[z, w]$ is planar harmonic iff all mixed monomials vanish. -/
theorem isPlanarHarmonic_iff {K : Type*} [Field K] [CharZero K] {P : MvPolynomial (Fin 2) K} :
    IsPlanarHarmonic P ↔ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      P.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) = 0 := by
  refine ⟨fun hP a b ha hb ↦ ?_, fun hcoeff ↦ ?_⟩
  · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 a' + Finsupp.single 1 b'
    have hc := congr_arg (fun Q : MvPolynomial (Fin 2) K ↦ Q.coeff m) hP
    simp only [planarOscPair, mul_apply_eq_comp, fockDerivOp_apply, MvPolynomial.coeff_pderiv,
      AddMonoidAlgebra.coeff_zero] at hc
    have hm1 : (m + Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = a' := by simp [m]
    have hm2 : m 1 = b' := by simp [m]
    have hm_eq : m + Finsupp.single (1 : Fin 2) (1 : ℕ) + Finsupp.single 0 1 =
        Finsupp.single 0 (a' + 1) + Finsupp.single 1 (b' + 1) :=
      Finsupp.ext (fin2_all (by simp [m]) (by simp [m]))
    rw [hm1, hm2, hm_eq] at hc
    have ha_ne : ((a' : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a'
    have hb_ne : ((b' : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hb_ne)).resolve_right ha_ne
  · simp only [IsPlanarHarmonic, planarOscPair, mul_apply_eq_comp, fockDerivOp_apply]
    ext m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
    have hm_eq : m + Finsupp.single (1 : Fin 2) (1 : ℕ) + Finsupp.single 0 1 =
        Finsupp.single 0 (m 0 + 1) + Finsupp.single 1 (m 1 + 1) :=
      Finsupp.ext (fin2_all (by simp) (by simp))
    rw [hm_eq, hcoeff (m 0 + 1) (m 1 + 1) (Nat.succ_pos _) (Nat.succ_pos _), zero_mul, zero_mul]
    rfl
/-- Cyclic bidegree generation $((E^+)^k)(X_0^c) = X_0^{c + k} X_1^k$ from the vacuum $X_0^c$. -/
theorem planarRaise_pow_vac {K : Type*} [CommRing K] (c k : ℕ) :
    (((planarOscPair K).raiseOp ^ k) ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ c)) =
      (MvPolynomial.X 0) ^ (c + k) * (MvPolynomial.X 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    simp only [planarOscPair, mul_apply_eq_comp, fockMulOp_apply, Nat.add_succ, pow_succ]
    ring
/-- Diagonal weight operator on the three-dimensional Fock slice $\{z, z^2 w, z^2\}$. -/
def sliceDiagOp {K : Type*} [CommRing K] (w : Fin 3 → K) : Module.End K (Fin 3 → K) where
  toFun v p := w p * v p
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]
/-- Truncated raising operator $z \mapsto z^2 w$ on the Fock slice $\{z, z^2 w, z^2\}$. -/
def sliceRaiseOp {K : Type*} [CommRing K] : Module.End K (Fin 3 → K) where
  toFun v p := (if p = 1 then (1 : K) else 0) * v 0
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]
/-- Lowering operator $z^2 w \mapsto 2 z$ from $\partial_w \partial_z(z^2 w) = 2 z$ on the slice. -/
def sliceLowerOp {K : Type*} [CommRing K] : Module.End K (Fin 3 → K) where
  toFun v p := (if p = 0 then (2 : K) else 0) * v 1
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]
/-- Compact $U(1)$-charge subalgebra generated by $\mathrm{diag}(1, 1, 2)$ on the Fock slice. -/
def chargeSliceAlg (K : Type*) [CommRing K] : Subalgebra K (Module.End K (Fin 3 → K)) :=
  Algebra.adjoin K {sliceDiagOp ![1, 1, 2]}
/-- Compact-only $K' = U(1) \times U(1)$ bidegree subalgebra on $\{z, z^2 w, z^2\}$. -/
def torusSliceAlg (K : Type*) [CommRing K] : Subalgebra K (Module.End K (Fin 3 → K)) :=
  Algebra.adjoin K {sliceDiagOp ![1, 2, 2], sliceDiagOp ![0, 1, 0]}
/-- Full $\mathfrak{u}(1, 1)$ oscillator subalgebra on the Fock slice $\{z, z^2 w, z^2\}$. -/
def oscillatorSliceAlg (K : Type*) [CommRing K] : Subalgebra K (Module.End K (Fin 3 → K)) :=
  Algebra.adjoin K {sliceDiagOp ![1, 3, 2], sliceRaiseOp, sliceLowerOp}

section SliceHelpers
private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ p : Fin 3, P p
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
private theorem mem_charge_comm {K : Type*} [CommRing K] {T : Module.End K (Fin 3 → K)} :
    T ∈ endCommutant (chargeSliceAlg K) ↔
      sliceDiagOp ![1, 1, 2] * T = T * sliceDiagOp ![1, 1, 2] := by
  refine ⟨fun hT ↦ mem_endCommutant_iff.mp hT _ (Algebra.subset_adjoin rfl), fun hcomm ↦ ?_⟩
  refine mem_endCommutant_iff.mpr fun B hB ↦ Algebra.adjoin_induction ?_ ?_ ?_ ?_ hB
  · rintro _ rfl
    exact hcomm
  · exact fun r ↦ LinearMap.ext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]
  · exact fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, h₁, h₂]
  · exact fun _ _ _ _ h₁ h₂ ↦ by rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
private theorem diag_mem_comm {K : Type*} [CommRing K] (w : Fin 3 → K) :
    sliceDiagOp w ∈ endCommutant (chargeSliceAlg K) :=
  mem_charge_comm.mpr (LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [mul_apply_eq_comp, sliceDiagOp, LinearMap.coe_mk, AddHom.coe_mk]
    ring)
private theorem raise_mem_comm {K : Type*} [CommRing K] :
    (sliceRaiseOp : Module.End K (Fin 3 → K)) ∈ endCommutant (chargeSliceAlg K) := by
  refine mem_charge_comm.mpr (LinearMap.ext fun _ ↦ funext (fin3_all ?_ ?_ ?_))
  all_goals simp [mul_apply_eq_comp, sliceDiagOp, sliceRaiseOp]
private theorem torusSlice_eigen {K : Type*} [CommRing K] {B : Module.End K (Fin 3 → K)}
    (hB : B ∈ torusSliceAlg K) : ∃ c : K, B (Pi.single 0 1) = c • Pi.single 0 1 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hB
  · rintro _ (rfl | rfl)
    · exact ⟨1, funext (fin3_all (by simp [sliceDiagOp]) (by simp [sliceDiagOp])
        (by simp [sliceDiagOp]))⟩
    · exact ⟨0, funext (fin3_all (by simp [sliceDiagOp]) (by simp [sliceDiagOp])
        (by simp [sliceDiagOp]))⟩
  · exact fun r ↦ ⟨r, funext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩
  · exact fun _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by simp [hc₁, hc₂, add_smul]⟩
  · exact fun _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
      ⟨c₂ * c₁, by simp [mul_apply_eq_comp, hc₂, map_smul, hc₁, smul_smul, mul_comm]⟩
end SliceHelpers

/-- Coordinate action of `sliceDiagOp` and evaluation
$(L_{\mathrm{sl}}(R_{\mathrm{sl}}(e_0)))_0 = 2$. -/
theorem sliceOps_apply_and_bracket (K : Type*) [CommRing K] (w v : Fin 3 → K) (p : Fin 3) :
    sliceDiagOp w v p = w p * v p ∧
      sliceLowerOp (sliceRaiseOp (Pi.single 0 (1 : K))) 0 = 2 := by
  exact ⟨rfl, by simp [sliceLowerOp, sliceRaiseOp]⟩

/-- Compact-only subalgebra incompleteness: without $\mathfrak{p}'_+ \oplus \mathfrak{p}'_-$,
`torusSliceAlg K` is strictly smaller than `endCommutant (chargeSliceAlg K)`. -/
theorem sharp_torusSlice_lt (K : Type*) [Field K] :
    torusSliceAlg K < endCommutant (chargeSliceAlg K) := by
  refine lt_of_le_of_ne (Algebra.adjoin_le ?_) fun heq ↦ ?_
  · rintro _ (rfl | rfl)
    all_goals exact diag_mem_comm _
  · have hraise : (sliceRaiseOp : Module.End K (Fin 3 → K)) ∈ torusSliceAlg K :=
      heq ▸ raise_mem_comm
    obtain ⟨c, hc⟩ := torusSlice_eigen hraise
    have h1 := congr_fun hc 1
    simp [sliceRaiseOp] at h1
/-- Exact associative spanning on the two-charge Fock slice: `oscillatorSliceAlg K` equals the
full $K$-commutant `endCommutant (chargeSliceAlg K)` in characteristic zero. -/
theorem oscillatorSlice_eq_comm (K : Type*) [Field K] [CharZero K] :
    oscillatorSliceAlg K = endCommutant (chargeSliceAlg K) := by
  refine le_antisymm (Algebra.adjoin_le ?_) fun T hT ↦ ?_
  · rintro _ (rfl | rfl | rfl)
    · exact diag_mem_comm _
    · exact raise_mem_comm
    · refine mem_charge_comm.mpr (LinearMap.ext fun _ ↦ funext (fin3_all ?_ ?_ ?_))
      all_goals simp [mul_apply_eq_comp, sliceDiagOp, sliceLowerOp]
  · have hcomm := mem_charge_comm.mp hT
    let wQ : Fin 3 → K := ![1, 1, 2]
    have hsel : ∀ j : Fin 3, sliceDiagOp wQ (Pi.single j (1 : K)) = wQ j • Pi.single j 1 := by
      refine fin3_all (funext (fin3_all ?_ ?_ ?_)) (funext (fin3_all ?_ ?_ ?_))
        (funext (fin3_all ?_ ?_ ?_))
      all_goals simp [sliceDiagOp, wQ]
    have hc (j i : Fin 3) : wQ i * T (Pi.single j 1) i = wQ j * T (Pi.single j 1) i := by
      have hv := congr_fun (LinearMap.congr_fun hcomm (Pi.single j 1)) i
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hsel j, map_smul] at hv
      exact hv
    have sub0 {x : K} (h : (1 : K) * x = (2 : K) * x) : x = 0 := by
      calc x = (2 : K) * x - (1 : K) * x := by ring
        _ = 0 := sub_eq_zero.mpr h.symm
    have hvan : T (Pi.single 2 1) 0 = 0 ∧ T (Pi.single 2 1) 1 = 0 ∧
        T (Pi.single 0 1) 2 = 0 ∧ T (Pi.single 1 1) 2 = 0 :=
      ⟨sub0 (hc 2 0), sub0 (hc 2 1), sub0 (hc 0 2).symm, sub0 (hc 1 2).symm⟩
    have hE : sliceDiagOp (![1, 3, 2] : Fin 3 → K) ∈ oscillatorSliceAlg K :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    have hR : (sliceRaiseOp : Module.End K (Fin 3 → K)) ∈ oscillatorSliceAlg K :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hL : (sliceLowerOp : Module.End K (Fin 3 → K)) ∈ oscillatorSliceAlg K :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    let P₀ : Module.End K (Fin 3 → K) := (2 : K)⁻¹ • (sliceLowerOp * sliceRaiseOp)
    let P₁ : Module.End K (Fin 3 → K) := (2 : K)⁻¹ • (sliceRaiseOp * sliceLowerOp)
    let P₂ : Module.End K (Fin 3 → K) :=
      (2 : K)⁻¹ • (sliceDiagOp ![1, 3, 2] - P₀ - (3 : K) • P₁)
    have hP₀ : P₀ ∈ oscillatorSliceAlg K := Subalgebra.smul_mem _ (mul_mem hL hR) _
    have hP₁ : P₁ ∈ oscillatorSliceAlg K := Subalgebra.smul_mem _ (mul_mem hR hL) _
    have hP₂ : P₂ ∈ oscillatorSliceAlg K :=
      Subalgebra.smul_mem _ (sub_mem (sub_mem hE hP₀) (Subalgebra.smul_mem _ hP₁ _)) _
    let S : Module.End K (Fin 3 → K) :=
      (T (Pi.single 0 1) 0) • P₀ + (T (Pi.single 0 1) 1) • (sliceRaiseOp * P₀) +
        ((2 : K)⁻¹ * T (Pi.single 1 1) 0) • (sliceLowerOp * P₁) +
        (T (Pi.single 1 1) 1) • P₁ + (T (Pi.single 2 1) 2) • P₂
    have hS : S ∈ oscillatorSliceAlg K :=
      add_mem (add_mem (add_mem (add_mem (Subalgebra.smul_mem _ hP₀ _)
        (Subalgebra.smul_mem _ (mul_mem hR hP₀) _)) (Subalgebra.smul_mem _ (mul_mem hL hP₁) _))
        (Subalgebra.smul_mem _ hP₁ _)) (Subalgebra.smul_mem _ hP₂ _)
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hTS : T = S := pi_ext_single (fin3_all (funext (fin3_all ?_ ?_ ?_))
      (funext (fin3_all ?_ ?_ ?_)) (funext (fin3_all ?_ ?_ ?_)))
    · rwa [hTS]
    all_goals
      simp only [S, P₂, P₀, P₁, hvan.1, hvan.2.1, hvan.2.2.1, hvan.2.2.2, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, sliceDiagOp, sliceRaiseOp,
        sliceLowerOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num [mul_assoc, inv_mul_cancel₀ h2]
    · rw [one_div, mul_comm (T _ _) 2, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

end RepresentationTheory.WeilRepresentation.InfinitesimalCommutant
