module

public import PaperLib.RepresentationTheory.SymmetricGroup.FullyDeletedModule
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Permutation Algebra Representations and Matrix Zero-Divisor Singularity

This module develops the canonical permutation representation of the symmetric group algebra
$R[\mathfrak{S}_n]$ on $R^n$ and $M_n(R)$ over any commutative semiring $R$, analyzes faithfulness
versus the alternating-sum kernel across degrees $n$, and proves singularity of left zero-divisors
in $M_n(R)$ over integral domains.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.MonoidAlgebra.permActionAlgHom`, `PaperLib.MonoidAlgebra.permActionAlgHom_def`,
  `PaperLib.MonoidAlgebra.permActionAlgHom_single`,
  `PaperLib.MonoidAlgebra.permActionAlgHom_apply`,
  `PaperLib.MonoidAlgebra.permActionAlgHom_const`: the $R$-algebra homomorphism
  $R[\mathfrak{S}_n] \to \mathrm{End}_R(R^n)$ lifting `Equiv.Perm.permActionEquiv R n` and
  scaling constant vectors by `MonoidAlgebra.augmentation`.
- `PaperLib.MonoidAlgebra.permMatrixAlgHom`, `PaperLib.MonoidAlgebra.permMatrixAlgHom_def`,
  `PaperLib.MonoidAlgebra.permMatrixAlgHom_mulVec`,
  `PaperLib.MonoidAlgebra.permMatrixAlgHom_apply`,
  `PaperLib.MonoidAlgebra.permMatrixAlgHom_single`,
  `PaperLib.MonoidAlgebra.permMatrixAlgHom_mulVec_const`: the associated matrix algebra
  homomorphism $R[\mathfrak{S}_n] \to M_n(R)$ with respect to the standard basis
  `Pi.basisFun R (Fin n)`.
- `PaperLib.MonoidAlgebra.permMatrixAlgHom_two_injective`: faithfulness of the $2 \times 2$
  permutation matrix representation of $R[\mathfrak{S}_2]$ over any commutative ring $R$.
- `PaperLib.MonoidAlgebra.altSumPerm`, `PaperLib.MonoidAlgebra.altSumPerm_def`,
  `PaperLib.MonoidAlgebra.coeff_altSumPerm`, `PaperLib.MonoidAlgebra.altSumPerm_ne_zero`,
  `PaperLib.MonoidAlgebra.permActionAlgHom_altSumPerm_eq_zero`,
  `PaperLib.MonoidAlgebra.permMatrixAlgHom_altSumPerm_eq_zero`,
  `PaperLib.MonoidAlgebra.not_injective_permActionAlgHom`,
  `PaperLib.MonoidAlgebra.not_injective_permMatrixAlgHom`: the alternating sum
  $\sum_{\sigma \in \mathfrak{S}_n} \mathrm{sgn}(\sigma)[\sigma]$, which is nonzero over any
  nontrivial commutative ring yet lies in the kernel for $n \ge 3$.
- `PaperLib.MonoidAlgebra.det_eq_zero_of_mul_eq_zero_of_ne_zero`,
  `PaperLib.MonoidAlgebra.not_injective_mulVec_of_mul_eq_zero`,
  `PaperLib.MonoidAlgebra.exists_ne_zero_mulVec_eq_zero_of_mul_eq_zero`: over an integral domain
  $R$, any matrix $B \in M_n(R)$ with a nonzero left annihilator $A B = 0$ ($A \ne 0$) has
  $\det(B) = 0$, non-injective action on $R^n$, and a nonzero vector $w \in R^n$ with $B w = 0$.
-/

public section

namespace PaperLib.MonoidAlgebra

open _root_.MonoidAlgebra
open scoped Matrix

section PermutationRepresentation

variable (R : Type*) [CommSemiring R] (n : ℕ)

/-- The canonical $R$-algebra homomorphism $R[\mathfrak{S}_n] \to \mathrm{End}_R(R^n)$ lifting
the permutation action `Equiv.Perm.permActionEquiv R n`. -/
noncomputable def permActionAlgHom :
    _root_.MonoidAlgebra R (Equiv.Perm (Fin n)) →ₐ[R] Module.End R (Fin n → R) :=
  _root_.MonoidAlgebra.lift R (Module.End R (Fin n → R)) (Equiv.Perm (Fin n))
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (Equiv.Perm.permActionEquiv R n))

/-- Definitional characterization of `PaperLib.MonoidAlgebra.permActionAlgHom`. -/
theorem permActionAlgHom_def :
    permActionAlgHom R n =
      _root_.MonoidAlgebra.lift R (Module.End R (Fin n → R)) (Equiv.Perm (Fin n))
        (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
          (Equiv.Perm.permActionEquiv R n)) :=
  by rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.permActionAlgHom` on a singleton `single σ r`. -/
@[simp, grind =]
theorem permActionAlgHom_single (σ : Equiv.Perm (Fin n)) (r : R) :
    permActionAlgHom R n (single σ r) =
      r • (Equiv.Perm.permActionEquiv R n σ).toLinearMap := by
  simp [permActionAlgHom]

/-- Coordinatewise action of `PaperLib.MonoidAlgebra.permActionAlgHom` on a vector
`v : Fin n → R`. -/
theorem permActionAlgHom_apply (h : _root_.MonoidAlgebra R (Equiv.Perm (Fin n)))
    (v : Fin n → R) (i : Fin n) :
    permActionAlgHom R n h v i = ∑ σ : Equiv.Perm (Fin n), h.coeff σ * v (σ.symm i) := by
  classical
  induction h using _root_.MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, coeff_add, Finsupp.add_apply,
      add_mul, Finset.sum_add_distrib]
  | single σ r =>
    simp only [permActionAlgHom_single, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      Pi.smul_apply, smul_eq_mul, Equiv.Perm.permActionEquiv_apply, coeff_single]
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ
      simp [hτ]
    · simp

/-- `PaperLib.MonoidAlgebra.permActionAlgHom` acts on constant vectors via
`MonoidAlgebra.augmentation`. -/
theorem permActionAlgHom_const (h : _root_.MonoidAlgebra R (Equiv.Perm (Fin n))) (c : R) :
    permActionAlgHom R n h (fun _ ↦ c) =
      fun _ ↦ _root_.MonoidAlgebra.augmentation R (Equiv.Perm (Fin n)) h * c := by
  induction h using _root_.MonoidAlgebra.induction_linear with
  | zero =>
    simp
    rfl
  | add x y hx hy =>
    ext i
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, add_mul]
  | single σ r =>
    ext i
    simp

/-- The $R$-algebra homomorphism $R[\mathfrak{S}_n] \to M_n(R)$ representing elements of the
permutation algebra as $n \times n$ matrices in the standard basis `Pi.basisFun R (Fin n)`. -/
noncomputable def permMatrixAlgHom :
    _root_.MonoidAlgebra R (Equiv.Perm (Fin n)) →ₐ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toMatrixAlgEquiv (Pi.basisFun R (Fin n))).toAlgHom.comp (permActionAlgHom R n)

/-- Definitional characterization of `PaperLib.MonoidAlgebra.permMatrixAlgHom`. -/
theorem permMatrixAlgHom_def :
    permMatrixAlgHom R n =
      (LinearMap.toMatrixAlgEquiv (Pi.basisFun R (Fin n))).toAlgHom.comp
        (permActionAlgHom R n) :=
  by rfl

/-- Matrix-vector multiplication by `permMatrixAlgHom R n h` coincides with
`permActionAlgHom R n h`. -/
@[simp, grind =]
theorem permMatrixAlgHom_mulVec (h : _root_.MonoidAlgebra R (Equiv.Perm (Fin n)))
    (v : Fin n → R) :
    permMatrixAlgHom R n h *ᵥ v = permActionAlgHom R n h v := by
  change LinearMap.toMatrix' (permActionAlgHom R n h) *ᵥ v = permActionAlgHom R n h v
  exact LinearMap.toMatrix'_mulVec (permActionAlgHom R n h) v

/-- Entrywise formula for `PaperLib.MonoidAlgebra.permMatrixAlgHom`. -/
theorem permMatrixAlgHom_apply (h : _root_.MonoidAlgebra R (Equiv.Perm (Fin n)))
    (i j : Fin n) :
    permMatrixAlgHom R n h i j = ∑ σ : Equiv.Perm (Fin n), if i = σ j then h.coeff σ else 0 := by
  classical
  have hcol : permMatrixAlgHom R n h i j = (permMatrixAlgHom R n h *ᵥ Pi.single j 1) i := by
    simp
  rw [hcol, permMatrixAlgHom_mulVec, permActionAlgHom_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : i = σ j <;> simp [Equiv.symm_apply_eq, hσ]

/-- Evaluation of `PaperLib.MonoidAlgebra.permMatrixAlgHom` on a singleton `single σ r`. -/
@[simp]
theorem permMatrixAlgHom_single (σ : Equiv.Perm (Fin n)) (r : R) :
    permMatrixAlgHom R n (single σ r) = Matrix.of fun i j ↦ if i = σ j then r else 0 := by
  classical
  ext i j
  rw [permMatrixAlgHom_apply, Matrix.of_apply, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    simp [coeff_single, hτ]
  · simp

/-- Matrix-vector multiplication by `permMatrixAlgHom R n h` on a constant vector scales by the
augmentation of `h`. -/
theorem permMatrixAlgHom_mulVec_const (h : _root_.MonoidAlgebra R (Equiv.Perm (Fin n))) (c : R) :
    permMatrixAlgHom R n h *ᵥ (fun _ ↦ c) =
      fun _ ↦ _root_.MonoidAlgebra.augmentation R (Equiv.Perm (Fin n)) h * c := by
  rw [permMatrixAlgHom_mulVec, permActionAlgHom_const]

end PermutationRepresentation

section FaithfulnessAndAlternatingKernel

private theorem perm_fin_two_eq_of_zero_eq {σ τ : Equiv.Perm (Fin 2)} (h0 : σ 0 = τ 0) :
    τ = σ := by
  ext x
  rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl
  · exact congrArg Fin.val h0.symm
  · have hσ : (σ 1).val ≠ (σ 0).val := Fin.val_ne_of_ne (σ.injective.ne (by decide))
    have hτ : (τ 1).val ≠ (τ 0).val := Fin.val_ne_of_ne (τ.injective.ne (by decide))
    have h0' : (σ 0).val = (τ 0).val := congrArg Fin.val h0
    omega

/-- Over any commutative ring $R$, the $2 \times 2$ permutation matrix representation
$R[\mathfrak{S}_2] \to M_2(R)$ is injective. -/
theorem permMatrixAlgHom_two_injective (R : Type*) [CommRing R] :
    Function.Injective (permMatrixAlgHom R 2) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro h hh
  ext σ
  have hentry : permMatrixAlgHom R 2 h (σ 0) 0 = 0 := by
    rw [hh]
    rfl
  rw [permMatrixAlgHom_apply] at hentry
  have hsum : (∑ τ : Equiv.Perm (Fin 2), if σ 0 = τ 0 then h.coeff τ else 0) = h.coeff σ := by
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ
      have hne : σ 0 ≠ τ 0 := fun h0 ↦ hτ (perm_fin_two_eq_of_zero_eq h0)
      simp [hne]
    · simp
  simpa [hsum] using hentry

/-- The alternating sum $\sum_{\sigma \in \mathfrak{S}_n} \mathrm{sgn}(\sigma) [\sigma]$ in
$R[\mathfrak{S}_n]$. -/
noncomputable def altSumPerm (R : Type*) [CommRing R] (n : ℕ) :
    _root_.MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ σ : Equiv.Perm (Fin n), single σ (Equiv.Perm.sign σ : R)

/-- Definitional characterization of `PaperLib.MonoidAlgebra.altSumPerm`. -/
theorem altSumPerm_def (R : Type*) [CommRing R] (n : ℕ) :
    altSumPerm R n = ∑ σ : Equiv.Perm (Fin n), single σ (Equiv.Perm.sign σ : R) :=
  by rfl

/-- The coefficient of $\sigma \in \mathfrak{S}_n$ in `altSumPerm R n` is
$(\mathrm{sgn}(\sigma) : R)$. -/
@[simp]
theorem coeff_altSumPerm (R : Type*) [CommRing R] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (altSumPerm R n).coeff σ = (Equiv.Perm.sign σ : R) := by
  classical
  simp [altSumPerm, coeff_sum, Finsupp.single_apply]

/-- Over any nontrivial commutative ring $R$, `altSumPerm R n` is nonzero for every
$n \in \mathbb{N}$. -/
theorem altSumPerm_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    altSumPerm R n ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : _root_.MonoidAlgebra R (Equiv.Perm (Fin n)) ↦ x.coeff 1) h
  simp at h1

/-- For $n \ge 3$ and any commutative ring $R$, `altSumPerm R n` acts as zero on $R^n$. -/
theorem permActionAlgHom_altSumPerm_eq_zero (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n) :
    permActionAlgHom R n (altSumPerm R n) = 0 := by
  classical
  apply LinearMap.ext
  intro v
  apply funext
  intro i
  rw [permActionAlgHom_apply, LinearMap.zero_apply, Pi.zero_apply]
  simp_rw [coeff_altSumPerm]
  have hcard : 1 < (Finset.univ.erase i : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have hai : a ≠ i := (Finset.mem_erase.mp ha).1
  have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  refine Finset.sum_involution (fun σ _ ↦ τ * σ) ?_ ?_ ?_ ?_
  · intro σ _
    have hsign : (Equiv.Perm.sign (τ * σ) : R) = -(Equiv.Perm.sign σ : R) := by
      rw [map_mul, Equiv.Perm.sign_swap hab]
      simp
    have hsymm : (τ * σ).symm i = σ.symm i := by
      rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
      simp [τ, Equiv.swap_apply_of_ne_of_ne hai.symm hbi.symm]
    rw [hsign, hsymm, neg_mul, add_neg_cancel]
  · intro σ _ _ hfix
    have hτ1 : τ = 1 := by simpa using congrArg (· * σ⁻¹) hfix
    have hba : b = a := by simpa [τ] using Equiv.Perm.congr_fun hτ1 a
    exact hab hba.symm
  · intro σ _
    exact Finset.mem_univ _
  · intro σ _
    simp [τ, ← mul_assoc]

/-- For $n \ge 3$ and any commutative ring $R$, `altSumPerm R n` lies in the kernel of
`permMatrixAlgHom R n`. -/
theorem permMatrixAlgHom_altSumPerm_eq_zero (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n) :
    permMatrixAlgHom R n (altSumPerm R n) = 0 := by
  rw [permMatrixAlgHom_def, AlgHom.comp_apply, permActionAlgHom_altSumPerm_eq_zero R hn, map_zero]

/-- For $n \ge 3$ and any nontrivial commutative ring $R$, `permActionAlgHom R n` is not
injective. -/
theorem not_injective_permActionAlgHom (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 3 ≤ n) : ¬ Function.Injective (permActionAlgHom R n) := by
  intro hinj
  apply altSumPerm_ne_zero R n
  exact hinj ((permActionAlgHom_altSumPerm_eq_zero R hn).trans (map_zero _).symm)

/-- For $n \ge 3$ and any nontrivial commutative ring $R$, `permMatrixAlgHom R n` is not
injective. -/
theorem not_injective_permMatrixAlgHom (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 3 ≤ n) : ¬ Function.Injective (permMatrixAlgHom R n) := by
  intro hinj
  apply altSumPerm_ne_zero R n
  exact hinj ((permMatrixAlgHom_altSumPerm_eq_zero R hn).trans (map_zero _).symm)

end FaithfulnessAndAlternatingKernel

section LeftZeroDivisorSingularity

/-- Over an integral domain $R$, if $A B = 0$ in $M_n(R)$ with $A \ne 0$, then $\det(B) = 0$. -/
theorem det_eq_zero_of_mul_eq_zero_of_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 0) (hA : A ≠ 0) :
    Matrix.det B = 0 := by
  have h0 : Matrix.det B • A = 0 := by
    calc Matrix.det B • A
      _ = A * (Matrix.det B • (1 : Matrix (Fin n) (Fin n) R)) := by simp
      _ = A * (B * B.adjugate) := by rw [Matrix.mul_adjugate]
      _ = (A * B) * B.adjugate := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hAB, Matrix.zero_mul]
  by_contra hdet
  apply hA
  ext i j
  have hij : Matrix.det B * A i j = 0 := by
    simpa using congr_fun (congr_fun h0 i) j
  exact (mul_eq_zero.mp hij).resolve_left hdet

/-- Over an integral domain $R$, if $A B = 0$ in $M_n(R)$ with $A \ne 0$, then left multiplication
by $B$ on $R^n$ is not injective. -/
theorem not_injective_mulVec_of_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 0) (hA : A ≠ 0) :
    ¬ Function.Injective (fun v : Fin n → R ↦ B *ᵥ v) := by
  have hdet : Matrix.det B = 0 := det_eq_zero_of_mul_eq_zero_of_ne_zero hAB hA
  change ¬ Function.Injective B.mulVec
  rw [← Matrix.isLeftRegular_iff_mulVec_injective, Matrix.isLeftRegular_iff_nonsingular,
    Matrix.nonsingular_iff_det_ne_zero, not_not]
  exact hdet

/-- Over an integral domain $R$, if $A B = 0$ in $M_n(R)$ with $A \ne 0$, then there exists a
nonzero vector $w \in R^n$ with $B w = 0$. -/
theorem exists_ne_zero_mulVec_eq_zero_of_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 0) (hA : A ≠ 0) :
    ∃ w : Fin n → R, w ≠ 0 ∧ B *ᵥ w = 0 := by
  have hninj : ¬ Function.Injective (Matrix.mulVecLin B) :=
    not_injective_mulVec_of_mul_eq_zero hAB hA
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  obtain ⟨w, hw0, hwne⟩ := hninj
  exact ⟨w, hwne, hw0⟩

end LeftZeroDivisorSingularity

section Witnesses

/-- Non-vacuity witness for $n = 2$: in $\mathbb{Z}[\mathfrak{S}_2]$, the elements
$a = [1] - [(0\,1)]$ and $b = [1] + [(0\,1)]$ map to nonzero $2 \times 2$ matrices with $A B = 0$,
$\det(B) = 0$, and $B \cdot (1, -1)^{\mathsf{T}} = 0$. -/
private theorem permMatrixAlgHom_two_zeroDivisor_witness :
    let a : _root_.MonoidAlgebra ℤ (Equiv.Perm (Fin 2)) :=
      single 1 1 - single (Equiv.swap 0 1) 1
    let b : _root_.MonoidAlgebra ℤ (Equiv.Perm (Fin 2)) :=
      single 1 1 + single (Equiv.swap 0 1) 1
    let A := permMatrixAlgHom ℤ 2 a
    let B := permMatrixAlgHom ℤ 2 b
    a ≠ 0 ∧ A ≠ 0 ∧ A * B = 0 ∧ Matrix.det B = 0 ∧
      ∃ w : Fin 2 → ℤ, w ≠ 0 ∧ B *ᵥ w = 0 := by
  intro a b A B
  have ha : a ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : _root_.MonoidAlgebra ℤ (Equiv.Perm (Fin 2)) ↦ x.coeff 1) h
    simp [a] at h0
  have hA : A ≠ 0 := fun h ↦
    ha (permMatrixAlgHom_two_injective ℤ (h.trans (map_zero _).symm))
  have hab : a * b = 0 := by
    have hsw : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
    simp only [a, b, sub_mul, mul_add, single_mul_single, one_mul, mul_one, hsw]
    abel
  have hAB : A * B = 0 := by
    rw [← map_mul, hab, map_zero]
  exact ⟨ha, hA, hAB, det_eq_zero_of_mul_eq_zero_of_ne_zero hAB hA,
    exists_ne_zero_mulVec_eq_zero_of_mul_eq_zero hAB hA⟩

/-- Sharpness witness for $n = 3$: `altSumPerm` is nonzero in both $\mathbb{Z}[\mathfrak{S}_3]$ and
$\mathbb{F}_2[\mathfrak{S}_3]$ yet vanishes under `permMatrixAlgHom`. -/
private theorem altSumPerm_three_kernel_witness :
    altSumPerm ℤ 3 ≠ 0 ∧ permMatrixAlgHom ℤ 3 (altSumPerm ℤ 3) = 0 ∧
      altSumPerm (ZMod 2) 3 ≠ 0 ∧ permMatrixAlgHom (ZMod 2) 3 (altSumPerm (ZMod 2) 3) = 0 :=
  ⟨altSumPerm_ne_zero ℤ 3, permMatrixAlgHom_altSumPerm_eq_zero ℤ (by decide),
    altSumPerm_ne_zero (ZMod 2) 3, permMatrixAlgHom_altSumPerm_eq_zero (ZMod 2) (by decide)⟩

end Witnesses

end PaperLib.MonoidAlgebra
