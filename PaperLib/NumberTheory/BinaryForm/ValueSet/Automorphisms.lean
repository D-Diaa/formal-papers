module

public import PaperLib.NumberTheory.BinaryForm.ValueSet.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Polynomial.Homogenize

/-!
# Automorphism Groups, Isomorphism Cosets, and $\mathbf{D}_4$-Symmetry of Binary Forms

This module develops the automorphism group $\mathrm{Aut}(F, K) \le \mathrm{GL}_2(K)$ and
isomorphism sets $\mathrm{Isom}(F_1 \to F_2, K)$ of binary forms of degree $d$ over a field $K$,
the dihedral subgroup $\mathbf{D}_4 \le \mathrm{GL}_2(R)$, the monomial-coefficient
characterization of $\mathbf{D}_4 \subseteq \mathrm{Aut}(G, K)$, and the rigidity theorem
showing that for $d \ge 3$ and $G \in \mathrm{Bin}(d, \mathbb{Q})$ with
$\mathbf{D}_4 \subseteq \mathrm{Aut}(G, \mathbb{Q})$, we have $\mathrm{Aut}(G, \mathbb{Q}) =
\mathbf{D}_4$ (and in particular $\mathrm{Aut}(X^4 + Y^4, \mathbb{Q}) = \mathbf{D}_4$).

## Main declarations

* `NumberTheory.BinaryFormValueSet.autGroup`: the subgroup
  $\mathrm{Aut}(F, K) = \{\gamma \in \mathrm{GL}_2(K) : F \circ \gamma = F\}$.
* `NumberTheory.BinaryFormValueSet.autGroup_actMatrix`: the conjugation formula
  $\mathrm{Aut}(F \circ \lambda, K) = \lambda^{-1} \mathrm{Aut}(F, K) \lambda$.
* `NumberTheory.BinaryFormValueSet.isomSet`: the set
  $\mathrm{Isom}(F_1 \to F_2, K) = \{\phi \in \mathrm{GL}_2(K) : F_1 \circ \phi = F_2\}$, with
  left/right coset decompositions `isomSet_eq_left_coset`, `isomSet_eq_right_coset`,
  `isomSet_symm_eq_left_coset`, and `isomSet_symm_eq_right_coset`.
* `NumberTheory.BinaryFormValueSet.d4A1`, `NumberTheory.BinaryFormValueSet.d4A2`,
  `NumberTheory.BinaryFormValueSet.d4A3`, `NumberTheory.BinaryFormValueSet.dihedralD4`: the
  generators and order-$8$ dihedral subgroup $\mathbf{D}_4 \le \mathrm{GL}_2(R)$.
* `NumberTheory.BinaryFormValueSet.dihedralD4_le_autGroup_iff`: coefficient characterization
  $\mathbf{D}_4 \subseteq \mathrm{Aut}(G, K) \iff (\forall k\ \text{odd},\ a_k = 0) \land
  (\forall k,\ a_k = a_{d - k})$.
* `NumberTheory.BinaryFormValueSet.autGroup_eq_dihedralD4_of_le`: for $d \ge 3$ and
  $G \in \mathrm{Bin}(d, \mathbb{Q})$, $\mathbf{D}_4 \subseteq \mathrm{Aut}(G, \mathbb{Q})$
  implies $\mathrm{Aut}(G, \mathbb{Q}) = \mathbf{D}_4$.
* `NumberTheory.BinaryFormValueSet.autGroup_sumPowForm_four`:
  $\mathrm{Aut}(X^4 + Y^4, \mathbb{Q}) = \mathbf{D}_4$.
-/

@[expose] public section

namespace NumberTheory.BinaryFormValueSet

open Matrix MvPolynomial

/-! ### Automorphism groups, isomorphism sets, and conjugation -/

section AutAndIsom

variable {K : Type*} [Field K] {d : ℕ}

/-- The automorphism group
$\mathrm{Aut}(F, K) = \{\gamma \in \mathrm{GL}_2(K) : F \circ \gamma = F\}$
of a binary form $F$ of degree $d$ over a field $K$. -/
def autGroup (F : homogeneousSubmodule (Fin 2) K d) : Subgroup (GL (Fin 2) K) where
  carrier := { γ : GL (Fin 2) K | actMatrix F (γ : Matrix (Fin 2) (Fin 2) K) = F }
  one_mem' := actMatrix_one F
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    change actMatrix F ((γ₁ * γ₂ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = F
    rw [Units.val_mul, actMatrix_mul, h₁, h₂]
  inv_mem' {γ} hγ := by
    change actMatrix F ((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = F
    have h := congrArg (fun G ↦ actMatrix G ((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
      hγ.symm
    simpa [← actMatrix_mul, ← Units.val_mul] using h

@[simp]
theorem mem_autGroup_iff (F : homogeneousSubmodule (Fin 2) K d) (γ : GL (Fin 2) K) :
    γ ∈ autGroup F ↔ actMatrix F (γ : Matrix (Fin 2) (Fin 2) K) = F :=
  Iff.rfl

/-- Conjugation characterization of `autGroup (F ∘ γ)`. -/
theorem mem_autGroup_actMatrix_iff (F : homogeneousSubmodule (Fin 2) K d) (γ τ : GL (Fin 2) K) :
    τ ∈ autGroup (actMatrix F (γ : Matrix (Fin 2) (Fin 2) K)) ↔ γ * τ * γ⁻¹ ∈ autGroup F := by
  simp only [mem_autGroup_iff, Units.val_mul, actMatrix_mul]
  constructor
  · intro h
    rw [h]
    simp [← actMatrix_mul]
  · intro h
    have h1 := congrArg (fun H ↦ actMatrix H (γ : Matrix (Fin 2) (Fin 2) K)) h
    rw [← actMatrix_mul, ← actMatrix_mul, ← Units.val_mul, ← Units.val_mul] at h1
    simpa [mul_assoc] using h1

/-- The conjugation formula $\mathrm{Aut}(F \circ \lambda, K) =
\lambda^{-1} \mathrm{Aut}(F, K) \lambda$. -/
theorem autGroup_actMatrix (F : homogeneousSubmodule (Fin 2) K d) (γ : GL (Fin 2) K) :
    autGroup (actMatrix F (γ : Matrix (Fin 2) (Fin 2) K)) =
      (autGroup F).map (MulAut.conj γ⁻¹).toMonoidHom := by
  ext τ
  simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulAut.conj_apply, inv_inv]
  constructor
  · intro hτ
    refine ⟨γ * τ * γ⁻¹, (mem_autGroup_actMatrix_iff F γ τ).mp hτ, ?_⟩
    group
  · rintro ⟨σ, hσ, rfl⟩
    rw [mem_autGroup_actMatrix_iff]
    simpa [mul_assoc] using hσ

/-- The set $\mathrm{Isom}(F_1 \to F_2, K) = \{\phi \in \mathrm{GL}_2(K) : F_1 \circ \phi = F_2\}$
of linear isomorphisms sending $F_1$ to $F_2$. -/
def isomSet (F₁ F₂ : homogeneousSubmodule (Fin 2) K d) : Set (GL (Fin 2) K) :=
  { φ : GL (Fin 2) K | actMatrix F₁ (φ : Matrix (Fin 2) (Fin 2) K) = F₂ }

@[simp]
theorem mem_isomSet_iff (F₁ F₂ : homogeneousSubmodule (Fin 2) K d) (φ : GL (Fin 2) K) :
    φ ∈ isomSet F₁ F₂ ↔ actMatrix F₁ (φ : Matrix (Fin 2) (Fin 2) K) = F₂ :=
  Iff.rfl

theorem inv_mem_isomSet_iff {F₁ F₂ : homogeneousSubmodule (Fin 2) K d} {φ : GL (Fin 2) K} :
    φ⁻¹ ∈ isomSet F₂ F₁ ↔ φ ∈ isomSet F₁ F₂ := by
  simp only [mem_isomSet_iff]
  constructor <;> intro h
  · have h1 := congrArg (fun H ↦ actMatrix H (φ : Matrix (Fin 2) (Fin 2) K)) h
    simpa [← actMatrix_mul, ← Units.val_mul] using h1.symm
  · have h1 := congrArg (fun H ↦ actMatrix H ((φ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) h
    simpa [← actMatrix_mul, ← Units.val_mul] using h1.symm

/-- If $\rho \in \mathrm{Isom}(F_1 \to F_2, K)$, then
$\mathrm{Isom}(F_1 \to F_2, K) = \rho \cdot \mathrm{Aut}(F_2, K)$. -/
theorem isomSet_eq_left_coset {F₁ F₂ : homogeneousSubmodule (Fin 2) K d} {ρ : GL (Fin 2) K}
    (hρ : ρ ∈ isomSet F₁ F₂) :
    isomSet F₁ F₂ = (fun τ ↦ ρ * τ) '' (autGroup F₂ : Set (GL (Fin 2) K)) := by
  ext φ
  simp only [mem_isomSet_iff, Set.mem_image, SetLike.mem_coe, mem_autGroup_iff]
  constructor
  · intro hφ
    refine ⟨ρ⁻¹ * φ, ?_, by group⟩
    rw [Units.val_mul, actMatrix_mul]
    have hρinv : actMatrix F₂ ((ρ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = F₁ :=
      inv_mem_isomSet_iff.mpr hρ
    rw [hρinv, hφ]
  · rintro ⟨τ, hτ, rfl⟩
    rw [Units.val_mul, actMatrix_mul, hρ, hτ]

/-- If $\rho \in \mathrm{Isom}(F_1 \to F_2, K)$, then
$\mathrm{Isom}(F_1 \to F_2, K) = \mathrm{Aut}(F_1, K) \cdot \rho$. -/
theorem isomSet_eq_right_coset {F₁ F₂ : homogeneousSubmodule (Fin 2) K d} {ρ : GL (Fin 2) K}
    (hρ : ρ ∈ isomSet F₁ F₂) :
    isomSet F₁ F₂ = (fun σ ↦ σ * ρ) '' (autGroup F₁ : Set (GL (Fin 2) K)) := by
  ext φ
  simp only [mem_isomSet_iff, Set.mem_image, SetLike.mem_coe, mem_autGroup_iff]
  constructor
  · intro hφ
    refine ⟨φ * ρ⁻¹, ?_, by group⟩
    rw [Units.val_mul, actMatrix_mul, hφ]
    exact inv_mem_isomSet_iff.mpr hρ
  · rintro ⟨σ, hσ, rfl⟩
    rw [Units.val_mul, actMatrix_mul, hσ, hρ]

/-- If $\rho \in \mathrm{Isom}(F_1 \to F_2, K)$, then
$\mathrm{Isom}(F_2 \to F_1, K) = \rho^{-1} \cdot \mathrm{Aut}(F_1, K)$. -/
theorem isomSet_symm_eq_left_coset {F₁ F₂ : homogeneousSubmodule (Fin 2) K d} {ρ : GL (Fin 2) K}
    (hρ : ρ ∈ isomSet F₁ F₂) :
    isomSet F₂ F₁ = (fun σ ↦ ρ⁻¹ * σ) '' (autGroup F₁ : Set (GL (Fin 2) K)) :=
  isomSet_eq_left_coset (inv_mem_isomSet_iff.mpr hρ)

/-- If $\rho \in \mathrm{Isom}(F_1 \to F_2, K)$, then
$\mathrm{Isom}(F_2 \to F_1, K) = \mathrm{Aut}(F_2, K) \cdot \rho^{-1}$. -/
theorem isomSet_symm_eq_right_coset {F₁ F₂ : homogeneousSubmodule (Fin 2) K d} {ρ : GL (Fin 2) K}
    (hρ : ρ ∈ isomSet F₁ F₂) :
    isomSet F₂ F₁ = (fun τ ↦ τ * ρ⁻¹) '' (autGroup F₂ : Set (GL (Fin 2) K)) :=
  isomSet_eq_right_coset (inv_mem_isomSet_iff.mpr hρ)

/-- Two subgroups $H_1, H_2 \le \mathrm{GL}_2(K)$ are $\mathrm{GL}_2(K)$-conjugate
($H_1 \simeq_{\mathrm{GL}_2(K)} H_2$) if $H_1 = \gamma^{-1} H_2 \gamma$ for some
$\gamma \in \mathrm{GL}_2(K)$. -/
def IsGL2Conjugate (H₁ H₂ : Subgroup (GL (Fin 2) K)) : Prop :=
  ∃ γ : GL (Fin 2) K, H₁ = H₂.map (MulAut.conj γ⁻¹).toMonoidHom

theorem isGL2Conjugate_refl (H : Subgroup (GL (Fin 2) K)) : IsGL2Conjugate H H := by
  refine ⟨1, ?_⟩
  ext x
  simp

theorem isGL2Conjugate_symm {H₁ H₂ : Subgroup (GL (Fin 2) K)} (h : IsGL2Conjugate H₁ H₂) :
    IsGL2Conjugate H₂ H₁ := by
  rcases h with ⟨γ, rfl⟩
  refine ⟨γ⁻¹, ?_⟩
  ext x
  simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulAut.conj_apply, inv_inv]
  constructor
  · intro hx
    exact ⟨γ⁻¹ * x * γ, ⟨x, hx, rfl⟩, by group⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have heq : γ * (γ⁻¹ * y * γ) * γ⁻¹ = y := by group
    simpa [heq] using hy

theorem isGL2Conjugate_trans {H₁ H₂ H₃ : Subgroup (GL (Fin 2) K)}
    (h₁₂ : IsGL2Conjugate H₁ H₂) (h₂₃ : IsGL2Conjugate H₂ H₃) : IsGL2Conjugate H₁ H₃ := by
  rcases h₁₂ with ⟨γ₁, rfl⟩
  rcases h₂₃ with ⟨γ₂, rfl⟩
  refine ⟨γ₂ * γ₁, ?_⟩
  ext x
  simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulAut.conj_apply, inv_inv, _root_.mul_inv_rev]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by group⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨γ₂⁻¹ * y * γ₂, ⟨y, hy, rfl⟩, by group⟩

end AutAndIsom

/-- $\mathrm{GL}_2(K)$-conjugacy is an equivalence relation on subgroups of $\mathrm{GL}_2(K)$. -/
theorem isGL2Conjugate_equivalence (K : Type*) [Field K] :
    Equivalence (IsGL2Conjugate (K := K)) :=
  ⟨isGL2Conjugate_refl, isGL2Conjugate_symm, isGL2Conjugate_trans⟩

section AutAndIsom

variable {K : Type*} [Field K] {d : ℕ}

/-- If $F_1 = F_2 \circ \rho$ for $\rho \in \mathrm{GL}_2(K)$, then
$\mathrm{Aut}(F_1, K) \simeq_{\mathrm{GL}_2(K)} \mathrm{Aut}(F_2, K)$. -/
theorem isGL2Conjugate_autGroup_of_isomSet {F₁ F₂ : homogeneousSubmodule (Fin 2) K d}
    {ρ : GL (Fin 2) K} (hρ : ρ ∈ isomSet F₂ F₁) :
    IsGL2Conjugate (autGroup F₁) (autGroup F₂) :=
  ⟨ρ, by rw [← hρ, autGroup_actMatrix]⟩

/-- If $F_1 \sim_{\mathrm{GL}_2(\mathbb{Z})} F_2$ over $K$, then
$\mathrm{Aut}(F_1, K) \simeq_{\mathrm{GL}_2(K)} \mathrm{Aut}(F_2, K)$. -/
theorem isGL2Conjugate_autGroup_of_isGL2ZEquiv {F₁ F₂ : homogeneousSubmodule (Fin 2) K d}
    (h : IsGL2ZEquiv F₁ F₂) : IsGL2Conjugate (autGroup F₁) (autGroup F₂) := by
  rcases h with ⟨γ, rfl⟩
  let γK : GL (Fin 2) K := Matrix.GeneralLinearGroup.map (Int.castRingHom K) γ
  exact isGL2Conjugate_symm ⟨γK, autGroup_actMatrix F₁ γK⟩

end AutAndIsom

/-! ### The dihedral subgroup $\mathbf{D}_4 \le \mathrm{GL}_2(R)$ -/

section DihedralD4

/-- The order-$4$ rotation generator $A_1 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ of
$\mathbf{D}_4$. -/
def d4A1 (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, 1; -1, 0], !![0, -1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The reflection generator $A_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of
$\mathbf{D}_4$. -/
def d4A2 (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The diagonal reflection $A_3 = A_1 A_2 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ in
$\mathbf{D}_4$. -/
def d4A3 (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

@[simp]
theorem coe_d4A1 (R : Type*) [CommRing R] :
    ((d4A1 R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![0, 1; -1, 0] :=
  rfl

@[simp]
theorem coe_d4A2 (R : Type*) [CommRing R] :
    ((d4A2 R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![0, 1; 1, 0] :=
  rfl

@[simp]
theorem coe_d4A3 (R : Type*) [CommRing R] :
    ((d4A3 R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, 0; 0, -1] :=
  rfl

@[simp]
theorem d4A1_sq (R : Type*) [CommRing R] : d4A1 R ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem d4A2_sq (R : Type*) [CommRing R] : d4A2 R ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem d4A3_sq (R : Type*) [CommRing R] : d4A3 R ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem d4A1_mul_d4A2 (R : Type*) [CommRing R] : d4A1 R * d4A2 R = d4A3 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem d4A2_mul_d4A1 (R : Type*) [CommRing R] : d4A2 R * d4A1 R = -d4A3 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem d4A3_mul_d4A1 (R : Type*) [CommRing R] : d4A3 R * d4A1 R = d4A2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem d4A1_mul_d4A3 (R : Type*) [CommRing R] : d4A1 R * d4A3 R = -d4A2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem d4A3_mul_d4A2 (R : Type*) [CommRing R] : d4A3 R * d4A2 R = d4A1 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem d4A2_mul_d4A3 (R : Type*) [CommRing R] : d4A2 R * d4A3 R = -d4A1 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem d4A1_inv (R : Type*) [CommRing R] : (d4A1 R)⁻¹ = -d4A1 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d4A1]

@[simp]
theorem d4A2_inv (R : Type*) [CommRing R] : (d4A2 R)⁻¹ = d4A2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem d4A3_inv (R : Type*) [CommRing R] : (d4A3 R)⁻¹ = d4A3 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The dihedral subgroup $\mathbf{D}_4 \le \mathrm{GL}_2(R)$ generated by $A_1$ and $A_2$. -/
def dihedralD4 (R : Type*) [CommRing R] : Subgroup (GL (Fin 2) R) :=
  Subgroup.closure {d4A1 R, d4A2 R}

theorem d4A1_mem_dihedralD4 (R : Type*) [CommRing R] : d4A1 R ∈ dihedralD4 R :=
  Subgroup.subset_closure (by simp)

theorem d4A2_mem_dihedralD4 (R : Type*) [CommRing R] : d4A2 R ∈ dihedralD4 R :=
  Subgroup.subset_closure (by simp)

theorem d4A3_mem_dihedralD4 (R : Type*) [CommRing R] : d4A3 R ∈ dihedralD4 R := by
  rw [← d4A1_mul_d4A2]
  exact Subgroup.mul_mem _ (d4A1_mem_dihedralD4 R) (d4A2_mem_dihedralD4 R)

theorem neg_one_mem_dihedralD4 (R : Type*) [CommRing R] : (-1 : GL (Fin 2) R) ∈ dihedralD4 R := by
  rw [← d4A1_sq R, sq]
  exact Subgroup.mul_mem _ (d4A1_mem_dihedralD4 R) (d4A1_mem_dihedralD4 R)

theorem neg_mem_dihedralD4_iff (R : Type*) [CommRing R] (γ : GL (Fin 2) R) :
    -γ ∈ dihedralD4 R ↔ γ ∈ dihedralD4 R := by
  have hneg : -γ = (-1 : GL (Fin 2) R) * γ := by ext i j; simp
  rw [hneg]
  exact (dihedralD4 R).mul_mem_cancel_left (neg_one_mem_dihedralD4 R)

/-- Explicit 8-element enumeration of $\mathbf{D}_4$:
$\mathbf{D}_4 = \{\mathrm{id}, A_1, A_2, A_3, -\mathrm{id}, -A_1, -A_2, -A_3\}$. -/
theorem mem_dihedralD4_iff (R : Type*) [CommRing R] (γ : GL (Fin 2) R) :
    γ ∈ dihedralD4 R ↔
      γ = 1 ∨ γ = d4A1 R ∨ γ = d4A2 R ∨ γ = d4A3 R ∨
        γ = -1 ∨ γ = -d4A1 R ∨ γ = -d4A2 R ∨ γ = -d4A3 R := by
  constructor
  · intro hγ
    refine Subgroup.closure_induction (p := fun x _ ↦
        x = 1 ∨ x = d4A1 R ∨ x = d4A2 R ∨ x = d4A3 R ∨
          x = -1 ∨ x = -d4A1 R ∨ x = -d4A2 R ∨ x = -d4A3 R)
      ?_ ?_ ?_ ?_ hγ
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> tauto
    · exact Or.inl rfl
    · intro x y _ _ hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [← sq]
    · intro x _ hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl inv_one
      · simp
      · simp
      · simp
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl inv_neg_one))))
      · rw [inv_neg, d4A1_inv, neg_neg]
        exact Or.inr (Or.inl rfl)
      · rw [inv_neg, d4A2_inv]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · rw [inv_neg, d4A3_inv]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Subgroup.one_mem _
    · exact d4A1_mem_dihedralD4 R
    · exact d4A2_mem_dihedralD4 R
    · exact d4A3_mem_dihedralD4 R
    · exact neg_one_mem_dihedralD4 R
    · exact (neg_mem_dihedralD4_iff R _).mpr (d4A1_mem_dihedralD4 R)
    · exact (neg_mem_dihedralD4_iff R _).mpr (d4A2_mem_dihedralD4 R)
    · exact (neg_mem_dihedralD4_iff R _).mpr (d4A3_mem_dihedralD4 R)

private lemma neg_sq_gl {R : Type*} [CommRing R] (x : GL (Fin 2) R) : (-x) ^ 2 = x ^ 2 := by
  ext i j
  simp [sq]

private lemma neg_one_sq_gl {R : Type*} [CommRing R] : (-1 : GL (Fin 2) R) ^ 2 = 1 := by
  ext i j
  simp [sq]

/-- Every element of $\mathbf{D}_4$ satisfies $\gamma^4 = 1$. -/
theorem pow_four_eq_one_of_mem_dihedralD4 {R : Type*} [CommRing R] {γ : GL (Fin 2) R}
    (hγ : γ ∈ dihedralD4 R) : γ ^ 4 = 1 := by
  have h4 : ∀ x : GL (Fin 2) R, x ^ 4 = (x ^ 2) ^ 2 := fun x ↦ by rw [← pow_mul]
  rcases (mem_dihedralD4_iff R γ).mp hγ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · rw [h4, d4A1_sq, neg_one_sq_gl]
  · rw [h4, d4A2_sq, one_pow]
  · rw [h4, d4A3_sq, one_pow]
  · rw [h4, neg_one_sq_gl, one_pow]
  · rw [h4, neg_sq_gl, d4A1_sq, neg_one_sq_gl]
  · rw [h4, neg_sq_gl, d4A2_sq, one_pow]
  · rw [h4, neg_sq_gl, d4A3_sq, one_pow]

end DihedralD4

/-! ### Coefficient characterization and rigidity of $\mathbf{D}_4$ -/

section D4Rigidity

private lemma coeffForm_actMatrix_d4A2 {K : Type*} [Field K] {d : ℕ}
    (G : homogeneousSubmodule (Fin 2) K d) (k : Fin (d + 1)) :
    coeffForm (actMatrix G ((d4A2 K : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) k =
      coeffForm G (Fin.rev k) := by
  have hsum : (actMatrix G ((d4A2 K : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) :
      MvPolynomial (Fin 2) K) =
      ∑ j : Fin (d + 1), C (coeffForm G (Fin.rev j)) * X 0 ^ (j : ℕ) * X 1 ^ (d - j) := by
    rw [coe_actMatrix]
    conv_lhs => rw [form_eq_sum_monomial G]
    simp only [map_sum, map_mul, map_pow, linearSubst_X, algHom_C, coe_d4A2]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.2
    have h1 : d + 1 - (j + 1) = d - j := by omega
    have h2 : d - (d - j) = j := by omega
    simp only [Fin.revPerm_apply, Fin.val_rev, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    rw [h1, h2]
    simp only [C_0, zero_mul, zero_add, C_1, one_mul, add_zero]
    change C (coeffForm G (Fin.rev j)) * X 1 ^ (d - (j : ℕ)) * X 0 ^ (j : ℕ) =
      C (coeffForm G (Fin.rev j)) * X 0 ^ (j : ℕ) * X 1 ^ (d - (j : ℕ))
    ring
  have hmem : ∑ j : Fin (d + 1), coeffForm G (Fin.rev j) •
      TauCeti.binaryFormMonomialBasis K d j =
      actMatrix G ((d4A2 K : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
    apply Subtype.ext
    rw [Submodule.coe_sum, hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, TauCeti.coe_binaryFormMonomialBasis, smul_eq_C_mul, mul_assoc]
  rw [← hmem, coeffForm_def, map_sum]
  simp [Finsupp.single_apply]

private lemma coeffForm_actMatrix_d4A3 {K : Type*} [Field K] {d : ℕ}
    (G : homogeneousSubmodule (Fin 2) K d) (k : Fin (d + 1)) :
    coeffForm (actMatrix G ((d4A3 K : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) k =
      (-1 : K) ^ (d - (k : ℕ)) * coeffForm G k := by
  have hsum : (actMatrix G ((d4A3 K : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) :
      MvPolynomial (Fin 2) K) =
      ∑ j : Fin (d + 1), C ((-1 : K) ^ (d - (j : ℕ)) * coeffForm G j) *
        X 0 ^ (j : ℕ) * X 1 ^ (d - j) := by
    rw [coe_actMatrix]
    conv_lhs => rw [form_eq_sum_monomial G]
    simp only [map_sum, map_mul, map_pow, linearSubst_X, algHom_C, coe_d4A3]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, C_1, one_mul, C_0, zero_mul, add_zero, zero_add]
    change C (coeffForm G j) * X 0 ^ (j : ℕ) * (C (-1 : K) * X 1) ^ (d - (j : ℕ)) =
      C (-1 : K) ^ (d - (j : ℕ)) * C (coeffForm G j) * X 0 ^ (j : ℕ) * X 1 ^ (d - (j : ℕ))
    rw [mul_pow, ← C_pow]
    ring
  have hmem : ∑ j : Fin (d + 1), ((-1 : K) ^ (d - (j : ℕ)) * coeffForm G j) •
      TauCeti.binaryFormMonomialBasis K d j =
      actMatrix G ((d4A3 K : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
    apply Subtype.ext
    rw [Submodule.coe_sum, hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, TauCeti.coe_binaryFormMonomialBasis, smul_eq_C_mul, mul_assoc]
  rw [← hmem, coeffForm_def, map_sum]
  simp [Finsupp.single_apply]

/-- Equation `(1.2)` of Fouvry--Koymans: for $G \in \mathrm{Bin}(d, K)$ ($\mathrm{char}\ K = 0$),
$\mathbf{D}_4 \subseteq \mathrm{Aut}(G, K)$ if and only if $a_k = 0$ for all odd $k$ and
$a_k = a_{d - k}$ for all $0 \le k \le d$. -/
theorem dihedralD4_le_autGroup_iff {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (G : homogeneousSubmodule (Fin 2) K d) :
    dihedralD4 K ≤ autGroup G ↔
      (∀ k : Fin (d + 1), Odd (k : ℕ) → coeffForm G k = 0) ∧
      (∀ k : Fin (d + 1), coeffForm G k = coeffForm G (Fin.rev k)) := by
  have hgen : dihedralD4 K ≤ autGroup G ↔
      d4A3 K ∈ autGroup G ∧ d4A2 K ∈ autGroup G := by
    constructor
    · intro hle
      exact ⟨hle (d4A3_mem_dihedralD4 K), hle (d4A2_mem_dihedralD4 K)⟩
    · rintro ⟨hA3, hA2⟩
      rw [dihedralD4, Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [← d4A3_mul_d4A2]
        exact (autGroup G).mul_mem hA3 hA2
      · exact hA2
  rw [hgen]
  simp only [mem_autGroup_iff]
  have hA2_iff :
      actMatrix G ((d4A2 K : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = G ↔
        ∀ k : Fin (d + 1), coeffForm G k = coeffForm G (Fin.rev k) := by
    constructor
    · intro h k
      have hk := congrArg (fun H ↦ coeffForm H k) h
      rw [coeffForm_actMatrix_d4A2] at hk
      exact hk.symm
    · intro h
      apply ext_coeffForm
      intro k
      rw [coeffForm_actMatrix_d4A2]
      exact (h k).symm
  rw [hA2_iff]
  constructor
  · rintro ⟨hA3, hA2⟩
    refine ⟨fun k hk ↦ ?_, hA2⟩
    have hdk : (d - (k : ℕ)) % 2 = 0 ∨ (d - (k : ℕ)) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hdk with heven | hodd
    · have hk3 := congrArg (fun H ↦ coeffForm H (Fin.rev k)) hA3
      rw [coeffForm_actMatrix_d4A3] at hk3
      have hj : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.2
      have hsub : d - (Fin.rev k : ℕ) = k := by
        rw [Fin.val_rev]
        omega
      rw [hsub, hk.neg_one_pow, neg_one_mul, ← hA2 k] at hk3
      have h2 : (2 : K) * coeffForm G k = 0 := by linear_combination -hk3
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · have hk3 := congrArg (fun H ↦ coeffForm H k) hA3
      rw [coeffForm_actMatrix_d4A3, Nat.odd_iff.mpr hodd |>.neg_one_pow, neg_one_mul] at hk3
      have h2 : (2 : K) * coeffForm G k = 0 := by linear_combination -hk3
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro ⟨hodd, hA2⟩
    refine ⟨?_, hA2⟩
    apply ext_coeffForm
    intro k
    rw [coeffForm_actMatrix_d4A3]
    rcases Nat.even_or_odd (k : ℕ) with hk_even | hk_odd
    · rcases Nat.even_or_odd (d - (k : ℕ)) with hdk_even | hdk_odd
      · rw [hdk_even.neg_one_pow, one_mul]
      · have hk0 : coeffForm G k = 0 := by
          rw [hA2 k]
          apply hodd (Fin.rev k)
          have hj : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.2
          rwa [Fin.val_rev, show d + 1 - ((k : ℕ) + 1) = d - (k : ℕ) by omega]
        simp [hk0]
    · simp [hodd k hk_odd]

/-- If $G \neq 0$ and $\mathbf{D}_4 \subseteq \mathrm{Aut}(G, K)$ ($\mathrm{char}\ K = 0$), then
the degree $d$ of $G$ is even. -/
theorem even_of_dihedralD4_le_autGroup {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {G : homogeneousSubmodule (Fin 2) K d} (hG : G ≠ 0) (hle : dihedralD4 K ≤ autGroup G) :
    Even d := by
  obtain ⟨hodd, hsym⟩ := (dihedralD4_le_autGroup_iff G).mp hle
  by_contra hnd
  rw [Nat.not_even_iff_odd] at hnd
  apply hG
  apply ext_coeffForm
  intro k
  rw [coeffForm_zero]
  rcases Nat.even_or_odd (k : ℕ) with hk | hk
  · rw [hsym k]
    apply hodd (Fin.rev k)
    have hj : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.2
    rw [Fin.val_rev, show d + 1 - ((k : ℕ) + 1) = d - (k : ℕ) by omega]
    exact Nat.Odd.sub_even hj hnd hk
  · exact hodd k hk

/-- If $d \ge 3$, $G \neq 0$, and $\mathbf{D}_4 \subseteq \mathrm{Aut}(G, K)$
($\mathrm{char}\ K = 0$), then $d \ge 4$. -/
theorem four_le_of_dihedralD4_le_autGroup {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : 3 ≤ d) {G : homogeneousSubmodule (Fin 2) K d} (hG : G ≠ 0)
    (hle : dihedralD4 K ≤ autGroup G) : 4 ≤ d := by
  obtain ⟨m, rfl⟩ := even_of_dihedralD4_le_autGroup hG hle
  omega

private lemma sq_eq_one_of_pow_eq_one_rat {r : ℚ} {d : ℕ} (hd : 1 ≤ d) (hr : r ^ d = 1) :
    r ^ 2 = 1 := by
  have hnum : r.num.natAbs ^ d = r.den ^ d := by
    have hq : ((r.num ^ d : ℤ) : ℚ) = ((r.den ^ d : ℕ) : ℚ) := by
      have hmul : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
      calc ((r.num ^ d : ℤ) : ℚ) = (r.num : ℚ) ^ d := by push_cast; rfl
        _ = (r * r.den) ^ d := by rw [hmul]
        _ = r ^ d * (r.den : ℚ) ^ d := mul_pow _ _ _
        _ = ((r.den ^ d : ℕ) : ℚ) := by rw [hr, one_mul]; push_cast; rfl
    have hz : r.num ^ d = (r.den ^ d : ℕ) := Int.cast_injective hq
    simpa [Int.natAbs_pow] using congrArg Int.natAbs hz
  have hden_pow : r.den ^ d = 1 := by
    have hcop : Nat.Coprime (r.den ^ d) (r.num.natAbs ^ d) := r.reduced.symm.pow d d
    rw [hnum] at hcop
    exact (Nat.coprime_self (r.den ^ d)).mp hcop
  have hden1 : r.den = 1 :=
    (Nat.pow_eq_one.mp hden_pow).resolve_right (by omega)
  have habs1 : r.num.natAbs = 1 :=
    (Nat.pow_eq_one.mp (hnum.trans (by simp [hden1]))).resolve_right (by omega)
  rcases Int.natAbs_eq_iff.mp habs1 with h | h <;>
    · have hr' : r = r.num / r.den := (Rat.num_div_den r).symm
      rw [hr', h, hden1]
      norm_num

private lemma two_mul_rat_sq_ne_three (b : ℚ) : (2 * b) ^ 2 ≠ 3 := by
  intro h3
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hv := congrArg (padicValRat 3) h3
  simp only [padicValRat.pow] at hv
  have h31 : padicValRat 3 (3 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 3) (by decide : 1 < 3)
  omega

private lemma det_sq_eq_one_of_pow_eq_one {M : Matrix (Fin 2) (Fin 2) ℚ} {N : ℕ}
    (hN : 0 < N) (hpow : M ^ N = 1) : M.det = 1 ∨ M.det = -1 := by
  have hdet : M.det ^ N = 1 := by
    rw [← Matrix.det_pow, hpow, Matrix.det_one]
  exact sq_eq_one_iff.mp (sq_eq_one_of_pow_eq_one_rat hN hdet)

private lemma trace_eq_zero_of_pow_eq_one_of_det_eq_neg_one {M : Matrix (Fin 2) (Fin 2) ℚ}
    {N : ℕ} (hN : 0 < N) (hpow : M ^ N = 1) (hdet : M.det = -1) : M.trace = 0 := by
  let φ := algebraMap ℚ ℂ
  let Mℂ : Matrix (Fin 2) (Fin 2) ℂ := M.map φ
  let t : ℂ := φ M.trace
  let p : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X - (1 : Polynomial ℂ)
  have hdeg : p.natDegree = 2 := by
    have hq : p = Polynomial.C (1 : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (-t) * Polynomial.X + Polynomial.C (-1) := by
      simp [p, sub_eq_add_neg]
    rw [hq]
    exact Polynomial.natDegree_quadratic (by norm_num : (1 : ℂ) ≠ 0)
  have hcard : p.roots.card = 2 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p) |>.symm, hdeg]
  obtain ⟨μ, hμroot⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.roots.card)
  have hμ : μ ^ 2 - t * μ - 1 = 0 := by
    have hne0 : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
    have hev := (Polynomial.mem_roots hne0).1 hμroot
    simpa [p] using hev
  have hdet0 : (Mℂ - μ • 1).det = 0 := by
    rw [Matrix.det_fin_two]
    have htr : Mℂ 0 0 + Mℂ 1 1 = t := by
      simp [Mℂ, t, Matrix.trace]
    have hdt : Mℂ 0 0 * Mℂ 1 1 - Mℂ 0 1 * Mℂ 1 0 = -1 := by
      have h := congrArg φ hdet
      simpa [Mℂ, Matrix.det_fin_two] using h
    have hcalc : (Mℂ 0 0 - μ) * (Mℂ 1 1 - μ) - Mℂ 0 1 * Mℂ 1 0 =
        μ ^ 2 - (Mℂ 0 0 + Mℂ 1 1) * μ + (Mℂ 0 0 * Mℂ 1 1 - Mℂ 0 1 * Mℂ 1 0) := by ring
    have h01' : ((0 : Fin 2) = 1) = False := by decide
    have h10' : ((1 : Fin 2) = 0) = False := by decide
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      h01', h10', ite_true, ite_false, mul_one, mul_zero, sub_zero]
    rw [hcalc, htr, hdt]
    linear_combination hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hMv : Mℂ *ᵥ v = μ • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hv
    exact sub_eq_zero.mp hv
  have hMkv : ∀ k : ℕ, Mℂ ^ k *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hMv, smul_smul, ← pow_succ]
  have hMN : Mℂ ^ N = 1 := by
    simp only [Mℂ, ← Matrix.map_pow, hpow, Matrix.map_one, map_zero, map_one]
  have hvN : (1 : ℂ) • v = μ ^ N • v := by
    simpa [hMN] using hMkv N
  have hμN : μ ^ N = 1 := by
    by_contra hne
    have : (1 - μ ^ N) • v = 0 := by
      rw [sub_smul, hvN, sub_self]
    rcases smul_eq_zero.mp this with h0 | h0
    · exact hne (sub_eq_zero.mp h0).symm
    · exact hv0 h0
  have hnorm1 : ‖μ‖ = 1 := by
    have hn : ‖μ‖ ^ N = 1 := by
      rw [← norm_pow, hμN, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) hN.ne').mp hn
  have hμ_ne : μ ≠ 0 := by
    intro h0
    simp [h0] at hnorm1
  have hnsq : μ * star μ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1,
      one_pow, Complex.ofReal_one]
  have hinv : μ⁻¹ = star μ := inv_eq_of_mul_eq_one_right hnsq
  have ht_eq : t = μ - star μ := by
    rw [← hinv]
    have h1 : μ * (μ - μ⁻¹) = μ * t := by
      rw [mul_sub, mul_inv_cancel₀ hμ_ne]
      linear_combination hμ
    exact (mul_left_cancel₀ hμ_ne h1).symm
  have hre : Complex.re t = 0 := by
    rw [ht_eq]
    simp
  simpa [t, φ] using hre

private lemma linIndep_two_vec {u v : Fin 2 → ℂ} (huv : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    (∀ w : Fin 2 → ℂ, ∃ α β : ℂ, w = α • u + β • v) ∧
    (∀ α β : ℂ, α • u + β • v = 0 → α = 0 ∧ β = 0) := by
  let Δ := u 0 * v 1 - u 1 * v 0
  refine ⟨fun w ↦ ⟨(w 0 * v 1 - w 1 * v 0) / Δ, (u 0 * w 1 - u 1 * w 0) / Δ, ?_⟩,
    fun α β h ↦ ?_⟩
  · ext i
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;>
      field_simp [Δ] <;> ring
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hα : Δ * α = 0 := by
      calc Δ * α = v 1 * (α * u 0 + β * v 0) - v 0 * (α * u 1 + β * v 1) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hβ : Δ * β = 0 := by
      calc Δ * β = u 0 * (α * u 1 + β * v 1) - u 1 * (α * u 0 + β * v 0) := by ring
        _ = 0 := by rw [h0, h1]; ring
    exact ⟨(mul_eq_zero.mp hα).resolve_left huv, (mul_eq_zero.mp hβ).resolve_left huv⟩

private lemma pow_two_mul_factorial_eq_one_of_mem_autGroup {d : ℕ} (hd : 3 ≤ d)
    {G : homogeneousSubmodule (Fin 2) ℚ d} (hG : NonzeroDiscriminant G)
    {h : GL (Fin 2) ℚ} (hh : h ∈ autGroup G) :
    h ^ (2 * d.factorial) = 1 := by
  classical
  let φ := algebraMap ℚ ℂ
  let Gℂ : MvPolynomial (Fin 2) ℂ := (G : MvPolynomial (Fin 2) ℚ).map φ
  let M : Matrix (Fin 2) (Fin 2) ℂ := (h : Matrix (Fin 2) (Fin 2) ℚ).map φ
  let Minv : Matrix (Fin 2) (Fin 2) ℂ :=
    ((h⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).map φ
  have hMinvM : Minv * M = 1 := by
    simp only [M, Minv, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one, map_zero, map_one]
  have hsubstMinv : linearSubst Minv Gℂ = Gℂ := by
    have hhinv : h⁻¹ ∈ autGroup G := (autGroup G).inv_mem hh
    have h1 := congrArg (fun H : homogeneousSubmodule (Fin 2) ℚ d ↦
      (H : MvPolynomial (Fin 2) ℚ).map φ) hhinv
    rwa [coe_actMatrix, map_linearSubst] at h1
  have hsq : ∀ a b : ℂ, (a, b) ≠ (0, 0) → ¬ (C a * X 0 + C b * X 1) ^ 2 ∣ Gℂ :=
    fun a b hab ↦ hG.not_sq_dvd_map a b hab
  have hroots : Multiset.card (aeval ![Polynomial.X, (1 : Polynomial ℂ)] Gℂ :
      Polynomial ℂ).roots =
      (aeval ![Polynomial.X, (1 : Polynomial ℂ)] Gℂ : Polynomial ℂ).natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
  obtain ⟨c₀, hc₀, T, hTcard, hTpair, _, hGℂ⟩ :=
    (G.2.map φ).exists_linear_factors hroots hsq
  let orth (ℓ : ℂ × ℂ) : Fin 2 → ℂ := ![-ℓ.2, ℓ.1]
  have horth_ne : ∀ ℓ ∈ T, orth ℓ ≠ 0 := by
    intro ℓ hℓ h0
    have h1 : 1 < T.card := by omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp h1
    rcases eq_or_ne ℓ a with rfl | hℓa
    · have hpair := hTpair ha hb hab
      have hℓ1 : ℓ.1 = 0 := congrFun h0 1
      have hℓ2 : ℓ.2 = 0 := neg_eq_zero.mp (congrFun h0 0)
      simp [hℓ1, hℓ2] at hpair
    · have hpair := hTpair hℓ ha hℓa
      have hℓ1 : ℓ.1 = 0 := congrFun h0 1
      have hℓ2 : ℓ.2 = 0 := neg_eq_zero.mp (congrFun h0 0)
      simp [hℓ1, hℓ2] at hpair
  have heval_orth : ∀ ℓ ∈ T, eval (orth ℓ) Gℂ = 0 := by
    intro ℓ hℓ
    dsimp only [Gℂ]
    rw [hGℂ, eval_mul, eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hℓ ?_)
    simp [orth]
    ring
  have hexists_orth_of_eval : ∀ v : Fin 2 → ℂ, v ≠ 0 → eval v Gℂ = 0 →
      ∃ ℓ ∈ T, ∃ c : ℂ, c ≠ 0 ∧ v = c • orth ℓ := by
    intro v hv0 hev
    dsimp only [Gℂ] at hev
    rw [hGℂ, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hev
    rcases hev with rfl | ⟨ℓ, hℓ, hlin⟩
    · exact absurd rfl hc₀
    · simp only [eval_add, eval_mul, eval_C, eval_X, Fin.isValue] at hlin
      refine ⟨ℓ, hℓ, ?_⟩
      by_cases h2 : ℓ.2 = 0
      · have h1 : ℓ.1 ≠ 0 := by
          intro h1
          apply horth_ne ℓ hℓ
          ext i
          fin_cases i <;> simp [orth, h1, h2]
        have hv0' : v 0 = 0 := by
          have : ℓ.1 * v 0 = 0 := by simpa [h2] using hlin
          exact (mul_eq_zero.mp this).resolve_left h1
        have hv1' : v 1 ≠ 0 := fun hv1 ↦ hv0 (by ext i; fin_cases i <;> simp [hv0', hv1])
        refine ⟨v 1 / ℓ.1, div_ne_zero hv1' h1, ?_⟩
        ext i
        fin_cases i <;> simp [orth, h2, hv0', div_mul_cancel₀ _ h1]
      · refine ⟨-(v 0 / ℓ.2), neg_ne_zero.mpr (div_ne_zero (fun hv0' ↦ ?_) h2), ?_⟩
        · have hv1' : v 1 = 0 := by
            have : ℓ.2 * v 1 = 0 := by simpa [hv0'] using hlin
            exact (mul_eq_zero.mp this).resolve_left h2
          exact hv0 (by ext i; fin_cases i <;> simp [hv0', hv1'])
        · ext i
          fin_cases i
          · simp [orth, div_mul_cancel₀ _ h2]
          · have hsolve : v 1 = -(v 0 / ℓ.2) * ℓ.1 := by
              field_simp [h2]
              linear_combination hlin
            simp [orth, hsolve]
  have hM_map : ∀ ℓ ∈ T, ∃ ℓ' ∈ T, ∃ c : ℂ, c ≠ 0 ∧ M *ᵥ orth ℓ = c • orth ℓ' := by
    intro ℓ hℓ
    refine hexists_orth_of_eval (M *ᵥ orth ℓ) ?_ ?_
    · intro h0
      apply horth_ne ℓ hℓ
      calc orth ℓ = 1 *ᵥ orth ℓ := (one_mulVec _).symm
        _ = (Minv * M) *ᵥ orth ℓ := by rw [hMinvM]
        _ = Minv *ᵥ (M *ᵥ orth ℓ) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, mulVec_zero]
    · calc eval (M *ᵥ orth ℓ) Gℂ
          = eval (M *ᵥ orth ℓ) (linearSubst Minv Gℂ) := by rw [hsubstMinv]
        _ = eval (Minv *ᵥ (M *ᵥ orth ℓ)) Gℂ := by rw [eval_linearSubst]
        _ = eval (orth ℓ) Gℂ := by rw [mulVec_mulVec, hMinvM, one_mulVec]
        _ = 0 := heval_orth ℓ hℓ
  choose f hfT cf hcf hMf using fun ℓ : T ↦ hM_map ℓ.1 ℓ.2
  let fT : T → T := fun ℓ ↦ ⟨f ℓ, hfT ℓ⟩
  have hfT_inj : Function.Injective fT := by
    intro ℓ₁ ℓ₂ heq
    have hf_eq : f ℓ₁ = f ℓ₂ := congrArg Subtype.val heq
    have h1 := hMf ℓ₁
    have h2 := hMf ℓ₂
    rw [hf_eq] at h1
    have hzero : Minv *ᵥ (cf ℓ₂ • (M *ᵥ orth ℓ₁.1) - cf ℓ₁ • (M *ᵥ orth ℓ₂.1)) = 0 := by
      rw [h1, h2, smul_smul, smul_smul, mul_comm (cf ℓ₂) (cf ℓ₁), sub_self, mulVec_zero]
    have hlin : cf ℓ₂ • orth ℓ₁.1 = cf ℓ₁ • orth ℓ₂.1 := by
      have h3 : cf ℓ₂ • orth ℓ₁.1 - cf ℓ₁ • orth ℓ₂.1 = 0 := by
        simpa [mulVec_sub, mulVec_smul, mulVec_mulVec, hMinvM, one_mulVec] using hzero
      exact sub_eq_zero.mp h3
    by_contra hne
    have hpair := hTpair ℓ₁.2 ℓ₂.2 (Subtype.coe_injective.ne hne)
    have h0' := congrFun hlin 0
    have h1' := congrFun hlin 1
    simp only [orth, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one] at h0' h1'
    have hmul0 : cf ℓ₁ * ((ℓ₁ : ℂ × ℂ).1 * (ℓ₂ : ℂ × ℂ).2 -
        (ℓ₁ : ℂ × ℂ).2 * (ℓ₂ : ℂ × ℂ).1) = 0 := by
      linear_combination (ℓ₁ : ℂ × ℂ).1 * h0' + (ℓ₁ : ℂ × ℂ).2 * h1'
    exact hpair ((mul_eq_zero.mp hmul0).resolve_left (hcf ℓ₁))
  let π : Equiv.Perm T :=
    Equiv.ofBijective fT ((Fintype.bijective_iff_injective_and_card fT).mpr ⟨hfT_inj, rfl⟩)
  have hpow_orbit : ∀ (k : ℕ) (ℓ : T),
      ∃ μ : ℂ, M ^ k *ᵥ orth ℓ.1 = μ • orth ((π ^ k) ℓ).1 := by
    intro k
    induction k with
    | zero =>
      intro ℓ
      exact ⟨1, by simp⟩
    | succ k ih =>
      intro ℓ
      obtain ⟨μ, hμ⟩ := ih ℓ
      refine ⟨μ * cf ((π ^ k) ℓ), ?_⟩
      have hpi : ((π ^ (k + 1)) ℓ : ℂ × ℂ) = f ((π ^ k) ℓ) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
      rw [pow_succ', ← mulVec_mulVec, hμ, mulVec_smul, hMf ((π ^ k) ℓ), smul_smul, hpi]
  have hπd : π ^ d.factorial = 1 := by
    have hdvd : orderOf π ∣ d.factorial := by
      have h1 := orderOf_dvd_card (x := π)
      simpa [Fintype.card_perm, Fintype.card_coe, hTcard] using h1
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  have hdiag : ∀ ℓ : T, ∃ μ : ℂ, M ^ d.factorial *ᵥ orth ℓ.1 = μ • orth ℓ.1 := by
    intro ℓ
    obtain ⟨μ, hμ⟩ := hpow_orbit d.factorial ℓ
    rw [hπd, Equiv.Perm.one_apply] at hμ
    exact ⟨μ, hμ⟩
  choose μ hμ using hdiag
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < T.card)
  let la : T := ⟨a, ha⟩
  let lb : T := ⟨b, hb⟩
  let lc : T := ⟨c, hc⟩
  have horth_det : ∀ x y : T, x ≠ y →
      orth x.1 0 * orth y.1 1 - orth x.1 1 * orth y.1 0 ≠ 0 := by
    intro x y hxy h0
    have hp := hTpair x.2 y.2 (Subtype.coe_injective.ne hxy)
    dsimp [orth] at h0
    exact hp (by linear_combination h0)
  have hlab : la ≠ lb := fun h ↦ hab (congrArg Subtype.val h)
  have hlbc : lb ≠ lc := fun h ↦ hbc (congrArg Subtype.val h)
  have hlac : la ≠ lc := fun h ↦ hac (congrArg Subtype.val h)
  obtain ⟨hspan_ab, hindep_ab⟩ := linIndep_two_vec (horth_det la lb hlab)
  obtain ⟨α, β, hlc_eq⟩ := hspan_ab (orth lc.1)
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hlc_eq
    have hdet0 : orth lb.1 0 * orth lc.1 1 - orth lb.1 1 * orth lc.1 0 = 0 := by
      rw [hlc_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    exact horth_det lb lc hlbc hdet0
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hlc_eq
    have hdet0 : orth la.1 0 * orth lc.1 1 - orth la.1 1 * orth lc.1 0 = 0 := by
      rw [hlc_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    exact horth_det la lc hlac hdet0
  have hcomb : (α * (μ lc - μ la)) • orth la.1 + (β * (μ lc - μ lb)) • orth lb.1 = 0 := by
    have hleft : M ^ d.factorial *ᵥ orth lc.1 = μ lc • (α • orth la.1 + β • orth lb.1) := by
      rw [hμ lc, hlc_eq]
    have hright : M ^ d.factorial *ᵥ orth lc.1 =
        (α * μ la) • orth la.1 + (β * μ lb) • orth lb.1 := by
      rw [hlc_eq, mulVec_add, mulVec_smul, mulVec_smul, hμ la, hμ lb, smul_smul, smul_smul]
    have hsub := sub_eq_zero.mpr (hleft.symm.trans hright)
    convert hsub using 1
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hca, hcb⟩ := hindep_ab _ _ hcomb
  have hμa : μ lc = μ la := sub_eq_zero.mp ((mul_eq_zero.mp hca).resolve_left hα0)
  have hμb : μ lc = μ lb := sub_eq_zero.mp ((mul_eq_zero.mp hcb).resolve_left hβ0)
  have hscalar_vec : ∀ w : Fin 2 → ℂ, M ^ d.factorial *ᵥ w = μ lc • w := by
    intro w
    obtain ⟨u₁, u₂, rfl⟩ := hspan_ab w
    rw [mulVec_add, mulVec_smul, mulVec_smul, hμ la, hμ lb, ← hμa, ← hμb]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hMd_eq : M ^ d.factorial = μ lc • 1 := by
    ext i j
    have hj := congrFun (hscalar_vec (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at hj
    by_cases hij : i = j
    · subst hij
      simpa using hj
    · simp [hij, hj]
  let r : ℚ := ((h ^ d.factorial : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0
  have hhd_eq : ((h ^ d.factorial : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = r • 1 := by
    have hmap : (((h ^ d.factorial : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ)).map φ = μ lc • 1 := by
      simpa [M, Units.val_pow_eq_pow_val, Matrix.map_pow] using hMd_eq
    have h00 : φ r = μ lc := by
      simpa [r] using congrFun (congrFun hmap 0) 0
    have h01 : (((h ^ d.factorial : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) 0 1 = 0 := by
      apply φ.injective
      simpa using congrFun (congrFun hmap 0) 1
    have h10 : (((h ^ d.factorial : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) 1 0 = 0 := by
      apply φ.injective
      simpa using congrFun (congrFun hmap 1) 0
    have h11 : (((h ^ d.factorial : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) 1 1 = r := by
      apply φ.injective
      rw [h00]
      simpa using congrFun (congrFun hmap 1) 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [r, h01, h10, h11]
  have hr_pow : r ^ d = 1 := by
    have hmem : h ^ d.factorial ∈ autGroup G := (autGroup G).pow_mem hh d.factorial
    rw [mem_autGroup_iff, hhd_eq, actMatrix_smul_matrix, actMatrix_one] at hmem
    have hsub : (r ^ d - 1) • G = 0 := by
      rw [sub_smul, hmem, one_smul, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hG.ne_zero
  have hr2 : r ^ 2 = 1 := sq_eq_one_of_pow_eq_one_rat (by omega) hr_pow
  ext i j
  rw [show 2 * d.factorial = d.factorial * 2 by ring, pow_mul, Units.val_pow_eq_pow_val,
    hhd_eq, smul_pow, one_pow, hr2, one_smul, Units.val_one]

private lemma mem_dihedralD4_of_det_eq_one {d : ℕ} (hd : 3 ≤ d)
    {G : homogeneousSubmodule (Fin 2) ℚ d} (hG : NonzeroDiscriminant G)
    (hle : dihedralD4 ℚ ≤ autGroup G) {h : GL (Fin 2) ℚ} (hh : h ∈ autGroup G)
    (hdet1 : ((h : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = 1) :
    h ∈ dihedralD4 ℚ := by
  have hN : 0 < 2 * d.factorial := Nat.mul_pos two_pos (Nat.factorial_pos d)
  let M : Matrix (Fin 2) (Fin 2) ℚ := h
  let a : ℚ := M 0 0
  let b : ℚ := M 0 1
  let c : ℚ := M 1 0
  let d' : ℚ := M 1 1
  have hA3_det : ((d4A3 ℚ * h : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = -1 := by
    rw [Units.val_mul, Matrix.det_mul, hdet1]
    simp [Matrix.det_fin_two]
  have hA3_pow :
      ((d4A3 ℚ * h : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) ^ (2 * d.factorial) = 1 := by
    simpa using congrArg Units.val
      (pow_two_mul_factorial_eq_one_of_mem_autGroup hd hG
        ((autGroup G).mul_mem (hle (d4A3_mem_dihedralD4 ℚ)) hh))
  have hA3_tr := trace_eq_zero_of_pow_eq_one_of_det_eq_neg_one hN hA3_pow hA3_det
  have hda : d' = a := by
    have htr : a - d' = 0 := by
      have h0 := hA3_tr
      simp only [Units.val_mul, coe_d4A3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.mul_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        cons_val_fin_one] at h0
      change a - d' = 0
      linarith
    exact sub_eq_zero.mp htr |>.symm
  have hA2_det : ((d4A2 ℚ * h : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = -1 := by
    rw [Units.val_mul, Matrix.det_mul, hdet1]
    simp [Matrix.det_fin_two]
  have hA2_pow :
      ((d4A2 ℚ * h : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) ^ (2 * d.factorial) = 1 := by
    simpa using congrArg Units.val
      (pow_two_mul_factorial_eq_one_of_mem_autGroup hd hG
        ((autGroup G).mul_mem (hle (d4A2_mem_dihedralD4 ℚ)) hh))
  have hA2_tr := trace_eq_zero_of_pow_eq_one_of_det_eq_neg_one hN hA2_pow hA2_det
  have hcb : c = -b := by
    have htr : c + b = 0 := by
      have h0 := hA2_tr
      simp only [Units.val_mul, coe_d4A2, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.mul_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        cons_val_fin_one] at h0
      change c + b = 0
      linarith
    exact eq_neg_of_add_eq_zero_left htr
  have hab1 : a ^ 2 + b ^ 2 = 1 := by
    have hd_eq : a * d' - b * c = 1 := by
      simpa [M, a, b, c, d', Matrix.det_fin_two] using hdet1
    rw [hda, hcb] at hd_eq
    linear_combination hd_eq
  let Mℂ : Matrix (Fin 2) (Fin 2) ℂ := M.map (algebraMap ℚ ℂ)
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hMz : Mℂ *ᵥ ![1, Complex.I] = z • ![1, Complex.I] := by
    ext i
    have h01 : Mℂ 0 0 = a := by simp [Mℂ, a]
    have h02 : Mℂ 0 1 = b := by simp [Mℂ, b]
    have h10 : Mℂ 1 0 = -b := by simp [Mℂ, hcb, c]
    have h11 : Mℂ 1 1 = a := by simp [Mℂ, hda, d']
    fin_cases i <;> apply Complex.ext <;>
      simp [z, mulVec, dotProduct, Fin.sum_univ_two, h01, h02, h10, h11]
  have hMsz : Mℂ *ᵥ ![1, -Complex.I] = star z • ![1, -Complex.I] := by
    ext i
    have h01 : Mℂ 0 0 = a := by simp [Mℂ, a]
    have h02 : Mℂ 0 1 = b := by simp [Mℂ, b]
    have h10 : Mℂ 1 0 = -b := by simp [Mℂ, hcb, c]
    have h11 : Mℂ 1 1 = a := by simp [Mℂ, hda, d']
    fin_cases i <;> apply Complex.ext <;>
      simp [z, mulVec, dotProduct, Fin.sum_univ_two, h01, h02, h10, h11]
  have hMN : Mℂ ^ (2 * d.factorial) = 1 := by
    have hpow : M ^ (2 * d.factorial) = 1 := by
      simpa [M] using congrArg Units.val (pow_two_mul_factorial_eq_one_of_mem_autGroup hd hG hh)
    simp only [Mℂ, ← Matrix.map_pow, hpow, Matrix.map_one, map_zero, map_one]
  have hzN : z ^ (2 * d.factorial) = 1 := by
    have hpowv : ∀ k : ℕ, Mℂ ^ k *ᵥ ![1, Complex.I] = z ^ k • ![1, Complex.I] := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hMz, smul_smul, ← pow_succ]
    have hv := hpowv (2 * d.factorial)
    rw [hMN, one_mulVec] at hv
    have h0 := congrFun hv 0
    simpa using h0.symm
  have hszN : (star z) ^ (2 * d.factorial) = 1 := by
    have hpowv : ∀ k : ℕ, Mℂ ^ k *ᵥ ![1, -Complex.I] = (star z) ^ k • ![1, -Complex.I] := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hMsz, smul_smul, ← pow_succ]
    have hv := hpowv (2 * d.factorial)
    rw [hMN, one_mulVec] at hv
    have h0 := congrFun hv 0
    simpa using h0.symm
  have hint_sum : IsIntegral ℤ (((2 * a : ℚ) : ℂ)) := by
    have heq : (((2 * a : ℚ) : ℂ)) = z + star z := by
      simp [z]
      ring
    rw [heq]
    have hint_z : IsIntegral ℤ z :=
      ⟨Polynomial.X ^ (2 * d.factorial) - 1,
        Polynomial.monic_X_pow_sub_C 1 hN.ne',
        by simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_one, hzN, sub_self]⟩
    have hint_sz : IsIntegral ℤ (star z) :=
      ⟨Polynomial.X ^ (2 * d.factorial) - 1,
        Polynomial.monic_X_pow_sub_C 1 hN.ne',
        by simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_one, hszN, sub_self]⟩
    exact hint_z.add hint_sz
  have hint_rat : IsIntegral ℤ (2 * a) :=
    isIntegral_algebraMap_iff.mp hint_sum
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
  have hk_sq : k ^ 2 ≤ 4 := by
    have hq : ((k ^ 2 : ℤ) : ℚ) ≤ (4 : ℤ) := by
      have hk' : (k : ℚ) = 2 * a := hk
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      push_cast
      rw [hk']
      linarith
    exact Int.cast_le.mp hq
  have hk_le : -2 ≤ k ∧ k ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain rfl | rfl | rfl | rfl | rfl :
      k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · have ha' : 2 * a = -2 := by simpa using hk.symm
    have ha1 : a = -1 := by linarith
    have hb0 : b = 0 := sq_eq_zero_iff.mp (by rw [ha1] at hab1; linarith)
    have heq : h = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, a, b, c, d', ha1, hb0, hda, hcb]
    rw [heq]
    exact neg_one_mem_dihedralD4 ℚ
  · exfalso
    apply two_mul_rat_sq_ne_three b
    have ha' : 2 * a = -1 := by simpa using hk.symm
    linear_combination 4 * hab1 - (2 * a - 1) * ha'
  · have ha' : 2 * a = 0 := by simpa using hk.symm
    have ha0 : a = 0 := by linarith
    have hb_sq : b ^ 2 = 1 := by rw [ha0] at hab1; linarith
    rcases sq_eq_one_iff.mp hb_sq with hb1 | hb1
    · have heq : h = d4A1 ℚ := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, a, b, c, d', ha0, hb1, hda, hcb]
      rw [heq]
      exact d4A1_mem_dihedralD4 ℚ
    · have heq : h = -d4A1 ℚ := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, a, b, c, d', ha0, hb1, hda, hcb]
      rw [heq]
      exact (neg_mem_dihedralD4_iff ℚ _).mpr (d4A1_mem_dihedralD4 ℚ)
  · exfalso
    apply two_mul_rat_sq_ne_three b
    have ha' : 2 * a = 1 := by simpa using hk.symm
    linear_combination 4 * hab1 - (2 * a + 1) * ha'
  · have ha' : 2 * a = 2 := by simpa using hk.symm
    have ha1 : a = 1 := by linarith
    have hb0 : b = 0 := sq_eq_zero_iff.mp (by rw [ha1] at hab1; linarith)
    have heq : h = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, a, b, c, d', ha1, hb0, hda, hcb]
    rw [heq]
    exact Subgroup.one_mem _

/-- Rigidity of $\mathbf{D}_4$ (Section 1 of Fouvry--Koymans): if $d \ge 3$,
$G \in \mathrm{Bin}(d, \mathbb{Q})$ has nonzero discriminant, and
$\mathbf{D}_4 \subseteq \mathrm{Aut}(G, \mathbb{Q})$, then $\mathrm{Aut}(G, \mathbb{Q}) =
\mathbf{D}_4$. -/
theorem autGroup_eq_dihedralD4_of_le {d : ℕ} (hd : 3 ≤ d)
    {G : homogeneousSubmodule (Fin 2) ℚ d} (hG : NonzeroDiscriminant G)
    (hle : dihedralD4 ℚ ≤ autGroup G) :
    autGroup G = dihedralD4 ℚ := by
  refine le_antisymm ?_ hle
  intro h hh
  have hN : 0 < 2 * d.factorial := Nat.mul_pos two_pos (Nat.factorial_pos d)
  have hpow : ((h : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) ^ (2 * d.factorial) = 1 := by
    simpa using congrArg Units.val (pow_two_mul_factorial_eq_one_of_mem_autGroup hd hG hh)
  rcases det_sq_eq_one_of_pow_eq_one hN hpow with h1 | hm1
  · exact mem_dihedralD4_of_det_eq_one hd hG hle hh h1
  · have hh' : d4A3 ℚ * h ∈ autGroup G :=
      (autGroup G).mul_mem (hle (d4A3_mem_dihedralD4 ℚ)) hh
    have hdet' : ((d4A3 ℚ * h : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
      rw [Units.val_mul, Matrix.det_mul, hm1]
      simp [Matrix.det_fin_two]
    have hmem' : d4A3 ℚ * h ∈ dihedralD4 ℚ :=
      mem_dihedralD4_of_det_eq_one hd hG hle hh' hdet'
    have hA3sq : d4A3 ℚ * d4A3 ℚ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have heq : h = d4A3 ℚ * (d4A3 ℚ * h) := by
      rw [← mul_assoc, hA3sq, one_mul]
    rw [heq]
    exact (dihedralD4 ℚ).mul_mem (d4A3_mem_dihedralD4 ℚ) hmem'

/-- Stewart--Xiao (2019), Lemma 3.3 (cited in Fouvry--Koymans Section 1):
$\mathrm{Aut}(X^4 + Y^4, \mathbb{Q}) = \mathbf{D}_4$. -/
theorem autGroup_sumPowForm_four :
    autGroup (sumPowForm ℚ 4) = dihedralD4 ℚ := by
  refine autGroup_eq_dihedralD4_of_le (by omega)
    (nonzeroDiscriminant_sumPowForm (K := ℚ) (d := 4) (by omega)) ?_
  rw [dihedralD4_le_autGroup_iff]
  have hsum : (sumPowForm ℚ 4 : MvPolynomial (Fin 2) ℚ) =
      (1 : ℚ) • (X 0 ^ 4 * X 1 ^ 0) + (1 : ℚ) • (X 0 ^ 0 * X 1 ^ 4) := by
    simp [coe_sumPowForm]
  have hcoeff : ∀ k : Fin 5,
      coeffForm (sumPowForm ℚ 4) k = if (k : ℕ) = 0 ∨ (k : ℕ) = 4 then 1 else 0 := by
    intro k
    have hmem : (1 : ℚ) • TauCeti.binaryFormMonomialBasis ℚ 4 0 +
        (1 : ℚ) • TauCeti.binaryFormMonomialBasis ℚ 4 4 = sumPowForm ℚ 4 := by
      apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        TauCeti.coe_binaryFormMonomialBasis, TauCeti.coe_binaryFormMonomialBasis, hsum]
      simp [add_comm]
    rw [← hmem, coeffForm_def, map_add, map_smul, map_smul]
    fin_cases k <;> simp
  constructor
  · intro k hk
    rw [hcoeff k]
    fin_cases k <;> simp_all [Nat.odd_iff]
  · intro k
    rw [hcoeff k, hcoeff (Fin.rev k)]
    fin_cases k <;> simp

end D4Rigidity

end NumberTheory.BinaryFormValueSet
