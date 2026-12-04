/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AbelianHilbertNinety
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicEllipticTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.KottwitzSignProduct
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.LocalHermitianDiscriminant
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedTransferFactor
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stable Conjugacy, Galois-Cocycle Invariants, and $\kappa$-Orbital Sums for Unitary Groups

Over a field $E$ with involutive automorphism $\sigma : E \simeq+* E$ ($\sigma^2 = \mathrm{id}$,
fixed subfield $F = E^\sigma$) and invertible $\sigma$-Hermitian $J \in \mathrm{GL}_n(E)$, this
module develops the unconditional algebraic theory of stable vs. rational conjugacy, Kottwitz–
Rogawski cocycle invariants $\mathrm{inv}(\gamma, \gamma')$, $\kappa$-orbital inversion, global
Kottwitz obstructions, and real unitary realizations under standard Lean axioms:

1. **Unitary group $U_\sigma(J)$ and conjugacy**: defines $U_\sigma(J)$, bridges to
   `rightTwistedAut`, `UnitarySimilitude.U`, and `cmUnitaryGroup`, and proves
   invariance of `charpoly`, `trace`, `det`, and `glWeylDisc`.
2. **Cocycle invariant and torus $H^1$**: defines $a_g = g^{-1}\theta_J(g)$ and
   $H_g = \sigma(g)^{\mathsf{T}} J g$, proves Hermitian-congruence / coboundary criteria,
   $Z_{\mathrm{GL}_n}(\mathrm{diag}(\lambda)) = T(E)$ (Rogawski 1990, Lemma 3.2.1), and
   exact $H^1$-classification bijections into `diagKottwitzKernel`.
3. **$\kappa$-orbital sums and endoscopic pairing**: proves endoscopic Fourier inversion,
   basepoint equivariance, and complementary-block duality for $\kappa_{n_1, n_2}$.
4. **Global product formula and stabilization**: proves Hilbert reciprocity implies
   $\mathrm{obs}(\gamma) = 1$, exact stabilization over $\ker(\mathrm{obs})$, and `kottwitzRescale`.
5. **Realizations and sharpness**: separates stable and rational conjugacy on $\mathrm{diag}(i, -i)$
   vs. $\mathrm{diag}(-i, i)$ in $\mathrm{U}(1, 1)$ vs. $\mathrm{U}(2)$, with four counterexamples.

## References

* R. E. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. **49** (1982),
  785–806; *Stable trace formula: elliptic singular terms*, Math. Ann. **275** (1986), 365–399.
* R. P. Langlands, *Les débuts d'une formule des traces stable*, Publ. Math. Univ. Paris VII
  **13** (1983).
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. **123**, Princeton Univ. Press (1990), Ch. 3.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336** (2011), §§1–3.
-/

public noncomputable section

open PaperLib.AutomorphicForm Complex Matrix NumberField Polynomial
open scoped BigOperators ComplexConjugate MatrixGroups NumberField TensorProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Unitary Group $U_\sigma(J)$, Stable Conjugacy, and Rational Conjugacy -/

section UnitaryGroupAndStableConjugacy

variable {n : ℕ} {R : Type*} [CommRing R]

private def sigmaTransposeGL (σ : R ≃+* R) (g : GL (Fin n) R) : GL (Fin n) R where
  val := (g.val.map σ)ᵀ
  inv := (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]

private lemma sigmaTransposeGL_one (σ : R ≃+* R) : sigmaTransposeGL σ (1 : GL (Fin n) R) = 1 :=
  Units.ext <| by simp [sigmaTransposeGL, Matrix.map_one _ (map_zero σ) (map_one σ)]

private lemma sigmaTransposeGL_mul (σ : R ≃+* R) (a b : GL (Fin n) R) :
    sigmaTransposeGL σ (a * b) = sigmaTransposeGL σ b * sigmaTransposeGL σ a :=
  Units.ext <| by simp [sigmaTransposeGL, Matrix.map_mul, Matrix.transpose_mul]

private lemma sigmaTransposeGL_inv (σ : R ≃+* R) (g : GL (Fin n) R) :
    sigmaTransposeGL σ g⁻¹ = (sigmaTransposeGL σ g)⁻¹ :=
  inv_eq_of_mul_eq_one_left <| by
    rw [← sigmaTransposeGL_mul σ g g⁻¹, mul_inv_cancel, sigmaTransposeGL_one]

private lemma inv_diagonalGL_aux (d : Fin n → Rˣ) :
    (diagonalGL d)⁻¹ = diagonalGL (fun i ↦ (d i)⁻¹) :=
  inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun i j ↦ by
    rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j <;> simp [hij]

private lemma diagonalGL_mul_aux (a b : Fin n → Rˣ) :
    diagonalGL a * diagonalGL b = diagonalGL (fun i ↦ a i * b i) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j <;> simp [hij]

private lemma map_diagonalGL_transpose_aux (σ : R ≃+* R) (d : Fin n → Rˣ) :
    ((diagonalGL d).val.map σ)ᵀ = Matrix.diagonal (fun i ↦ σ (d i : R)) :=
  Matrix.ext fun i j ↦ by
    by_cases hij : i = j <;> simp [coe_diagonalGL, hij, Matrix.diagonal_apply_ne, Ne.symm]

private lemma diag_mul_mat_mul_diag_apply (a b : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.diagonal a * M * Matrix.diagonal b) i j = a i * M i j * b j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- A matrix $J \in M_n(R)$ is $\sigma$-Hermitian if $\sigma(J)^{\mathsf{T}} = J$. -/
def IsSigmaHermitian (σ : R ≃+* R) (J : Matrix (Fin n) (Fin n) R) : Prop := (J.map σ)ᵀ = J

/-- Entrywise characterization of `IsSigmaHermitian`. -/
theorem isSigmaHermitian_iff_apply {σ : R ≃+* R} {J : Matrix (Fin n) (Fin n) R} :
    IsSigmaHermitian σ J ↔ ∀ i j : Fin n, σ (J j i) = J i j :=
  ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext fun i j ↦ h i j⟩

/-- The identity matrix $I_n$ is $\sigma$-Hermitian for every ring automorphism $\sigma$. -/
theorem isSigmaHermitian_one (σ : R ≃+* R) : IsSigmaHermitian σ (1 : Matrix (Fin n) (Fin n) R) := by
  rw [IsSigmaHermitian, Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]

/-- A diagonal matrix is $\sigma$-Hermitian iff every diagonal entry is fixed by $\sigma$. -/
theorem isSigmaHermitian_diagonal_iff {σ : R ≃+* R} {d : Fin n → R} :
    IsSigmaHermitian σ (Matrix.diagonal d) ↔ ∀ i : Fin n, σ (d i) = d i := by
  rw [isSigmaHermitian_iff_apply]
  refine ⟨fun h i ↦ by simpa using h i i, fun h i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simpa using h i
  · simp [Matrix.diagonal_apply_ne _ (Ne.symm hij), Matrix.diagonal_apply_ne _ hij]

/-- Compatibility with `IsCMHermitian` over any CM number field $E$. -/
theorem isSigmaHermitian_cm_iff {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {J : Matrix (Fin n) (Fin n) E} :
    IsSigmaHermitian (IsCMField.complexConj E).toRingEquiv J ↔ IsCMHermitian J := by
  rw [isSigmaHermitian_iff_apply, isCMHermitian_iff_apply]
  exact ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Algebraic unitary group $U_\sigma(J) = \{g \in \mathrm{GL}_n(R) \mid
\sigma(g)^{\mathsf{T}} J g = J\}$. -/
def sigmaUnitaryGroup (σ : R ≃+* R) (J : GL (Fin n) R) : Subgroup (GL (Fin n) R) where
  carrier := {g | (g.val.map σ)ᵀ * J.val * g.val = J.val}
  one_mem' := by simp [Matrix.map_one _ (map_zero σ) (map_one σ)]
  mul_mem' {a b} ha hb := congrArg Units.val <| show sigmaTransposeGL σ (a * b) * J * (a * b) = J by
    have ha' : sigmaTransposeGL σ a * J * a = J := Units.ext ha
    have hb' : sigmaTransposeGL σ b * J * b = J := Units.ext hb
    have h1 : sigmaTransposeGL σ (a * b) * J * (a * b) =
        sigmaTransposeGL σ b * (sigmaTransposeGL σ a * J * a) * b := by
      rw [sigmaTransposeGL_mul]; simp only [mul_assoc]
    rw [h1, ha', hb']
  inv_mem' {g} hg := congrArg Units.val <| show sigmaTransposeGL σ g⁻¹ * J * g⁻¹ = J by
    have hg' : sigmaTransposeGL σ g * J * g = J := Units.ext hg
    rw [sigmaTransposeGL_inv]; nth_rw 1 [← hg']; simp [mul_assoc]

/-- Membership characterization for `sigmaUnitaryGroup σ J`. -/
theorem mem_sigmaUnitaryGroup_iff {σ : R ≃+* R} {J g : GL (Fin n) R} :
    g ∈ sigmaUnitaryGroup σ J ↔ (g.val.map σ)ᵀ * J.val * g.val = J.val := Iff.rfl

/-- Bridge to `rightTwistedAut`: $g \in U_\sigma(J) \iff \theta_J(g) = g$. -/
theorem mem_sigmaUnitaryGroup_iff_rightTwistedAut {σ : R ≃+* R} {J g : GL (Fin n) R} :
    g ∈ sigmaUnitaryGroup σ J ↔ rightTwistedAut σ J g = g :=
  (rightTwistedAut_eq_self_iff (σ := σ) (J := J) (g := g)).symm

/-- Dual left-form characterization:
$\sigma(g)^{\mathsf{T}} J g = J \iff g J^{-1} \sigma(g)^{\mathsf{T}} = J^{-1}$. -/
theorem mem_sigmaUnitaryGroup_iff_leftForm {σ : R ≃+* R} {J g : GL (Fin n) R} :
    g ∈ sigmaUnitaryGroup σ J ↔ g.val * (J⁻¹ : GL (Fin n) R).val * (g.val.map σ)ᵀ =
      (J⁻¹ : GL (Fin n) R).val := by
  have h1 : g ∈ sigmaUnitaryGroup σ J ↔ sigmaTransposeGL σ g * J * g = J :=
    ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩
  have h2 : g.val * (J⁻¹ : GL (Fin n) R).val * (g.val.map σ)ᵀ = (J⁻¹ : GL (Fin n) R).val ↔
      g * J⁻¹ * sigmaTransposeGL σ g = J⁻¹ := ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩
  rw [h1, h2]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hi : g⁻¹ * (J⁻¹ * (sigmaTransposeGL σ g)⁻¹) = J⁻¹ := by
      simpa [_root_.mul_inv_rev, mul_assoc] using congrArg Inv.inv h
    simpa [mul_assoc] using congrArg (fun x ↦ g * x * sigmaTransposeGL σ g) hi.symm
  · have hi : (sigmaTransposeGL σ g)⁻¹ * (J * g⁻¹) = J := by
      simpa [_root_.mul_inv_rev, mul_assoc] using congrArg Inv.inv h
    simpa [mul_assoc] using congrArg (fun x ↦ sigmaTransposeGL σ g * x * g) hi.symm

/-- Exact bridge to `UnitarySimilitude.U`: when `star` agrees with $\sigma$,
`sigmaUnitaryGroup σ J = UnitarySimilitude.U J⁻¹.val`. -/
theorem sigmaUnitaryGroup_eq_unitarySimilitude_U_inv [StarRing R] (σ : R ≃+* R)
    (hstar : ∀ r : R, star r = σ r) (J : GL (Fin n) R) :
    sigmaUnitaryGroup σ J = UnitarySimilitude.U (J⁻¹ : GL (Fin n) R).val := by
  ext g
  rw [mem_sigmaUnitaryGroup_iff_leftForm, UnitarySimilitude.mem_U_iff,
    show (g.val.map σ)ᵀ = (g.val)ᴴ from
      Matrix.ext fun i j ↦ by simp [Matrix.conjTranspose_apply, hstar]]

/-- Canonical adelic bridge to `cmUnitaryGroup` over any CM number field $E$. -/
def sigmaUnitaryGroupToAdelicCMHom (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (J : GL (Fin n) E) :
    sigmaUnitaryGroup (IsCMField.complexConj E).toRingEquiv J →*
      cmUnitaryGroup E (J⁻¹ : GL (Fin n) E).val
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
  (rationalToAdelicUnitaryHom (J⁻¹ : GL (Fin n) E).val).comp
    (MulEquiv.subgroupCongr (sigmaUnitaryGroup_eq_unitarySimilitude_U_inv
      (IsCMField.complexConj E).toRingEquiv (fun _ ↦ rfl) J)).toMonoidHom

/-- Determinant norm-one identity: every $g \in U_\sigma(J)$ satisfies
$\sigma(\det g) \cdot \det g = 1$. -/
theorem sigma_det_mul_det_of_mem_sigmaUnitaryGroup {σ : R ≃+* R} {J g : GL (Fin n) R}
    (hg : g ∈ sigmaUnitaryGroup σ J) : σ g.val.det * g.val.det = 1 := by
  have hdet := congrArg Matrix.det hg
  have hmap : (g.val.map σ).det = σ g.val.det := (RingHom.map_det σ.toRingHom g.val).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap] at hdet
  refine ((Matrix.isUnit_iff_isUnit_det J.val).mp J.isUnit).mul_right_cancel ?_
  rw [one_mul]; linear_combination hdet

/-- A diagonal matrix `diagonalGL lam` lies in `sigmaUnitaryGroup σ (diagonalGL j)` iff
$\sigma(\lambda_i) \lambda_i = 1$ for all $i$. -/
theorem diagonalGL_mem_sigmaUnitaryGroup_diagonal_iff {σ : R ≃+* R} (j lam : Fin n → Rˣ) :
    diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j) ↔
      ∀ i : Fin n, σ (lam i : R) * (lam i : R) = 1 := by
  rw [mem_sigmaUnitaryGroup_iff, map_diagonalGL_transpose_aux, coe_diagonalGL, coe_diagonalGL,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  refine ⟨fun h i ↦ (j i).isUnit.mul_right_cancel ?_, fun h ↦ Matrix.ext fun i k ↦ ?_⟩
  · have hi : σ (lam i : R) * (j i : R) * (lam i : R) = (j i : R) := by
      simpa using congrFun (congrFun h i) i
    rw [one_mul]; linear_combination hi
  · by_cases hik : i = k
    · subst hik; simp only [Matrix.diagonal_apply_eq]; linear_combination (j i : R) * h i
    · simp [Matrix.diagonal_apply_ne _ hik]

/-- The centralizer subgroup $Z_{\mathrm{GL}_n(R)}(\gamma) = \{z \mid z \gamma = \gamma z\}$. -/
def glCentralizer (γ : GL (Fin n) R) : Subgroup (GL (Fin n) R) where
  carrier := {z | z * γ = γ * z}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b) * γ = γ * (a * b); rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by
    simpa [mul_assoc] using congrArg (fun x ↦ a⁻¹ * x * a⁻¹) (show a * γ = γ * a from ha).symm

/-- Membership characterization for `glCentralizer γ`. -/
theorem mem_glCentralizer_iff {γ z : GL (Fin n) R} : z ∈ glCentralizer γ ↔ z * γ = γ * z := Iff.rfl

/-- Conjugation form: $z \in Z_{\mathrm{GL}_n(R)}(\gamma) \iff z \gamma z^{-1} = \gamma$. -/
theorem mem_glCentralizer_iff_conj {γ z : GL (Fin n) R} :
    z ∈ glCentralizer γ ↔ z * γ * z⁻¹ = γ :=
  ⟨fun h ↦ by rw [mem_glCentralizer_iff.mp h, mul_assoc, mul_inv_cancel, mul_one],
    fun h ↦ mem_glCentralizer_iff.mpr <| by simpa [mul_assoc] using congrArg (· * z) h⟩

/-- **Rational conjugacy** in $U_\sigma(J)$: $\gamma' = h \gamma h^{-1}$ for $h \in U_\sigma(J)$. -/
def IsRationallyConj (σ : R ≃+* R) (J : GL (Fin n) R) (γ γ' : sigmaUnitaryGroup σ J) : Prop :=
  ∃ h : sigmaUnitaryGroup σ J, h * γ * h⁻¹ = γ'

/-- **Stable conjugacy**: $\gamma' = g \gamma g^{-1}$ for some $g \in \mathrm{GL}_n(R)$. -/
def IsStablyConj (σ : R ≃+* R) (J : GL (Fin n) R) (γ γ' : sigmaUnitaryGroup σ J) : Prop :=
  ∃ g : GL (Fin n) R, g * γ.1 * g⁻¹ = γ'.1

/-- Rational conjugacy implies stable conjugacy. -/
theorem IsRationallyConj.isStablyConj {σ : R ≃+* R} {J : GL (Fin n) R}
    {γ γ' : sigmaUnitaryGroup σ J} (h : IsRationallyConj σ J γ γ') : IsStablyConj σ J γ γ' :=
  let ⟨u, hu⟩ := h; ⟨u.1, congrArg Subtype.val hu⟩

/-- Rational conjugacy is an equivalence relation on $U_\sigma(J)$. -/
theorem isRationallyConj_equivalence (σ : R ≃+* R) (J : GL (Fin n) R) :
    Equivalence (IsRationallyConj σ J) :=
  ⟨fun _ ↦ ⟨1, by simp⟩,
   fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [← hu]; simp [mul_assoc]⟩,
   fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, by rw [← hv, ← hu]; simp [_root_.mul_inv_rev, mul_assoc]⟩⟩

/-- Stable conjugacy is an equivalence relation on $U_\sigma(J)$. -/
theorem isStablyConj_equivalence (σ : R ≃+* R) (J : GL (Fin n) R) :
    Equivalence (IsStablyConj σ J) :=
  ⟨fun _ ↦ ⟨1, by simp⟩,
   fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg]; simp [mul_assoc]⟩,
   fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, by rw [← h₂, ← h₁]; simp [_root_.mul_inv_rev, mul_assoc]⟩⟩

/-- Stable conjugacy preserves `Matrix.charpoly`, `Matrix.trace`, `Matrix.det`, and `glWeylDisc`. -/
theorem invariants_eq_of_isStablyConj {σ : R ≃+* R} {J : GL (Fin n) R}
    {γ γ' : sigmaUnitaryGroup σ J} (h : IsStablyConj σ J γ γ') :
    γ.1.val.charpoly = γ'.1.val.charpoly ∧ γ.1.val.trace = γ'.1.val.trace ∧
      γ.1.val.det = γ'.1.val.det ∧ glWeylDisc γ.1 = glWeylDisc γ'.1 := by
  rcases h with ⟨g, hg⟩
  refine ⟨?_, ?_, ?_, by rw [← hg, glWeylDisc_conj]⟩
  · rw [← hg, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  · rw [← hg, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  · rw [← hg, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]

/-- Stable conjugacy preserves the $\mathrm{GL}_n$ Weyl discriminant `glWeylDisc`. -/
theorem glWeylDisc_eq_of_isStablyConj {σ : R ≃+* R} {J : GL (Fin n) R}
    {γ γ' : sigmaUnitaryGroup σ J} (h : IsStablyConj σ J γ γ') :
    glWeylDisc γ.1 = glWeylDisc γ'.1 := (invariants_eq_of_isStablyConj h).2.2.2

end UnitaryGroupAndStableConjugacy

/-! ### 2. Kottwitz–Rogawski Cocycle Invariant, Hermitian Congruence, and Torus $H^1$ -/

section KottwitzCocycleAndHermitianCongruence

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Kottwitz–Rogawski transport cocycle** $a_g = g^{-1} \theta_J(g) \in \mathrm{GL}_n(R)$. -/
def transportCocycle (σ : R ≃+* R) (J g : GL (Fin n) R) : GL (Fin n) R :=
  g⁻¹ * rightTwistedAut σ J g

/-- **Transported Hermitian form** $H_g = \sigma(g)^{\mathsf{T}} J g \in \mathrm{GL}_n(R)$. -/
def transportHermitianForm (σ : R ≃+* R) (J g : GL (Fin n) R) : GL (Fin n) R :=
  sigmaTransposeGL σ g * J * g

/-- Explicit matrix formula for `transportHermitianForm σ J g`. -/
theorem coe_transportHermitianForm (σ : R ≃+* R) (J g : GL (Fin n) R) :
    (transportHermitianForm σ J g : Matrix (Fin n) (Fin n) R) = (g.val.map σ)ᵀ * J.val * g.val := by
  unfold transportHermitianForm sigmaTransposeGL; rfl

@[simp] theorem transportCocycle_one (σ : R ≃+* R) (J : GL (Fin n) R) :
    transportCocycle σ J 1 = 1 := by simp [transportCocycle]

@[simp] theorem transportHermitianForm_one (σ : R ≃+* R) (J : GL (Fin n) R) :
    transportHermitianForm σ J 1 = J := by
  rw [transportHermitianForm, sigmaTransposeGL_one, one_mul, mul_one]

/-- Fundamental relation $J \cdot a_g^{-1} = H_g$ in $\mathrm{GL}_n(R)$. -/
theorem mul_inv_transportCocycle_eq_transportHermitianForm (σ : R ≃+* R) (J g : GL (Fin n) R) :
    J * (transportCocycle σ J g)⁻¹ = transportHermitianForm σ J g := by
  apply Units.ext
  rw [transportCocycle, _root_.mul_inv_rev, inv_inv, ← map_inv (rightTwistedAut σ J), Units.val_mul,
    Units.val_mul, coe_rightTwistedAut, inv_inv, coe_transportHermitianForm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J.val (J⁻¹ : GL (Fin n) R).val, Units.mul_inv, Matrix.one_mul]

/-- Multiplicative transport law $H_{g z} = \sigma(z)^{\mathsf{T}} H_g z$. -/
theorem transportHermitianForm_mul (σ : R ≃+* R) (J g z : GL (Fin n) R) :
    transportHermitianForm σ J (g * z) =
      transportHermitianForm σ (transportHermitianForm σ J g) z := by
  simp only [transportHermitianForm, sigmaTransposeGL_mul, mul_assoc]

/-- Right-translation cocycle law $a_{g z} = z^{-1} a_g \theta_J(z)$. -/
theorem transportCocycle_mul_right (σ : R ≃+* R) (J g z : GL (Fin n) R) :
    transportCocycle σ J (g * z) = z⁻¹ * transportCocycle σ J g * rightTwistedAut σ J z := by
  simp only [transportCocycle, _root_.mul_inv_rev, map_mul, mul_assoc]

/-- Left invariance of `transportCocycle` and `transportHermitianForm` under $U_\sigma(J)$. -/
theorem transportCocycle_and_form_mul_left_of_mem {σ : R ≃+* R} {J h : GL (Fin n) R}
    (hh : h ∈ sigmaUnitaryGroup σ J) (g : GL (Fin n) R) :
    transportCocycle σ J (h * g) = transportCocycle σ J g ∧
      transportHermitianForm σ J (h * g) = transportHermitianForm σ J g := by
  have ha : transportCocycle σ J (h * g) = transportCocycle σ J g := by
    rw [transportCocycle, _root_.mul_inv_rev, map_mul,
      mem_sigmaUnitaryGroup_iff_rightTwistedAut.mp hh]; simp [transportCocycle, mul_assoc]
  exact ⟨ha, by rw [← mul_inv_transportCocycle_eq_transportHermitianForm, ha,
    mul_inv_transportCocycle_eq_transportHermitianForm]⟩

/-- Triviality criterion: $a_g = 1 \iff g \in U_\sigma(J)$. -/
theorem transportCocycle_eq_one_iff {σ : R ≃+* R} {J g : GL (Fin n) R} :
    transportCocycle σ J g = 1 ↔ g ∈ sigmaUnitaryGroup σ J := by
  rw [transportCocycle, inv_mul_eq_one, eq_comm, mem_sigmaUnitaryGroup_iff_rightTwistedAut]

/-- Equivalence $H_g = J \iff g \in U_\sigma(J)$. -/
theorem transportHermitianForm_eq_self_iff {σ : R ≃+* R} {J g : GL (Fin n) R} :
    transportHermitianForm σ J g = J ↔ g ∈ sigmaUnitaryGroup σ J := by
  rw [mem_sigmaUnitaryGroup_iff, Units.ext_iff, coe_transportHermitianForm]

/-- For involutive $\sigma$ and $\sigma$-Hermitian $J$, $H_g$ is $\sigma$-Hermitian and
$a_g \cdot \theta_J(a_g) = 1$. -/
theorem isSigmaHermitian_and_cocycle_law_transport {σ : R ≃+* R} (hσ : Function.Involutive σ)
    {J : GL (Fin n) R} (hJ : IsSigmaHermitian σ J.val) (g : GL (Fin n) R) :
    IsSigmaHermitian σ (transportHermitianForm σ J g).val ∧
      transportCocycle σ J g * rightTwistedAut σ J (transportCocycle σ J g) = 1 :=
  ⟨by rw [IsSigmaHermitian, coe_transportHermitianForm, Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, hJ,
      show (((g.val.map σ)ᵀ).map σ)ᵀ = g.val from Matrix.ext fun i j ↦ hσ (g.val i j),
      Matrix.mul_assoc],
   by rw [transportCocycle, map_mul, map_inv, rightTwistedAut_involutive hσ hJ]; simp [mul_assoc]⟩

/-- Determinant norm-scaling law $\det(H_g) = \sigma(\det g) \cdot \det g \cdot \det J$. -/
theorem det_transportHermitianForm (σ : R ≃+* R) (J g : GL (Fin n) R) :
    (transportHermitianForm σ J g).val.det = σ g.val.det * g.val.det * J.val.det := by
  have hmap : (g.val.map σ).det = σ g.val.det := (RingHom.map_det σ.toRingHom g.val).symm
  rw [coe_transportHermitianForm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap]; ring

/-- **$\gamma$-invariance**: $\gamma \in U_\sigma(H_g) \iff g \gamma g^{-1} \in U_\sigma(J)$. -/
theorem mem_sigmaUnitaryGroup_transportHermitianForm_iff {σ : R ≃+* R} {J g γ : GL (Fin n) R} :
    γ ∈ sigmaUnitaryGroup σ (transportHermitianForm σ J g) ↔
      g * γ * g⁻¹ ∈ sigmaUnitaryGroup σ J := by
  rw [← transportHermitianForm_eq_self_iff, ← transportHermitianForm_eq_self_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [transportHermitianForm_mul, transportHermitianForm_mul, h,
      ← transportHermitianForm_mul, mul_inv_cancel, transportHermitianForm_one]
  · have h' := congrArg (fun M ↦ transportHermitianForm σ M g) h
    rw [← transportHermitianForm_mul, mul_assoc (g * γ), inv_mul_cancel, mul_one,
      transportHermitianForm_mul] at h'
    exact h'

/-- **Cocycle-centralizer characterization of stable conjugacy**: for $\gamma \in U_\sigma(J)$,
$g \gamma g^{-1} \in U_\sigma(J) \iff a_g \in Z_{\mathrm{GL}_n(R)}(\gamma)$. -/
theorem conj_mem_sigmaUnitaryGroup_iff_transportCocycle_mem_glCentralizer
    {σ : R ≃+* R} {J : GL (Fin n) R} (γ : sigmaUnitaryGroup σ J) (g : GL (Fin n) R) :
    g * γ.1 * g⁻¹ ∈ sigmaUnitaryGroup σ J ↔ transportCocycle σ J g ∈ glCentralizer γ.1 := by
  rw [mem_sigmaUnitaryGroup_iff_rightTwistedAut, mem_glCentralizer_iff, transportCocycle,
    map_mul, map_mul, map_inv, mem_sigmaUnitaryGroup_iff_rightTwistedAut.mp γ.2]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [mul_assoc] using congrArg (fun x ↦ g⁻¹ * x * rightTwistedAut σ J g) h
  · simpa [mul_assoc] using congrArg (fun x ↦ g * x * (rightTwistedAut σ J g)⁻¹) h

/-- **Hermitian Congruence & Coboundary Characterization of Rational Conjugacy** (Kottwitz 1982;
Rogawski 1990, §3.2): for stably conjugate $\gamma, \gamma' \in U_\sigma(J)$ with
$\gamma' = g \gamma g^{-1}$, rational conjugacy holds iff $H_g$ is $\sigma$-Hermitian congruent
to $J$ inside $Z_{\mathrm{GL}_n(R)}(\gamma)$, iff $a_g = z \theta_J(z)^{-1}$ is a
$\theta_J$-coboundary in $Z_{\mathrm{GL}_n(R)}(\gamma)$. -/
theorem isRationallyConj_iff_hermitianCongruence_and_coboundary
    {σ : R ≃+* R} {J : GL (Fin n) R} {γ γ' : sigmaUnitaryGroup σ J}
    {g : GL (Fin n) R} (hg : g * γ.1 * g⁻¹ = γ'.1) :
    (IsRationallyConj σ J γ γ' ↔
      ∃ z ∈ glCentralizer γ.1,
        (z.val.map σ)ᵀ * (transportHermitianForm σ J g).val * z.val = J.val) ∧
    (IsRationallyConj σ J γ γ' ↔
      ∃ z ∈ glCentralizer γ.1,
        transportCocycle σ J g = z * (rightTwistedAut σ J z)⁻¹) := by
  have h1 : IsRationallyConj σ J γ γ' ↔
      ∃ z ∈ glCentralizer γ.1, g * z ∈ sigmaUnitaryGroup σ J := by
    refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨z, hz, hgz⟩ ↦ ?_⟩
    · have hh' : h.1 * γ.1 * h.1⁻¹ = γ'.1 := congrArg Subtype.val hh
      refine ⟨g⁻¹ * h.1, ?_, by rw [← mul_assoc, mul_inv_cancel, one_mul]; exact h.2⟩
      rw [mem_glCentralizer_iff_conj, _root_.mul_inv_rev, inv_inv]
      simpa [mul_assoc] using congrArg (fun x ↦ g⁻¹ * x * g) (hh'.trans hg.symm)
    · refine ⟨⟨g * z, hgz⟩, Subtype.ext ?_⟩
      change (g * z) * γ.1 * (g * z)⁻¹ = γ'.1; rw [_root_.mul_inv_rev, ← hg]
      simpa [mul_assoc] using congrArg (fun x ↦ g * x * g⁻¹) (mem_glCentralizer_iff_conj.mp hz)
  refine ⟨h1.trans (exists_congr fun z ↦ and_congr_right fun _ ↦ ?_),
    h1.trans (exists_congr fun z ↦ and_congr_right fun _ ↦ ?_)⟩
  · rw [← transportHermitianForm_eq_self_iff, transportHermitianForm_mul, Units.ext_iff,
      coe_transportHermitianForm]
  · rw [← transportCocycle_eq_one_iff, transportCocycle_mul_right]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
    simpa [mul_assoc] using congrArg (fun x ↦ z * x * (rightTwistedAut σ J z)⁻¹) h

/-- **Diagonal Regular Semisimple Centralizer Theorem** (Rogawski 1990, Lemma 3.2.1): over a
domain $R$, $z \in Z_{\mathrm{GL}_n(R)}(\mathrm{diag}(\lambda))$ for injective $\lambda$ iff $z$
is diagonal. -/
theorem mem_glCentralizer_diagonalGL_iff [IsDomain R] {lam : Fin n → Rˣ}
    (hlam : Function.Injective lam) {z : GL (Fin n) R} :
    z ∈ glCentralizer (diagonalGL lam) ↔ ∃ t : Fin n → Rˣ, z = diagonalGL t := by
  refine ⟨fun hz ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · have hval : z.val * Matrix.diagonal (fun k ↦ (lam k : R)) =
        Matrix.diagonal (fun k ↦ (lam k : R)) * z.val := by
      simpa [Units.val_mul, coe_diagonalGL] using congrArg Units.val hz
    have hoff : ∀ i j : Fin n, i ≠ j → z.val i j = 0 := fun i j hij ↦ by
      have hEntry := congrFun (congrFun hval i) j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hEntry
      exact (mul_eq_zero.mp (show ((lam j : R) - (lam i : R)) * z.val i j = 0 by
        linear_combination hEntry)).resolve_left
        (sub_ne_zero.mpr fun heq ↦ hij (hlam (Units.ext heq)).symm)
    have hdiag : z.val = Matrix.diagonal (fun i ↦ z.val i i) := Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hoff i j hij, Matrix.diagonal_apply_ne _ hij]
    have hdet : IsUnit (∏ i : Fin n, z.val i i) := by
      rw [← Matrix.det_diagonal, ← hdiag]
      exact (Matrix.isUnit_iff_isUnit_det z.val).mp z.isUnit
    have hu : ∀ i : Fin n, IsUnit (z.val i i) := fun i ↦ isUnit_of_mul_isUnit_left (by
      rwa [← Finset.mul_prod_erase Finset.univ (fun k ↦ z.val k k) (Finset.mem_univ i)] at hdet)
    exact ⟨fun i ↦ (hu i).unit, Units.ext <| by rw [coe_diagonalGL]; exact hdiag⟩
  · rw [ht, mem_glCentralizer_iff, diagonalGL_mul_aux, diagonalGL_mul_aux]
    congr 1; funext i; exact mul_comm (t i) (lam i)

/-- Regularity criterion via `glWeylDisc`: `glWeylDisc (diagonalGL lam) ≠ 0 ↔ Injective lam`. -/
theorem glWeylDisc_diagonalGL_ne_zero_iff [IsDomain R] (lam : Fin n → Rˣ) :
    glWeylDisc (diagonalGL lam) ≠ 0 ↔ Function.Injective lam := by
  rw [glWeylDisc_diagonalGL, torusWeylDisc_ne_zero_iff]

end KottwitzCocycleAndHermitianCongruence

section DiagonalTorusClassification

variable {E : Type*} [Field E]

/-- Fixed subfield $F = E^\sigma = \{x \in E \mid \sigma(x) = x\}$ of $\sigma : E \simeq+* E$. -/
def sigmaFixedSubfield (σ : E ≃+* E) : Subfield E where
  carrier := {x | σ x = x}
  zero_mem' := map_zero σ
  one_mem' := map_one σ
  add_mem' {a b} ha hb := by change σ (a + b) = a + b; rw [map_add, ha, hb]
  neg_mem' {a} ha := by change σ (-a) = -a; rw [map_neg, ha]
  mul_mem' {a b} ha hb := by change σ (a * b) = a * b; rw [map_mul, ha, hb]
  inv_mem' {a} ha := by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha]

/-- Membership characterization for `sigmaFixedSubfield σ`. -/
theorem mem_sigmaFixedSubfield_iff {σ : E ≃+* E} {x : E} : x ∈ sigmaFixedSubfield σ ↔ σ x = x :=
  Iff.rfl

/-- Relative norm $N_{E/F} : E^\times \to_* (E^\sigma)^\times$, $u \mapsto u \sigma(u)$. -/
def sigmaNormUnitHom (σ : E ≃+* E) (hσ : Function.Involutive σ) :
    Eˣ →* (sigmaFixedSubfield σ)ˣ where
  toFun u := Units.mk0
    ⟨(u : E) * σ (u : E), by change σ (_ * _) = _; rw [map_mul, hσ, mul_comm]⟩
    (fun h0 ↦ mul_ne_zero u.ne_zero
      (fun hs ↦ u.ne_zero (σ.injective (hs.trans (map_zero σ).symm))) (congrArg Subtype.val h0))
  map_one' := Units.ext <| Subtype.ext <| by change (1 : E) * σ 1 = 1; simp
  map_mul' u v := Units.ext <| Subtype.ext <| by
    change ((u * v : Eˣ) : E) * σ ((u * v : Eˣ) : E) = ((u : E) * σ (u : E)) * ((v : E) * σ (v : E))
    rw [Units.val_mul, map_mul]; ring

@[simp] theorem coe_sigmaNormUnitHom (σ : E ≃+* E) (hσ : Function.Involutive σ) (u : Eˣ) :
    ((sigmaNormUnitHom σ hσ u : sigmaFixedSubfield σ) : E) = (u : E) * σ (u : E) := by
  unfold sigmaNormUnitHom; rfl

/-- Norm subgroup $N_{E/F}(E^\times) \le (E^\sigma)^\times$. -/
def sigmaNormSubgroup (σ : E ≃+* E) (hσ : Function.Involutive σ) :
    Subgroup (sigmaFixedSubfield σ)ˣ := (sigmaNormUnitHom σ hσ).range

/-- Membership characterization for `sigmaNormSubgroup σ hσ`. -/
theorem mem_sigmaNormSubgroup_iff {σ : E ≃+* E} {hσ : Function.Involutive σ}
    {d : (sigmaFixedSubfield σ)ˣ} :
    d ∈ sigmaNormSubgroup σ hσ ↔ ∃ u : Eˣ, (u : E) * σ (u : E) = ((d : sigmaFixedSubfield σ) : E) :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, by simpa using congrArg (fun x : (sigmaFixedSubfield σ)ˣ ↦ (x.val : E)) hu⟩,
   fun ⟨u, hu⟩ ↦ ⟨u, Units.ext (Subtype.ext hu)⟩⟩

private lemma quotient_mk_finset_prod {G : Type*} [CommGroup G] (N : Subgroup G)
    {ι : Type*} (s : Finset ι) (f : ι → G) :
    (∏ i ∈ s, (QuotientGroup.mk (s := N) (f i))) = QuotientGroup.mk (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [QuotientGroup.mk_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, QuotientGroup.mk_mul]

/-- **Kottwitz–Tate kernel subgroup**
$\ker\bigl(\prod : (F^\times / N_{E/F}(E^\times))^n \to F^\times / N_{E/F}(E^\times)\bigr)$. -/
def diagKottwitzKernel (σ : E ≃+* E) (hσ : Function.Involutive σ) (n : ℕ) :
    Subgroup (Fin n → (sigmaFixedSubfield σ)ˣ ⧸ sigmaNormSubgroup σ hσ) where
  carrier := {q | ∏ i : Fin n, q i = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (∏ i, a i * b i) = 1
    rw [Finset.prod_mul_distrib, show (∏ i, a i) = 1 from ha, show (∏ i, b i) = 1 from hb]
    exact mul_one (1 : (sigmaFixedSubfield σ)ˣ ⧸ sigmaNormSubgroup σ hσ)
  inv_mem' {a} ha := by
    change (∏ i, (a i)⁻¹) = 1; simp [Finset.prod_inv_distrib, show (∏ i, a i) = 1 from ha]

/-- Membership characterization for `diagKottwitzKernel σ hσ n`. -/
theorem mem_diagKottwitzKernel_iff {σ : E ≃+* E} {hσ : Function.Involutive σ} {n : ℕ}
    {q : Fin n → (sigmaFixedSubfield σ)ˣ ⧸ sigmaNormSubgroup σ hσ} :
    q ∈ diagKottwitzKernel σ hσ n ↔ ∏ i : Fin n, q i = 1 := Iff.rfl

private lemma coe_fixedSubfield_unit_inv {σ : E ≃+* E} (u : (sigmaFixedSubfield σ)ˣ) :
    (((u⁻¹ : (sigmaFixedSubfield σ)ˣ) : sigmaFixedSubfield σ) : E) =
      ((u : sigmaFixedSubfield σ) : E)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by exact_mod_cast congrArg Subtype.val (Units.mul_inv u))).symm

private lemma norm_ratio_iff {σ : E ≃+* E} {hσ : Function.Involutive σ}
    (a b : (sigmaFixedSubfield σ)ˣ) :
    (QuotientGroup.mk (s := sigmaNormSubgroup σ hσ) a = QuotientGroup.mk b) ↔
      ∃ t : Eˣ, (t : E) * σ (t : E) * ((b : sigmaFixedSubfield σ) : E) =
        ((a : sigmaFixedSubfield σ) : E) := by
  rw [QuotientGroup.eq, mem_sigmaNormSubgroup_iff]
  have ha_ne : ((a : sigmaFixedSubfield σ) : E) ≠ 0 := fun h0 ↦ a.ne_zero (Subtype.ext h0)
  have hσ_ne : ∀ u : Eˣ, σ (u : E) ≠ 0 := fun u h0 ↦
    u.ne_zero (σ.injective (h0.trans (map_zero σ).symm))
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v⁻¹, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t⁻¹, ?_⟩⟩
  · rw [Units.val_mul, Subfield.coe_mul, coe_fixedSubfield_unit_inv] at hv
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    field_simp [ha_ne, v.ne_zero, hσ_ne v] at hv ⊢; linear_combination -hv
  · rw [Units.val_mul, Subfield.coe_mul, coe_fixedSubfield_unit_inv, Units.val_inv_eq_inv_val,
      map_inv₀]; field_simp [ha_ne, t.ne_zero, hσ_ne t]; linear_combination ht.symm

private def fixedUnitOfDiagHermitian {σ : E ≃+* E} {n : ℕ} (H : GL (Fin n) E)
    (hdiag : ∀ i k : Fin n, i ≠ k → H.val i k = 0) (hherm : IsSigmaHermitian σ H.val)
    (i : Fin n) : (sigmaFixedSubfield σ)ˣ := by
  have hH : H.val = Matrix.diagonal (fun k ↦ H.val k k) := Matrix.ext fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · simp [hdiag a b hab, Matrix.diagonal_apply_ne _ hab]
  have hdet_ne : (∏ k : Fin n, H.val k k) ≠ 0 := by
    rw [← Matrix.det_diagonal, ← hH]
    exact ((Matrix.isUnit_iff_isUnit_det H.val).mp H.isUnit).ne_zero
  exact Units.mk0 (⟨H.val i i, isSigmaHermitian_iff_apply.mp hherm i i⟩ : sigmaFixedSubfield σ)
    (fun h0 ↦ (Finset.prod_ne_zero_iff.mp hdet_ne) i (Finset.mem_univ i) (congrArg Subtype.val h0))

section FixedDiagonalTorus

variable (σ : E ≃+* E) (hσ : Function.Involutive σ) {n : ℕ} {j lam : Fin n → Eˣ}
  (hj : ∀ i : Fin n, σ (j i : E) = (j i : E)) (hlam : Function.Injective lam)
  (hγ : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j))
include hσ hj hlam hγ

/-- For regular semisimple diagonal $\gamma = \mathrm{diag}(\lambda)$, $H_g$ is diagonal with
entries in $F^\times = (E^\sigma)^\times$. -/
theorem transportHermitianForm_diagonal_of_regular
    {g : GL (Fin n) E} (hg : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) :
    (∀ i k : Fin n, i ≠ k → (transportHermitianForm σ (diagonalGL j) g).val i k = 0) ∧
      ∃ d : Fin n → (sigmaFixedSubfield σ)ˣ,
        (transportHermitianForm σ (diagonalGL j) g).val =
          Matrix.diagonal (fun i ↦ ((d i : sigmaFixedSubfield σ) : E)) := by
  obtain ⟨c, hc⟩ := (mem_glCentralizer_diagonalGL_iff hlam).mp
    ((conj_mem_sigmaUnitaryGroup_iff_transportCocycle_mem_glCentralizer
      ⟨diagonalGL lam, hγ⟩ g).mp hg)
  have hH_eq : transportHermitianForm σ (diagonalGL j) g = diagonalGL (fun i ↦ j i * (c i)⁻¹) := by
    rw [← mul_inv_transportCocycle_eq_transportHermitianForm, hc, inv_diagonalGL_aux,
      diagonalGL_mul_aux]
  have hdiag : ∀ i k : Fin n, i ≠ k →
      (transportHermitianForm σ (diagonalGL j) g).val i k = 0 := fun i k hik ↦ by
    rw [hH_eq, coe_diagonalGL, Matrix.diagonal_apply_ne _ hik]
  have hH_herm := (isSigmaHermitian_and_cocycle_law_transport hσ
    (by rw [coe_diagonalGL, isSigmaHermitian_diagonal_iff]; exact hj) g).1
  refine ⟨hdiag, fun i ↦ fixedUnitOfDiagHermitian _ hdiag hH_herm i, Matrix.ext fun i k ↦ ?_⟩
  by_cases hik : i = k
  · subst hik; simp [fixedUnitOfDiagHermitian]
  · simp [hdiag i k hik, Matrix.diagonal_apply_ne _ hik]

/-- Diagonal Hermitian weight ratio $d_i j_i^{-1} \in F^\times$ attached to $g$. -/
def diagHermitianRatio (g : GL (Fin n) E)
    (hg : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) (i : Fin n) :
    (sigmaFixedSubfield σ)ˣ :=
  let hdiag := (transportHermitianForm_diagonal_of_regular σ hσ hj hlam hγ hg).1
  let hherm := (isSigmaHermitian_and_cocycle_law_transport hσ
    (by rw [coe_diagonalGL, isSigmaHermitian_diagonal_iff]; exact hj) g).1
  fixedUnitOfDiagHermitian (transportHermitianForm σ (diagonalGL j) g) hdiag hherm i *
    (Units.mk0 (⟨(j i : E), hj i⟩ : sigmaFixedSubfield σ)
      (fun h0 ↦ (j i).ne_zero (congrArg Subtype.val h0)))⁻¹

private lemma diagHermitianRatio_mul_j_eq (g : GL (Fin n) E)
    (hg : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) (i : Fin n) :
    ((diagHermitianRatio σ hσ hj hlam hγ g hg i : sigmaFixedSubfield σ) : E) * (j i : E) =
      (transportHermitianForm σ (diagonalGL j) g).val i i := by
  unfold diagHermitianRatio; rw [Units.val_mul, Subfield.coe_mul, coe_fixedSubfield_unit_inv]
  change (transportHermitianForm σ (diagonalGL j) g).val i i * (j i : E)⁻¹ * (j i : E) = _
  rw [inv_mul_cancel_right₀ (j i).ne_zero]

/-- Product of `diagHermitianRatio` entries always lies in $N_{E/F}(E^\times)$. -/
theorem prod_diagHermitianRatio_mem_sigmaNormSubgroup (g : GL (Fin n) E)
    (hg : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) :
    (∏ i : Fin n, diagHermitianRatio σ hσ hj hlam hγ g hg i) ∈ sigmaNormSubgroup σ hσ := by
  rw [mem_sigmaNormSubgroup_iff]; refine ⟨Matrix.GeneralLinearGroup.det g, ?_⟩
  have hdiag := (transportHermitianForm_diagonal_of_regular σ hσ hj hlam hγ hg).1
  have hH_diag : (transportHermitianForm σ (diagonalGL j) g).val =
      Matrix.diagonal (fun i ↦ (transportHermitianForm σ (diagonalGL j) g).val i i) :=
    Matrix.ext fun i k ↦ by
      by_cases hik : i = k
      · subst hik; simp
      · simp [hdiag i k hik, Matrix.diagonal_apply_ne _ hik]
  have hdet_law := det_transportHermitianForm σ (diagonalGL j) g
  rw [show (transportHermitianForm σ (diagonalGL j) g).val.det =
        ∏ i : Fin n, (transportHermitianForm σ (diagonalGL j) g).val i i by
      conv_lhs => rw [hH_diag]; rw [Matrix.det_diagonal],
    coe_diagonalGL, Matrix.det_diagonal] at hdet_law
  let φ : (sigmaFixedSubfield σ)ˣ →* E :=
    (sigmaFixedSubfield σ).subtype.toMonoidHom.comp (Units.coeHom (sigmaFixedSubfield σ))
  have hprod_mul : φ (∏ i : Fin n, diagHermitianRatio σ hσ hj hlam hγ g hg i) *
      (∏ i : Fin n, (j i : E)) =
      ∏ i : Fin n, (transportHermitianForm σ (diagonalGL j) g).val i i := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ diagHermitianRatio_mul_j_eq σ hσ hj hlam hγ g hg i
  refine mul_right_cancel₀ (b := ∏ i : Fin n, (j i : E))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (j i).ne_zero) ?_
  change g.val.det * σ g.val.det * _ = φ _ * _; rw [hprod_mul, hdet_law]; ring

/-- **Exact Kottwitz–Rogawski diagonal invariant**
$\mathrm{inv}_\gamma(g) \in \ker\bigl(\prod : (F^\times / N_{E/F}(E^\times))^n \to
F^\times / N_{E/F}(E^\times)\bigr)$. -/
def diagKottwitzInv (g : GL (Fin n) E)
    (hg : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) :
    diagKottwitzKernel σ hσ n :=
  ⟨fun i ↦ QuotientGroup.mk (diagHermitianRatio σ hσ hj hlam hγ g hg i), by
    rw [mem_diagKottwitzKernel_iff, quotient_mk_finset_prod, QuotientGroup.eq_one_iff]
    exact prod_diagHermitianRatio_mem_sigmaNormSubgroup σ hσ hj hlam hγ g hg⟩

/-- Coordinate formula for `diagKottwitzInv`. -/
theorem diagKottwitzInv_apply (g : GL (Fin n) E)
    (hg : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) (i : Fin n) :
    (diagKottwitzInv σ hσ hj hlam hγ g hg).1 i =
      QuotientGroup.mk (diagHermitianRatio σ hσ hj hlam hγ g hg i) := by
  unfold diagKottwitzInv; rfl

/-- **Exact rational-conjugacy criterion on a regular semisimple diagonal stable class**:
$\gamma_1' = g_1 \gamma g_1^{-1}$ and $\gamma_2' = g_2 \gamma g_2^{-1}$ are rationally conjugate
in $U_\sigma(\mathrm{diag}(j))$ iff $\mathrm{inv}_\gamma(g_1) = \mathrm{inv}_\gamma(g_2)$. -/
theorem isRationallyConj_iff_diagKottwitzInv_eq {g₁ g₂ : GL (Fin n) E}
    (hg₁ : g₁ * diagonalGL lam * g₁⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j))
    (hg₂ : g₂ * diagonalGL lam * g₂⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) :
    IsRationallyConj σ (diagonalGL j)
        ⟨g₁ * diagonalGL lam * g₁⁻¹, hg₁⟩ ⟨g₂ * diagonalGL lam * g₂⁻¹, hg₂⟩ ↔
      diagKottwitzInv σ hσ hj hlam hγ g₁ hg₁ = diagKottwitzInv σ hσ hj hlam hγ g₂ hg₂ := by
  have hrat_iff : IsRationallyConj σ (diagonalGL j)
      ⟨g₁ * diagonalGL lam * g₁⁻¹, hg₁⟩ ⟨g₂ * diagonalGL lam * g₂⁻¹, hg₂⟩ ↔
      ∃ t : Fin n → Eˣ, transportHermitianForm σ (diagonalGL j) (g₂ * diagonalGL t) =
          transportHermitianForm σ (diagonalGL j) g₁ := by
    refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
    · have hh' : h.1 * (g₁ * diagonalGL lam * g₁⁻¹) * h.1⁻¹ = g₂ * diagonalGL lam * g₂⁻¹ :=
        congrArg Subtype.val hh
      have hz_mem : g₂⁻¹ * (h.1 * g₁) ∈ glCentralizer (diagonalGL lam) := by
        rw [mem_glCentralizer_iff_conj, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
        simpa [mul_assoc] using congrArg (fun x ↦ g₂⁻¹ * x * g₂) hh'
      obtain ⟨t, ht⟩ := (mem_glCentralizer_diagonalGL_iff hlam).mp hz_mem
      exact ⟨t, by rw [show g₂ * diagonalGL t = h.1 * g₁ by rw [← ht]; simp,
        (transportCocycle_and_form_mul_left_of_mem h.2 g₁).2]⟩
    · let h_gl : GL (Fin n) E := g₂ * diagonalGL t * g₁⁻¹
      have hh_mem : h_gl ∈ sigmaUnitaryGroup σ (diagonalGL j) := by
        rw [← transportHermitianForm_eq_self_iff]
        have h1 : transportHermitianForm σ (transportHermitianForm σ (diagonalGL j) h_gl) g₁ =
            transportHermitianForm σ (diagonalGL j) g₁ := by
          rw [← transportHermitianForm_mul]; simpa [h_gl, mul_assoc] using ht
        have h2 := congrArg (fun M ↦ transportHermitianForm σ M g₁⁻¹) h1
        rw [← transportHermitianForm_mul, mul_inv_cancel, transportHermitianForm_one,
          ← transportHermitianForm_mul, mul_inv_cancel, transportHermitianForm_one] at h2; exact h2
      refine ⟨⟨h_gl, hh_mem⟩, Subtype.ext ?_⟩
      change h_gl * (g₁ * diagonalGL lam * g₁⁻¹) * h_gl⁻¹ = g₂ * diagonalGL lam * g₂⁻¹
      simpa [h_gl, _root_.mul_inv_rev, mul_assoc] using congrArg (fun x ↦ g₂ * x * g₂⁻¹)
        (mem_glCentralizer_iff_conj.mp ((mem_glCentralizer_diagonalGL_iff hlam).mpr ⟨t, rfl⟩))
  rw [hrat_iff, Subtype.ext_iff, funext_iff]
  refine ⟨fun ⟨t, ht⟩ i ↦ ?_, fun hq ↦ ?_⟩
  · rw [diagKottwitzInv_apply, diagKottwitzInv_apply, norm_ratio_iff]; refine ⟨t i, ?_⟩
    have hEntry := congrFun (congrFun (congrArg (fun M : GL (Fin n) E ↦ M.val) ht) i) i
    rw [transportHermitianForm_mul, coe_transportHermitianForm, map_diagonalGL_transpose_aux,
      coe_diagonalGL, diag_mul_mat_mul_diag_apply,
      ← diagHermitianRatio_mul_j_eq σ hσ hj hlam hγ g₂ hg₂ i,
      ← diagHermitianRatio_mul_j_eq σ hσ hj hlam hγ g₁ hg₁ i] at hEntry
    exact mul_right_cancel₀ (j i).ne_zero (by linear_combination hEntry)
  · choose t ht using fun i : Fin n ↦ by
      have hqi := hq i; rwa [diagKottwitzInv_apply, diagKottwitzInv_apply, norm_ratio_iff] at hqi
    refine ⟨t, Units.ext <| Matrix.ext fun i k ↦ ?_⟩
    rw [transportHermitianForm_mul, coe_transportHermitianForm, map_diagonalGL_transpose_aux,
      coe_diagonalGL, diag_mul_mat_mul_diag_apply]
    by_cases hik : i = k
    · subst hik; rw [← diagHermitianRatio_mul_j_eq σ hσ hj hlam hγ g₂ hg₂ i,
        ← diagHermitianRatio_mul_j_eq σ hσ hj hlam hγ g₁ hg₁ i]
      linear_combination (j i : E) * ht i
    · rw [(transportHermitianForm_diagonal_of_regular σ hσ hj hlam hγ hg₁).1 i k hik,
        (transportHermitianForm_diagonal_of_regular σ hσ hj hlam hγ hg₂).1 i k hik]; simp

/-- Independence of `diagKottwitzInv` from the choice of conjugating element $g$. -/
theorem diagKottwitzInv_eq_of_conj_eq {g₁ g₂ : GL (Fin n) E}
    (hg₁ : g₁ * diagonalGL lam * g₁⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j))
    (hg₂ : g₂ * diagonalGL lam * g₂⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j))
    (heq : g₁ * diagonalGL lam * g₁⁻¹ = g₂ * diagonalGL lam * g₂⁻¹) :
    diagKottwitzInv σ hσ hj hlam hγ g₁ hg₁ = diagKottwitzInv σ hσ hj hlam hγ g₂ hg₂ := by
  rw [← isRationallyConj_iff_diagKottwitzInv_eq σ hσ hj hlam hγ hg₁ hg₂,
    show (⟨g₁ * diagonalGL lam * g₁⁻¹, hg₁⟩ : sigmaUnitaryGroup σ (diagonalGL j)) =
      ⟨g₂ * diagonalGL lam * g₂⁻¹, hg₂⟩ from Subtype.ext heq]
  exact (isRationallyConj_equivalence _ _).refl _

@[simp] theorem diagKottwitzInv_one :
    diagKottwitzInv σ hσ hj hlam hγ 1 (by simpa using hγ) = 1 := by
  ext i
  rw [diagKottwitzInv_apply, OneMemClass.coe_one, Pi.one_apply, QuotientGroup.eq_one_iff,
    mem_sigmaNormSubgroup_iff]
  have h1 := diagHermitianRatio_mul_j_eq σ hσ hj hlam hγ 1 (by simpa using hγ) i
  rw [transportHermitianForm_one, coe_diagonalGL, Matrix.diagonal_apply_eq] at h1
  have hr1 : ((diagHermitianRatio σ hσ hj hlam hγ 1 (by simpa using hγ) i :
      sigmaFixedSubfield σ) : E) = 1 := mul_right_cancel₀ (j i).ne_zero (h1.trans (one_mul _).symm)
  exact ⟨1, by simp [hr1]⟩

/-- Rational conjugacy to $\mathrm{diag}(\lambda)$ holds iff $\mathrm{inv}_\gamma(g) = 1$. -/
theorem diagKottwitzInv_eq_one_iff_isRationallyConj {g : GL (Fin n) E}
    (hg : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) :
    diagKottwitzInv σ hσ hj hlam hγ g hg = 1 ↔
      IsRationallyConj σ (diagonalGL j) ⟨diagonalGL lam, hγ⟩ ⟨g * diagonalGL lam * g⁻¹, hg⟩ := by
  have hbase := isRationallyConj_iff_diagKottwitzInv_eq σ hσ hj hlam hγ
    (g₁ := 1) (g₂ := g) (by simpa using hγ) hg
  rw [show (⟨(1 : GL (Fin n) E) * diagonalGL lam * 1⁻¹, by simpa using hγ⟩ :
      sigmaUnitaryGroup σ (diagonalGL j)) = ⟨diagonalGL lam, hγ⟩ from Subtype.ext (by simp),
    diagKottwitzInv_one] at hbase
  rw [eq_comm, hbase]

end FixedDiagonalTorus

/-- Predicate asserting that a diagonal Hermitian form representing $a \cdot j$ is
$\sigma$-Hermitian congruent to $\mathrm{diag}(j)$ over $E$. -/
def IsDiagHermitianCongruentClass (σ : E ≃+* E) (hσ : Function.Involutive σ) {n : ℕ}
    (j : Fin n → Eˣ) (a : Fin n → (sigmaFixedSubfield σ)ˣ ⧸ sigmaNormSubgroup σ hσ) : Prop :=
  ∃ (d : Fin n → (sigmaFixedSubfield σ)ˣ) (g : GL (Fin n) E),
    (∀ i : Fin n, QuotientGroup.mk (d i) = a i) ∧
      (transportHermitianForm σ (diagonalGL j) g).val =
        Matrix.diagonal (fun i ↦ ((d i : sigmaFixedSubfield σ) : E) * (j i : E))

/-- Setoid of rational conjugacy on the stable conjugacy class of $\gamma$ inside $U_\sigma(J)$. -/
@[expose] def stableClassRationalSetoid {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J : GL (Fin n) R) (γ : sigmaUnitaryGroup σ J) :
    Setoid {γ' : sigmaUnitaryGroup σ J // IsStablyConj σ J γ γ'} where
  r x y := IsRationallyConj σ J x.1 y.1
  iseqv :=
    ⟨fun x ↦ (isRationallyConj_equivalence σ J).refl x.1,
     fun h ↦ (isRationallyConj_equivalence σ J).symm h,
     fun h₁ h₂ ↦ (isRationallyConj_equivalence σ J).trans h₁ h₂⟩

/-- **Exact $H^1$-Classification Bijection (General Field Form)**: rational conjugacy classes
inside the stable class of regular semisimple diagonal $\gamma = \mathrm{diag}(\lambda)$
correspond bijectively to congruent classes in `diagKottwitzKernel`. -/
def diagRationalClassesEquivCongruent (σ : E ≃+* E) (hσ : Function.Involutive σ)
    {n : ℕ} {j lam : Fin n → Eˣ} (hj : ∀ i : Fin n, σ (j i : E) = (j i : E))
    (hlam : Function.Injective lam) (hγ : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j)) :
    Quotient (stableClassRationalSetoid σ (diagonalGL j) ⟨diagonalGL lam, hγ⟩) ≃
      {a : diagKottwitzKernel σ hσ n // IsDiagHermitianCongruentClass σ hσ j a.1} := by
  let toClass : {γ' : sigmaUnitaryGroup σ (diagonalGL j) //
        IsStablyConj σ (diagonalGL j) ⟨diagonalGL lam, hγ⟩ γ'} →
      {a : diagKottwitzKernel σ hσ n // IsDiagHermitianCongruentClass σ hσ j a.1} := fun x ↦ by
    let g := Classical.choose x.2
    have hg : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j) :=
      Classical.choose_spec x.2 ▸ x.1.2
    refine ⟨diagKottwitzInv σ hσ hj hlam hγ g hg,
      diagHermitianRatio σ hσ hj hlam hγ g hg, g, fun _ ↦ rfl, Matrix.ext fun i k ↦ ?_⟩
    by_cases hik : i = k
    · subst hik; simp [diagHermitianRatio_mul_j_eq]
    · simp [(transportHermitianForm_diagonal_of_regular σ hσ hj hlam hγ hg).1 i k hik,
        Matrix.diagonal_apply_ne _ hik]
  have hwd : ∀ x y, IsRationallyConj σ (diagonalGL j) x.1 y.1 ↔ toClass x = toClass y := by
    intro x y; let gx := Classical.choose x.2; let gy := Classical.choose y.2
    have hgx : gx * diagonalGL lam * gx⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j) :=
      Classical.choose_spec x.2 ▸ x.1.2
    have hgy : gy * diagonalGL lam * gy⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j) :=
      Classical.choose_spec y.2 ▸ y.1.2
    have hx : x.1 = ⟨gx * diagonalGL lam * gx⁻¹, hgx⟩ :=
      Subtype.ext (Classical.choose_spec x.2).symm
    have hy : y.1 = ⟨gy * diagonalGL lam * gy⁻¹, hgy⟩ :=
      Subtype.ext (Classical.choose_spec y.2).symm
    rw [Subtype.ext_iff, hx, hy]
    exact isRationallyConj_iff_diagKottwitzInv_eq σ hσ hj hlam hγ hgx hgy
  refine Equiv.ofBijective
    (Quotient.lift toClass (fun x y hxy ↦ (hwd x y).mp (by exact hxy)))
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ Quotient.sound ((hwd x y).mpr h)) hq,
     ?_⟩
  rintro ⟨a, d, g, hd, hgH⟩
  have hg_mem : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j) := by
    rw [← mem_sigmaUnitaryGroup_transportHermitianForm_iff, mem_sigmaUnitaryGroup_iff, hgH,
      map_diagonalGL_transpose_aux, coe_diagonalGL, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    have hlam_u := (diagonalGL_mem_sigmaUnitaryGroup_diagonal_iff j lam).mp hγ
    refine Matrix.ext fun i k ↦ ?_
    by_cases hik : i = k
    · subst hik; simp only [Matrix.diagonal_apply_eq]
      linear_combination (((d i : sigmaFixedSubfield σ) : E) * (j i : E)) * hlam_u i
    · simp [Matrix.diagonal_apply_ne _ hik]
  let x : {γ' : sigmaUnitaryGroup σ (diagonalGL j) //
      IsStablyConj σ (diagonalGL j) ⟨diagonalGL lam, hγ⟩ γ'} :=
    ⟨⟨g * diagonalGL lam * g⁻¹, hg_mem⟩, ⟨g, rfl⟩⟩
  refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
  change diagKottwitzInv σ hσ hj hlam hγ (Classical.choose x.2) _ = a
  rw [diagKottwitzInv_eq_of_conj_eq σ hσ hj hlam hγ _ hg_mem (Classical.choose_spec x.2)]
  ext i; rw [diagKottwitzInv_apply, ← hd i]
  have hEntry := diagHermitianRatio_mul_j_eq σ hσ hj hlam hγ g hg_mem i
  rw [hgH, Matrix.diagonal_apply_eq] at hEntry
  rw [show diagHermitianRatio σ hσ hj hlam hγ g hg_mem i = d i from
    Units.ext <| Subtype.ext <| mul_right_cancel₀ (j i).ne_zero hEntry]

/-- **Exact $H^1$-Classification Bijection (Non-Archimedean / Landherr Discriminant Form)**
(Kottwitz 1982; Rogawski 1990, Lemma 3.2.1): whenever diagonal Hermitian forms of equal
discriminant norm-class are congruent to $\mathrm{diag}(j)$, rational conjugacy classes inside
the stable class of $\mathrm{diag}(\lambda)$ correspond bijectively to `diagKottwitzKernel`. -/
def diagRationalClassesEquivKernel (σ : E ≃+* E) (hσ : Function.Involutive σ)
    {n : ℕ} {j lam : Fin n → Eˣ} (hj : ∀ i : Fin n, σ (j i : E) = (j i : E))
    (hlam : Function.Injective lam) (hγ : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j))
    (hLandherr : ∀ d : Fin n → (sigmaFixedSubfield σ)ˣ,
      (∏ i : Fin n, d i) ∈ sigmaNormSubgroup σ hσ →
        ∃ g : GL (Fin n) E, (transportHermitianForm σ (diagonalGL j) g).val =
          Matrix.diagonal (fun i ↦ ((d i : sigmaFixedSubfield σ) : E) * (j i : E))) :
    Quotient (stableClassRationalSetoid σ (diagonalGL j) ⟨diagonalGL lam, hγ⟩) ≃
      diagKottwitzKernel σ hσ n :=
  (diagRationalClassesEquivCongruent σ hσ hj hlam hγ).trans
    ⟨Subtype.val, fun a ↦ ⟨a, by
      choose d hd using fun i ↦ QuotientGroup.mk_surjective (a.1 i)
      obtain ⟨g, hg⟩ := hLandherr d (by
        rw [← QuotientGroup.eq_one_iff, ← quotient_mk_finset_prod]
        have ha : ∏ i : Fin n, a.1 i = 1 := a.2; simpa [hd] using ha)
      exact ⟨d, g, hd, hg⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end DiagonalTorusClassification

/-! ### 3. $\kappa$-Orbital Sums, Endoscopic Fourier Inversion, and Parity Sign Pairing -/

section KappaOrbitalSumsAndEndoscopicPairing

/-- Canonical embedding of sign characters $\kappa : A \to_* \mathbb{Z}^\times$ into complex
characters $A \to_* \mathbb{C}^\times$. -/
def signCharToComplex {A : Type*} [CommGroup A] (κ : A →* ℤˣ) : A →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp κ

@[simp] theorem coe_signCharToComplex {A : Type*} [CommGroup A] (κ : A →* ℤˣ) (a : A) :
    (signCharToComplex κ a : ℂ) = ((κ a : ℤ) : ℂ) := by unfold signCharToComplex; rfl

/-- `signCharToComplex` is injective. -/
theorem signCharToComplex_injective {A : Type*} [CommGroup A] :
    Function.Injective (signCharToComplex (A := A)) := fun κ₁ κ₂ h ↦
  MonoidHom.ext fun a ↦ Units.ext <| by
    have ha := congrArg (fun χ : A →* ℂˣ ↦ (χ a : ℂ)) h
    rw [coe_signCharToComplex, coe_signCharToComplex] at ha; exact_mod_cast ha

/-- On any elementary abelian $2$-group ($\forall a, a^2 = 1$), every complex character takes
values in $\{\pm 1\}$, yielding a canonical bijection `(A →* ℤˣ) ≃ (A →* ℂˣ)`. -/
def signCharEquivComplexChar {A : Type*} [CommGroup A] (h2 : ∀ a : A, a ^ 2 = 1) :
    (A →* ℤˣ) ≃ (A →* ℂˣ) := by
  refine Equiv.ofBijective (signCharToComplex (A := A)) ⟨signCharToComplex_injective, fun χ ↦ ?_⟩
  have hpm : ∀ a : A, (χ a : ℂ) = 1 ∨ (χ a : ℂ) = -1 := fun a ↦ by
    have hsq : (χ a : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, h2 a, map_one, Units.val_one]
    rcases mul_eq_zero.mp (show ((χ a : ℂ) - 1) * ((χ a : ℂ) + 1) = 0 by
      linear_combination hsq) with h1 | h1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  classical
  refine ⟨⟨⟨fun a ↦ if (χ a : ℂ) = 1 then 1 else -1, by simp⟩, fun a b ↦ by
    rcases hpm a with ha | ha <;> rcases hpm b with hb | hb <;>
      simp [ha, hb, hne, Units.val_mul]⟩, MonoidHom.ext fun a ↦ Units.ext ?_⟩
  rw [coe_signCharToComplex]
  change ((if (χ a : ℂ) = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) = (χ a : ℂ)
  rcases hpm a with ha | ha <;> simp [ha, hne]

/-- **Stable orbital sum** $SO_\gamma(f) = \sum_{\gamma'} O_{\gamma'}(f)$ on a finite orbit. -/
@[expose]
def stableOrbitSum {α : Type*} [Fintype α] (O : α → ℂ) : ℂ := ∑ x : α, O x

/-- **Complex $\kappa$-orbital sum**
$O_\gamma^\kappa(f) = \sum_x \langle \mathrm{inv}(x), \kappa \rangle O(x)$. -/
def kappaOrbitSum {α A : Type*} [Fintype α] [CommGroup A]
    (inv : α → A) (O : α → ℂ) (κ : A →* ℂˣ) : ℂ := ∑ x : α, (κ (inv x) : ℂ) * O x

/-- **Sign-valued $\kappa$-orbital sum** for $\kappa : A \to_* \mathbb{Z}^\times$. -/
@[expose]
def signKappaOrbitSum {α A : Type*} [Fintype α] [CommGroup A]
    (inv : α → A) (O : α → ℂ) (κ : A →* ℤˣ) : ℂ := ∑ x : α, (((κ (inv x) : ℤˣ) : ℤ) : ℂ) * O x

@[simp] theorem kappaOrbitSum_one {α A : Type*} [Fintype α] [CommGroup A]
    (inv : α → A) (O : α → ℂ) : kappaOrbitSum inv O 1 = stableOrbitSum O := by
  simp [kappaOrbitSum, stableOrbitSum]

/-- Compatibility `signKappaOrbitSum inv O κ = kappaOrbitSum inv O (signCharToComplex κ)`. -/
theorem signKappaOrbitSum_eq_kappaOrbitSum {α A : Type*} [Fintype α] [CommGroup A]
    (inv : α → A) (O : α → ℂ) (κ : A →* ℤˣ) :
    signKappaOrbitSum inv O κ = kappaOrbitSum inv O (signCharToComplex κ) :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [coe_signCharToComplex]

/-- **Basepoint-shift equivariance** (Labesse 2011, §3.1): replacing the invariant cocycle by
$x \mapsto \mathrm{inv}(\gamma, \gamma')^{-1} \cdot \mathrm{inv}(\gamma, x)$ rescales
$O_\gamma^\kappa(f)$ by $\langle \mathrm{inv}(\gamma, \gamma'), \kappa \rangle^{-1}$. -/
theorem kappaOrbitSum_basepoint_shift {α A : Type*} [Fintype α] [CommGroup A]
    (inv : α → A) (O : α → ℂ) (b : A) (κ : A →* ℂˣ) :
    kappaOrbitSum (fun x ↦ b⁻¹ * inv x) O κ = (((κ b)⁻¹ : ℂˣ) : ℂ) * kappaOrbitSum inv O κ := by
  rw [kappaOrbitSum, kappaOrbitSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, map_inv, Units.val_mul, mul_assoc]

/-- **Exact Endoscopic Fourier Inversion** (Kottwitz 1986; Labesse 2011, §3.2): averaging
$\langle \mathrm{inv}(x_0), \kappa \rangle^{-1} O^\kappa(f)$ over $\kappa \in \mathfrak{K}$
recovers $O(x_0)$. -/
theorem kappaOrbitSum_inversion {α A : Type*} [Fintype α] [CommGroup A] [Fintype A]
    (e : α ≃ A) (O : α → ℂ) (x₀ : α) :
    (Fintype.card A : ℂ)⁻¹ *
      ∑ κ ∈ kottwitzDualFinset A, (((κ (e x₀))⁻¹ : ℂˣ) : ℂ) * kappaOrbitSum e O κ = O x₀ := by
  classical
  have hswap : (∑ κ ∈ kottwitzDualFinset A, (((κ (e x₀))⁻¹ : ℂˣ) : ℂ) * kappaOrbitSum e O κ) =
      (Fintype.card A : ℂ) * O x₀ := by
    calc _ = ∑ κ ∈ kottwitzDualFinset A, ∑ x : α,
            (((κ (e x₀))⁻¹ : ℂˣ) : ℂ) * ((κ (e x) : ℂ) * O x) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [kappaOrbitSum, Finset.mul_sum]
      _ = ∑ x : α, (∑ κ ∈ kottwitzDualFinset A,
            (((κ (e x₀))⁻¹ : ℂˣ) : ℂ) * (κ (e x) : ℂ)) * O x := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ x : α, (if e x = e x₀ then (Fintype.card A : ℂ) else 0) * O x :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [sum_dual_char_inv_mul_eq_ite]
      _ = (Fintype.card A : ℂ) * O x₀ := by
            rw [Finset.sum_eq_single x₀ (fun _ _ hx ↦ by simp [e.injective.ne hx])
              (fun h ↦ absurd (Finset.mem_univ x₀) h)]; simp
  rw [hswap, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Basepoint form: when $e(x_0) = 1$, $O(x_0) = |\mathfrak{K}|^{-1} \sum_{\kappa} O^\kappa(f)$. -/
theorem kappaOrbitSum_inversion_basepoint {α A : Type*} [Fintype α] [CommGroup A] [Fintype A]
    (e : α ≃ A) (O : α → ℂ) {x₀ : α} (hx₀ : e x₀ = 1) :
    ((kottwitzDualFinset A).card : ℂ)⁻¹ *
      ∑ κ ∈ kottwitzDualFinset A, kappaOrbitSum e O κ = O x₀ := by
  simpa [hx₀, card_kottwitzDualFinset] using kappaOrbitSum_inversion e O x₀

/-- Sign-character Fourier inversion on finite elementary abelian $2$-groups. -/
theorem signKappaOrbitSum_inversion {α A : Type*} [Fintype α] [CommGroup A] [Finite A]
    [Fintype (A →* ℤˣ)] (h2 : ∀ a : A, a ^ 2 = 1) (e : α ≃ A) (O : α → ℂ) (x₀ : α) :
    (Fintype.card (A →* ℤˣ) : ℂ)⁻¹ *
      ∑ κ : A →* ℤˣ, (((κ (e x₀) : ℤˣ) : ℤ) : ℂ) * signKappaOrbitSum e O κ = O x₀ := by
  have := Fintype.ofFinite A
  let _ : Fintype (A →* ℂˣ) := Fintype.ofEquiv (A →* ℤˣ) (signCharEquivComplexChar h2)
  rw [Fintype.card_congr (signCharEquivComplexChar h2), card_monoidHom_complexUnits]
  convert kappaOrbitSum_inversion e O x₀ using 2
  rw [show kottwitzDualFinset A = Finset.univ from Finset.ext fun _ ↦ by simp,
    ← Equiv.sum_comp (signCharEquivComplexChar h2)]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  have hinv : ((signCharToComplex κ (e x₀))⁻¹ : ℂˣ) = signCharToComplex κ (e x₀) := by
    apply Units.ext; rw [Units.val_inv_eq_inv_val, coe_signCharToComplex]
    rcases Int.units_eq_one_or (κ (e x₀)) with h1 | h1 <;> simp [h1]
  change (((κ (e x₀) : ℤˣ) : ℤ) : ℂ) * signKappaOrbitSum e O κ =
    (((signCharToComplex κ (e x₀))⁻¹ : ℂˣ) : ℂ) * kappaOrbitSum e O (signCharToComplex κ)
  rw [hinv, coe_signCharToComplex, signKappaOrbitSum_eq_kappaOrbitSum]

/-- Finite elementary abelian $2$-group $\mathrm{SignNormKernel}(n) =
\{s \in (\mathbb{Z}^\times)^n \mid \prod_i s_i = 1\}$. -/
@[expose] def SignNormKernel (n : ℕ) : Subgroup (Fin n → ℤˣ) where
  carrier := {s | ∏ i : Fin n, s i = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (∏ i, a i * b i) = 1
    rw [Finset.prod_mul_distrib, show (∏ i, a i) = 1 from ha, show (∏ i, b i) = 1 from hb, mul_one]
  inv_mem' {a} ha := by
    change (∏ i, (a i)⁻¹) = 1; rw [Finset.prod_inv_distrib, show (∏ i, a i) = 1 from ha, inv_one]

/-- Every element of `SignNormKernel n` has order dividing $2$. -/
theorem signNormKernel_sq_eq_one {n : ℕ} (s : SignNormKernel n) : s ^ 2 = 1 := by
  ext i; rcases Int.units_eq_one_or (s.1 i) with h1 | h1 <;> simp [sq, h1]

/-- Canonical bijection `SignNormKernel (n + 1) ≃ (Fin n → ℤˣ)` dropping coordinate $0$. -/
def signNormKernelSuccEquiv (n : ℕ) : SignNormKernel (n + 1) ≃ (Fin n → ℤˣ) :=
  ⟨fun s i ↦ s.1 i.succ, fun f ↦ ⟨Fin.cons (∏ i : Fin n, f i) f, by
    change (∏ k : Fin (n + 1), Fin.cons (∏ i : Fin n, f i) f k) = 1
    rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
    rcases Int.units_eq_one_or (∏ i : Fin n, f i) with h1 | h1 <;> simp [h1]⟩,
   fun s ↦ Subtype.ext <| funext fun k ↦ Fin.cases (by
    have h0 := eq_inv_of_mul_eq_one_left
      (show s.1 0 * ∏ i : Fin n, s.1 i.succ = 1 by rw [← Fin.prod_univ_succ]; exact s.2)
    rcases Int.units_eq_one_or (∏ i : Fin n, s.1 i.succ) with h1 | h1 <;> simp [h0, h1])
    (fun _ ↦ rfl) k, fun _ ↦ funext fun _ ↦ rfl⟩

/-- Exact cardinality `Nat.card (SignNormKernel (n + 1)) = 2 ^ n`. -/
theorem natCard_signNormKernel_succ (n : ℕ) : Nat.card (SignNormKernel (n + 1)) = 2 ^ n := by
  let e2 : ℤˣ ≃ Bool := ⟨(· = 1), fun b ↦ if b then 1 else -1,
    fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> simp, fun b ↦ by cases b <;> simp⟩
  rw [Nat.card_congr ((signNormKernelSuccEquiv n).trans (Equiv.arrowCongr (Equiv.refl _) e2)),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Endoscopic sign character $\kappa_I(s) = \prod_{i \in I} s_i$ on `SignNormKernel n`. -/
def subsetEndoscopicChar {n : ℕ} (I : Finset (Fin n)) : SignNormKernel n →* ℤˣ :=
  ⟨⟨fun s ↦ ∏ i ∈ I, s.1 i, by simp⟩, fun _ _ ↦ by simp [Finset.prod_mul_distrib]⟩

/-- **Complementary-block duality on `SignNormKernel n`**: $\kappa_{I^c} = \kappa_I$. -/
theorem subsetEndoscopicChar_compl {n : ℕ} (I : Finset (Fin n)) :
    subsetEndoscopicChar Iᶜ = subsetEndoscopicChar I := by
  refine MonoidHom.ext fun s ↦ ?_
  have hinv := eq_inv_of_mul_eq_one_right
    (show (∏ i ∈ I, s.1 i) * (∏ i ∈ Iᶜ, s.1 i) = 1 by rw [Finset.prod_mul_prod_compl]; exact s.2)
  change ∏ i ∈ Iᶜ, s.1 i = ∏ i ∈ I, s.1 i
  rcases Int.units_eq_one_or (∏ i ∈ I, s.1 i) with h1 | h1 <;> simp [hinv, h1]

/-- **Elliptic endoscopic character**
$\kappa_{n_1, n_2}(d) = \prod_{j < n_2} \omega(d_{n_1 + j})$. -/
def ellipticEndoscopicChar {Q : Type*} [CommGroup Q] (n₁ n₂ : ℕ) (ω : Q →* ℤˣ) :
    (Fin (n₁ + n₂) → Q) →* ℤˣ :=
  ⟨⟨fun d ↦ ∏ j : Fin n₂, ω (d (Fin.natAdd n₁ j)), by simp⟩,
    fun _ _ ↦ by simp [Finset.prod_mul_distrib]⟩

/-- Explicit parity-sign pairing formula
$\langle d, \kappa_{n_1, n_2} \rangle = \prod_{j : \mathrm{Fin}\,n_2} \omega(d_{n_1 + j})$. -/
theorem ellipticEndoscopicChar_apply {Q : Type*} [CommGroup Q] (n₁ n₂ : ℕ) (ω : Q →* ℤˣ)
    (d : Fin (n₁ + n₂) → Q) :
    ellipticEndoscopicChar n₁ n₂ ω d = ∏ j : Fin n₂, ω (d (Fin.natAdd n₁ j)) := by
  unfold ellipticEndoscopicChar; rfl

/-- **Complementary-block duality for $\kappa_{n_1, n_2}$**: whenever $\prod_{k} d_k = 1$,
$\kappa_{n_1, n_2}(d) = \prod_{i < n_1} \omega(d_i)$. -/
theorem ellipticEndoscopicChar_eq_left_block {Q : Type*} [CommGroup Q] (n₁ n₂ : ℕ) (ω : Q →* ℤˣ)
    {d : Fin (n₁ + n₂) → Q} (hd : ∏ k : Fin (n₁ + n₂), d k = 1) :
    ellipticEndoscopicChar n₁ n₂ ω d = ∏ i : Fin n₁, ω (d (Fin.castAdd n₂ i)) := by
  have hinv := eq_inv_of_mul_eq_one_right (show (∏ i : Fin n₁, ω (d (Fin.castAdd n₂ i))) *
      (∏ j : Fin n₂, ω (d (Fin.natAdd n₁ j))) = 1 by
    rw [← Fin.prod_univ_add (f := fun k : Fin (n₁ + n₂) ↦ ω (d k)), ← map_prod, hd, map_one])
  rw [ellipticEndoscopicChar_apply]
  rcases Int.units_eq_one_or (∏ i : Fin n₁, ω (d (Fin.castAdd n₂ i))) with h1 | h1 <;>
    simp [hinv, h1]

/-- Bridge to `EndoscopicEllipticTransfer.endoscopicParitySign`: evaluating $\kappa_{n_1, n_2}$
at a constant non-norm ($\omega(c) = -1$) recovers `endoscopicParitySign (n₁ + n₂) n₁`. -/
theorem ellipticEndoscopicChar_const_neg_one {Q : Type*} [CommGroup Q] (n₁ n₂ : ℕ) (ω : Q →* ℤˣ)
    {c : Q} (hc : ω c = -1) :
    ellipticEndoscopicChar n₁ n₂ ω (fun _ ↦ c) = endoscopicParitySign (n₁ + n₂) n₁ := by
  rw [ellipticEndoscopicChar_apply, endoscopicParitySign_add_left]; simp [hc]

end KappaOrbitalSumsAndEndoscopicPairing

/-! ### 4. Global Product Formula, Kottwitz Obstruction $\mathrm{obs}(\gamma)$, and Stabilization -/

section GlobalKottwitzObstruction

/-- **Global Kottwitz obstruction** $\mathrm{obs}(s) = \prod_{v \in S} s_v \in A$. -/
def globalKottwitzObs {V A : Type*} [CommGroup A] (S : Finset V) (s : V → A) : A := ∏ v ∈ S, s v

/-- Homomorphism form of `globalKottwitzObs`. -/
def globalKottwitzObsHom {V A : Type*} [CommGroup A] (S : Finset V) : (V → A) →* A :=
  ⟨⟨globalKottwitzObs S, by simp [globalKottwitzObs]⟩,
    fun _ _ ↦ by simp [globalKottwitzObs, Finset.prod_mul_distrib]⟩

/-- **Kottwitz pairing characterization**: $\mathrm{obs}(s) = 1$ iff
$\prod_{v \in S} \kappa(s_v) = 1$ for every $\kappa : A \to_* \mathbb{C}^\times$. -/
theorem globalKottwitzObs_eq_one_iff_forall_char {V A : Type*} [CommGroup A] [Finite A]
    (S : Finset V) (s : V → A) :
    globalKottwitzObs S s = 1 ↔ ∀ κ : A →* ℂˣ, ∏ v ∈ S, κ (s v) = 1 := by
  refine ⟨fun h κ ↦ by rw [← map_prod, show ∏ v ∈ S, s v = 1 from h, map_one], fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨κ, hκ⟩ := exists_char_apply_ne_one hne
  exact hκ (by rw [globalKottwitzObs, map_prod]; exact h κ)

/-- Sign-character pairing characterization on $2$-torsion groups. -/
theorem globalKottwitzObs_eq_one_iff_forall_signChar {V A : Type*} [CommGroup A] [Finite A]
    (h2 : ∀ a : A, a ^ 2 = 1) (S : Finset V) (s : V → A) :
    globalKottwitzObs S s = 1 ↔ ∀ κ : A →* ℤˣ, ∏ v ∈ S, κ (s v) = 1 := by
  rw [globalKottwitzObs_eq_one_iff_forall_char]
  refine ⟨fun h κ ↦ ?_, fun h χ ↦ ?_⟩
  · have h1 : signCharToComplex κ (∏ v ∈ S, s v) = 1 := by
      rw [map_prod]; exact h (signCharToComplex κ)
    rw [← map_prod]; apply Units.ext; change ((κ (∏ v ∈ S, s v) : ℤˣ) : ℤ) = 1
    exact_mod_cast (by simpa [coe_signCharToComplex] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) h1 :
      ((κ (∏ v ∈ S, s v) : ℤ) : ℂ) = 1)
  · obtain ⟨κ, rfl⟩ := (signCharEquivComplexChar h2).surjective χ
    have h1 : κ (∏ v ∈ S, s v) = 1 := by rw [map_prod]; exact h κ
    rw [← map_prod]; apply Units.ext; change (signCharToComplex κ (∏ v ∈ S, s v) : ℂ) = 1
    rw [coe_signCharToComplex, h1]; simp

/-- **Kottwitz Product Formula & Obstruction Theorem** (Kottwitz 1982; Labesse 2011, §2):
under Hilbert reciprocity $\prod_{v \in S} \omega_v(\iota_v(x)) = 1$ for all $x \in F^\times$,
every global diagonal tuple $(d_1, \dots, d_n)$ whose local sign tuples lie in `SignNormKernel n`
has $\mathrm{obs} = 1$ and trivial global pairing against every $\kappa$ and subset $I$. -/
theorem globalKottwitzObs_eq_one_of_hilbertReciprocity
    {V G : Type*} [CommGroup G] {Q : V → Type*} [∀ v, CommGroup (Q v)]
    (S : Finset V) (loc : ∀ v, G →* Q v) (ω : ∀ v, Q v →* ℤˣ)
    (hHilb : ∀ x : G, ∏ v ∈ S, ω v (loc v x) = 1)
    {n : ℕ} (d : Fin n → G) (hker : ∀ v, ∏ i : Fin n, ω v (loc v (d i)) = 1) :
    let locVec : V → SignNormKernel n := fun v ↦ ⟨fun i ↦ ω v (loc v (d i)), hker v⟩
    globalKottwitzObs S locVec = 1 ∧
      (∀ κ : SignNormKernel n →* ℤˣ, ∏ v ∈ S, κ (locVec v) = 1) ∧
      (∀ I : Finset (Fin n), ∏ v ∈ S, ∏ i ∈ I, ω v (loc v (d i)) = 1) := by
  intro locVec
  have hobs : globalKottwitzObs S locVec = 1 := by
    apply Subtype.ext; funext i; rw [globalKottwitzObs]
    let ev : SignNormKernel n →* ℤˣ := ⟨⟨fun s ↦ s.1 i, rfl⟩, fun _ _ ↦ rfl⟩
    rw [show (∏ v ∈ S, locVec v).1 i = ∏ v ∈ S, (locVec v).1 i from map_prod ev locVec S]
    exact hHilb (d i)
  refine ⟨hobs, fun κ ↦ by rw [← map_prod, show ∏ v ∈ S, locVec v = 1 from hobs, map_one],
    fun I ↦ by change ∏ v ∈ S, subsetEndoscopicChar I (locVec v) = 1
               rw [← map_prod, show ∏ v ∈ S, locVec v = 1 from hobs, map_one]⟩

/-- **Exact Global Stabilization over $\ker(\mathrm{obs})$** (Kottwitz 1986; Labesse 2011, §3):
the sum of global adelic orbital products over $\ker(\mathrm{obs}) = \{s \mid \prod_v s_v = 1\}$
equals the average over $\kappa \in \mathfrak{K}$ of the product of local $\kappa$-orbital sums. -/
theorem global_stabilization_sum_ker_obs
    {V A : Type*} [Fintype V] [DecidableEq V] [CommGroup A] [Fintype A] [DecidableEq A]
    (O : V → A → ℂ) :
    (∑ s ∈ Finset.univ.filter (fun s : V → A ↦ globalKottwitzObs Finset.univ s = 1),
      ∏ v : V, O v (s v)) =
    (Fintype.card A : ℂ)⁻¹ *
      ∑ κ ∈ kottwitzDualFinset A, ∏ v : V, kappaOrbitSum id (O v) κ := by
  have hcard_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : (∑ κ ∈ kottwitzDualFinset A, ∏ v : V, kappaOrbitSum id (O v) κ) =
      ∑ s : V → A, (∑ κ ∈ kottwitzDualFinset A, (κ (globalKottwitzObs Finset.univ s) : ℂ)) *
        ∏ v : V, O v (s v) := by
    calc _ = ∑ κ ∈ kottwitzDualFinset A, ∑ s : V → A, ∏ v : V, (κ (s v) : ℂ) * O v (s v) :=
            Finset.sum_congr rfl fun _ _ ↦ by simp only [kappaOrbitSum, id_eq, Fintype.prod_sum]
      _ = ∑ s : V → A, ∑ κ ∈ kottwitzDualFinset A,
            (κ (globalKottwitzObs Finset.univ s) : ℂ) * ∏ v : V, O v (s v) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
            rw [Finset.prod_mul_distrib, globalKottwitzObs, map_prod]
            congr 1; exact (map_prod (Units.coeHom ℂ) (fun v ↦ κ (s v)) Finset.univ).symm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hexp, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_dual_char_eq_ite]; split_ifs with hs
  · rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  · simp

/-- **Kottwitz-Sign Compatibility of Global Stabilization**: rescaling local orbital integrals by
signs $e_v \in \mathbb{Z}^\times$ with $\prod_v e_v = 1$ preserves the global stabilization sum. -/
theorem global_stabilization_kottwitzRescale
    {V A : Type*} [Fintype V] [DecidableEq V] [CommGroup A] [Fintype A] [DecidableEq A]
    (e : V → ℤˣ) (he : ∏ v : V, e v = 1) (O : V → A → ℂ) :
    (Fintype.card A : ℂ)⁻¹ *
      ∑ κ ∈ kottwitzDualFinset A,
        ∏ v : V, kappaOrbitSum id (fun a ↦ kottwitzRescale (e v) (O v a)) κ =
    ∑ s ∈ Finset.univ.filter (fun s : V → A ↦ globalKottwitzObs Finset.univ s = 1),
      ∏ v : V, O v (s v) := by
  rw [← global_stabilization_sum_ker_obs]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [prod_kottwitzRescale, he, kottwitzRescale_one]

end GlobalKottwitzObstruction

/-! ### 5. Concrete $\mathrm{U}(2)$ vs. $\mathrm{U}(1, 1)$ Realizations and Sharpness -/

section ConcreteRealizationsAndSharpness

/-- Complex conjugation on $\mathbb{C}$ packaged as an involutive `RingEquiv`. -/
def complexConjRingEquiv : ℂ ≃+* ℂ :=
  { toFun := starRingEnd ℂ, invFun := starRingEnd ℂ, left_inv := Complex.conj_conj,
    right_inv := Complex.conj_conj, map_mul' := map_mul _, map_add' := map_add _ }

/-- Complex conjugation `complexConjRingEquiv` is involutive. -/
theorem complexConjRingEquiv_involutive : Function.Involutive complexConjRingEquiv :=
  Complex.conj_conj

/-- The unit $i \in \mathbb{C}^\times$. -/
def complexIUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- Swap matrix $w = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ in
$\mathrm{GL}_2(\mathbb{C})$. -/
def swapMatrixGL2C : GL (Fin 2) ℂ :=
  { val := Matrix.of ![![0, 1], ![1, 0]], inv := Matrix.of ![![0, 1], ![1, 0]],
    val_inv := Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    inv_val := Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }

private lemma diag_i_neg_i_mem_sigmaUnitary (j : Fin 2 → ℂˣ) :
    diagonalGL ![complexIUnit, -complexIUnit] ∈
      sigmaUnitaryGroup complexConjRingEquiv (diagonalGL j) ∧
    diagonalGL ![-complexIUnit, complexIUnit] ∈
      sigmaUnitaryGroup complexConjRingEquiv (diagonalGL j) := by
  refine ⟨?_, ?_⟩ <;> rw [diagonalGL_mem_sigmaUnitaryGroup_diagonal_iff] <;>
    intro k <;> fin_cases k <;> simp [complexConjRingEquiv, complexIUnit]

private lemma swapMatrixGL2C_conj_diag_i_neg_i :
    swapMatrixGL2C * diagonalGL ![complexIUnit, -complexIUnit] * swapMatrixGL2C⁻¹ =
      diagonalGL ![-complexIUnit, complexIUnit] := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  change ((Matrix.of ![![(0 : ℂ), 1], ![1, 0]] *
      (diagonalGL ![complexIUnit, -complexIUnit]).val) *
      Matrix.of ![![(0 : ℂ), 1], ![1, 0]]) i j =
    (diagonalGL ![-complexIUnit, complexIUnit]).val i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_diagonalGL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma swapMatrixGL2C_transport_diagonal (a b : ℂˣ) :
    (transportHermitianForm complexConjRingEquiv (diagonalGL ![a, b]) swapMatrixGL2C).val =
      Matrix.diagonal ![(b : ℂ), (a : ℂ)] := by
  rw [coe_transportHermitianForm]; refine Matrix.ext fun i j ↦ ?_
  change (((Matrix.of ![![(0 : ℂ), 1], ![1, 0]]).map complexConjRingEquiv)ᵀ *
      (diagonalGL ![a, b]).val * Matrix.of ![![(0 : ℂ), 1], ![1, 0]]) i j =
    Matrix.diagonal ![(b : ℂ), (a : ℂ)] i j
  fin_cases i <;> fin_cases j <;> simp [coe_diagonalGL, Matrix.mul_apply, Fin.sum_univ_two]

/-- Over $\mathbb{C}/\mathbb{R}$, $-1 \notin N_{\mathbb{C}/\mathbb{R}}(\mathbb{C}^\times)$. -/
theorem neg_one_notMem_complexNormSubgroup :
    (-1 : (sigmaFixedSubfield complexConjRingEquiv)ˣ) ∉
      sigmaNormSubgroup complexConjRingEquiv complexConjRingEquiv_involutive := by
  rw [mem_sigmaNormSubgroup_iff]; rintro ⟨u, hu⟩
  have hre := congrArg Complex.re hu
  change ((u : ℂ) * (starRingEnd ℂ) (u : ℂ)).re = (-1 : ℂ).re at hre
  simp at hre; nlinarith [sq_nonneg (u : ℂ).re, sq_nonneg (u : ℂ).im]

/-- **Concrete Realization in Indefinite $\mathrm{U}(1, 1)$**: $\gamma_1 = \mathrm{diag}(i, -i)$
and $\gamma_2 = \mathrm{diag}(-i, i)$ in $\mathrm{U}(1, 1)$ ($J_{1,1} = \mathrm{diag}(1, -1)$)
have Weyl discriminant $4 \neq 0$, are **stably conjugate** via `swapMatrixGL2C` with transported
form $H_w = \mathrm{diag}(-1, 1)$, and are **NOT rationally conjugate** in $\mathrm{U}(1, 1)$. -/
theorem u11_diag_i_neg_i_stably_not_rationally_conj :
    let σ := complexConjRingEquiv
    let J11 : GL (Fin 2) ℂ := diagonalGL ![(1 : ℂˣ), (-1 : ℂˣ)]
    let lam1 : Fin 2 → ℂˣ := ![complexIUnit, -complexIUnit]
    let lam2 : Fin 2 → ℂˣ := ![-complexIUnit, complexIUnit]
    glWeylDisc (diagonalGL lam1) = 4 ∧
      ∃ (h1 : diagonalGL lam1 ∈ sigmaUnitaryGroup σ J11)
        (h2 : diagonalGL lam2 ∈ sigmaUnitaryGroup σ J11),
        IsStablyConj σ J11 ⟨diagonalGL lam1, h1⟩ ⟨diagonalGL lam2, h2⟩ ∧
          (swapMatrixGL2C * diagonalGL lam1 * swapMatrixGL2C⁻¹ = diagonalGL lam2 ∧
            (transportHermitianForm σ J11 swapMatrixGL2C).val = Matrix.diagonal ![-1, 1]) ∧
          ¬ IsRationallyConj σ J11 ⟨diagonalGL lam1, h1⟩ ⟨diagonalGL lam2, h2⟩ := by
  intro σ J11 lam1 lam2
  have hdisc : glWeylDisc (diagonalGL lam1) = 4 := by
    rw [glWeylDisc_diagonalGL, torusWeylDisc_two]
    have hi0 : (((lam1 0)⁻¹ : ℂˣ) : ℂ) = -Complex.I := by
      rw [Units.val_inv_eq_inv_val]; exact inv_eq_of_mul_eq_one_right (by simp [lam1, complexIUnit])
    have hi1 : (((lam1 1)⁻¹ : ℂˣ) : ℂ) = Complex.I := by
      rw [Units.val_inv_eq_inv_val]; exact inv_eq_of_mul_eq_one_right (by simp [lam1, complexIUnit])
    rw [hi0, hi1]
    change (1 - Complex.I * Complex.I) * (1 - (-Complex.I) * (-Complex.I)) = 4
    ring_nf; simp [Complex.I_sq]; norm_num
  obtain ⟨h1, h2⟩ := diag_i_neg_i_mem_sigmaUnitary ![(1 : ℂˣ), (-1 : ℂˣ)]
  have hconj := swapMatrixGL2C_conj_diag_i_neg_i
  have hHw : (transportHermitianForm σ J11 swapMatrixGL2C).val = Matrix.diagonal ![-1, 1] := by
    simpa [σ, J11] using swapMatrixGL2C_transport_diagonal (1 : ℂˣ) (-1 : ℂˣ)
  have hnotrat : ¬ IsRationallyConj σ J11 ⟨diagonalGL lam1, h1⟩ ⟨diagonalGL lam2, h2⟩ := by
    have hj : ∀ k : Fin 2, σ ((![(1 : ℂˣ), (-1 : ℂˣ)] k) : ℂ) = (![(1 : ℂˣ), (-1 : ℂˣ)] k : ℂ) :=
      fun k ↦ by fin_cases k <;> simp [σ, complexConjRingEquiv]
    have hlam_inj : Function.Injective lam1 := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        exfalso
        have hI := congrArg (fun u : ℂˣ ↦ (u : ℂ).im) hab
        simp [lam1, complexIUnit] at hI; norm_num at hI
    intro hrat
    have hgw : swapMatrixGL2C * diagonalGL lam1 * swapMatrixGL2C⁻¹ ∈ sigmaUnitaryGroup σ J11 :=
      hconj ▸ h2
    have h0' := congrArg (fun x : diagKottwitzKernel σ complexConjRingEquiv_involutive 2 ↦ x.1 0) <|
      (diagKottwitzInv_eq_one_iff_isRationallyConj σ complexConjRingEquiv_involutive
        hj hlam_inj h1 hgw).mpr (by convert hrat using 1; exact Subtype.ext hconj)
    rw [diagKottwitzInv_apply, OneMemClass.coe_one, Pi.one_apply, QuotientGroup.eq_one_iff] at h0'
    have hr0 := diagHermitianRatio_mul_j_eq σ complexConjRingEquiv_involutive
      hj hlam_inj h1 swapMatrixGL2C hgw 0
    rw [hHw] at hr0
    rw [show diagHermitianRatio σ complexConjRingEquiv_involutive
      hj hlam_inj h1 swapMatrixGL2C hgw 0 = -1 from
      Units.ext <| Subtype.ext <| by simpa using hr0] at h0'
    exact neg_one_notMem_complexNormSubgroup h0'
  exact ⟨hdisc, h1, h2, ⟨swapMatrixGL2C, hconj⟩, ⟨hconj, hHw⟩, hnotrat⟩

/-- **Concrete Realization in Definite $\mathrm{U}(2)$**: $\gamma_1 = \mathrm{diag}(i, -i)$ and
$\gamma_2 = \mathrm{diag}(-i, i)$ ARE rationally conjugate in definite $\mathrm{U}(2)$
($J = I_2$), since `swapMatrixGL2C` lies in $\mathrm{U}(2)$. -/
theorem u2_diag_i_neg_i_rationally_conj :
    let σ := complexConjRingEquiv
    let J2 : GL (Fin 2) ℂ := diagonalGL ![(1 : ℂˣ), (1 : ℂˣ)]
    let lam1 : Fin 2 → ℂˣ := ![complexIUnit, -complexIUnit]
    let lam2 : Fin 2 → ℂˣ := ![-complexIUnit, complexIUnit]
    ∃ (h1 : diagonalGL lam1 ∈ sigmaUnitaryGroup σ J2)
      (h2 : diagonalGL lam2 ∈ sigmaUnitaryGroup σ J2),
      swapMatrixGL2C ∈ sigmaUnitaryGroup σ J2 ∧
        IsRationallyConj σ J2 ⟨diagonalGL lam1, h1⟩ ⟨diagonalGL lam2, h2⟩ := by
  intro σ J2 lam1 lam2
  obtain ⟨h1, h2⟩ := diag_i_neg_i_mem_sigmaUnitary ![(1 : ℂˣ), (1 : ℂˣ)]
  have hw : swapMatrixGL2C ∈ sigmaUnitaryGroup σ J2 := by
    rw [← transportHermitianForm_eq_self_iff, Units.ext_iff,
      swapMatrixGL2C_transport_diagonal (1 : ℂˣ) (1 : ℂˣ), coe_diagonalGL]
    congr 1; funext k; fin_cases k <;> rfl
  exact ⟨h1, h2, hw, ⟨⟨swapMatrixGL2C, hw⟩, Subtype.ext swapMatrixGL2C_conj_diag_i_neg_i⟩⟩

/-- **Sharpness 1 (Determinant / Discriminant Condition)**: dropping $\prod d_i \in N(E^\times)$
makes Hermitian congruence impossible ($I_2$ is not congruent to $\mathrm{diag}(1, -1)$) and
breaks complementary-block duality $\kappa_I = \kappa_{I^c}$. -/
theorem sharpness_discriminant_condition_necessary :
    (∀ g : GL (Fin 2) ℂ,
      (transportHermitianForm complexConjRingEquiv 1 g).val ≠ Matrix.diagonal ![1, -1]) ∧
    ∃ (s : Fin 2 → ℤˣ) (I : Finset (Fin 2)), (∏ i ∈ I, s i) ≠ ∏ i ∈ Iᶜ, s i := by
  refine ⟨fun g hg ↦ ?_, ![(1 : ℤˣ), (-1 : ℤˣ)], {0}, ?_⟩
  · have hdet := det_transportHermitianForm complexConjRingEquiv 1 g
    rw [hg, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Matrix.det_one,
      one_mul, mul_one] at hdet
    have hre := congrArg Complex.re hdet
    change (-1 : ℂ).re = ((starRingEnd ℂ) g.val.det * g.val.det).re at hre
    simp at hre; nlinarith [sq_nonneg g.val.det.re, sq_nonneg g.val.det.im]
  · rw [show ({0} : Finset (Fin 2))ᶜ = {1} by ext i; fin_cases i <;> simp]; simp

/-- **Sharpness 2 (Hilbert Reciprocity Necessary)**: dropping global Hilbert reciprocity produces
a global tuple whose global Kottwitz obstruction equals $-1 \neq 1$. -/
theorem sharpness_hilbert_reciprocity_necessary :
    ∃ (ω : Fin 2 → ℤˣ →* ℤˣ) (d : Fin 2 → ℤˣ),
      (∏ v : Fin 2, ω v (-1) = -1) ∧
      (∀ v : Fin 2, ∏ i : Fin 2, ω v (d i) = 1) ∧
      (∏ v : Fin 2, ∏ i ∈ ({0} : Finset (Fin 2)), ω v (d i)) = -1 := by
  refine ⟨fun v ↦ if v = 0 then MonoidHom.id ℤˣ else 1, ![-1, -1],
    by simp [Fin.prod_univ_two], fun v ↦ by fin_cases v <;> simp [Fin.prod_univ_two],
    by simp [Fin.prod_univ_two]⟩

/-- **Sharpness 3 (Regularity Necessary for Diagonal Centralizer Rigidity)**: for the non-regular
element $I_2 = \mathrm{diag}(1, 1)$ (`glWeylDisc 1 = 0`), `swapMatrixGL2C` lies in its centralizer
yet is not diagonal. -/
theorem sharpness_regularity_necessary_for_diagonal_centralizer :
    glWeylDisc (diagonalGL ![(1 : ℂˣ), (1 : ℂˣ)]) = 0 ∧
      swapMatrixGL2C ∈ glCentralizer (diagonalGL ![(1 : ℂˣ), (1 : ℂˣ)]) ∧
      ¬ ∃ t : Fin 2 → ℂˣ, swapMatrixGL2C = diagonalGL t := by
  refine ⟨by rw [glWeylDisc_diagonalGL, torusWeylDisc_two]; simp, ?_, ?_⟩
  · rw [mem_glCentralizer_iff,
      show diagonalGL ![(1 : ℂˣ), (1 : ℂˣ)] = 1 from Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [coe_diagonalGL], mul_one, one_mul]
  · rintro ⟨t, ht⟩
    have h01 := congrFun (congrFun (congrArg (fun M : GL (Fin 2) ℂ ↦ M.val) ht) 0) 1
    simp [swapMatrixGL2C, coe_diagonalGL] at h01

/-- **Sharpness 4 (Archimedean Signature Obstruction)**: over $\mathbb{C}/\mathbb{R}$,
$([-1], [-1]) \in \mathrm{diagKottwitzKernel}$ yet is NOT Hermitian-congruent to $I_2$, showing
the non-archimedean Landherr hypothesis is necessary for surjectivity onto `diagKottwitzKernel`. -/
theorem sharpness_archimedean_signature_obstruction :
    let σ := complexConjRingEquiv
    let qNeg : Fin 2 → (sigmaFixedSubfield σ)ˣ ⧸
        sigmaNormSubgroup σ complexConjRingEquiv_involutive := fun _ ↦ QuotientGroup.mk (-1)
    qNeg ∈ diagKottwitzKernel σ complexConjRingEquiv_involutive 2 ∧
      ¬ IsDiagHermitianCongruentClass σ complexConjRingEquiv_involutive
          ![(1 : ℂˣ), (1 : ℂˣ)] qNeg := by
  intro σ qNeg
  refine ⟨?_, ?_⟩
  · rw [mem_diagKottwitzKernel_iff, Fin.prod_univ_two]
    change QuotientGroup.mk (-1) * QuotientGroup.mk (-1) = 1
    rw [← QuotientGroup.mk_mul]; simp
  · rintro ⟨d, g, hd, hgH⟩
    have h0 := hd 0
    rw [QuotientGroup.eq, mem_sigmaNormSubgroup_iff] at h0; rcases h0 with ⟨u, hu⟩
    have hd_re : ((d 0 : sigmaFixedSubfield σ) : ℂ).re < 0 := by
      have hd0_ne : ((d 0 : sigmaFixedSubfield σ) : ℂ) ≠ 0 :=
        fun hz ↦ (d 0).ne_zero (Subtype.ext hz)
      have hmul : ((d 0 : sigmaFixedSubfield σ) : ℂ) * ((u : ℂ) * σ (u : ℂ)) = -1 := by
        rw [Units.val_mul, Subfield.coe_mul, coe_fixedSubfield_unit_inv] at hu
        rw [show (u : ℂ) * σ (u : ℂ) = ((d 0 : sigmaFixedSubfield σ) : ℂ)⁻¹ * (-1) by
          simpa using hu]; field_simp [hd0_ne]
      have hre_m := congrArg Complex.re hmul
      rw [(Complex.conj_eq_iff_re.mp (d 0 : sigmaFixedSubfield σ).2).symm,
        show (u : ℂ) * σ (u : ℂ) = (Complex.normSq (u : ℂ) : ℂ) from Complex.mul_conj _,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre_m
      nlinarith [Complex.normSq_pos.mpr u.ne_zero]
    have h00 := congrArg Complex.re (congrFun (congrFun hgH 0) 0)
    rw [coe_transportHermitianForm, show (diagonalGL ![(1 : ℂˣ), (1 : ℂˣ)]).val = 1 from
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [coe_diagonalGL],
      Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp only [Matrix.transpose_apply, Matrix.map_apply, Complex.add_re, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, Units.val_one, mul_one] at h00
    have hterm : ∀ k : Fin 2, 0 ≤ (σ (g.val k 0) * g.val k 0).re := fun k ↦ by
      change 0 ≤ ((starRingEnd ℂ) (g.val k 0) * g.val k 0).re
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    linarith [hterm 0, hterm 1]

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
