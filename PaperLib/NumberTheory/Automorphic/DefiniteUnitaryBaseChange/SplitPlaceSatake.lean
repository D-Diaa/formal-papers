/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.IsobaricContragredientDual
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedOrbitalTransfer
public import PaperLib.NumberTheory.Automorphic.SphericalSatake.SchubertCosets

import PaperLib.NumberTheory.Automorphic.SphericalSatake.CartanTranspose
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.FiniteAdele
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split-Place Unitary Involution, Hyperspecial Preservation, and Adelic Realization

At a finite place $v$ of the maximal totally real subfield $E^+$ of a CM number field $E$ that
splits as $v = w \bar{w}$ ($w \neq \bar{w}$) in $E$, the semilocal completion decomposes as
$E \otimes_{E^+} E^+_v \simeq E_w \times E_{\bar{w}}$ with complex conjugation swapping the two
factors, and the ambient general linear group $\mathrm{GL}_n(E \otimes_{E^+} E^+_v) \simeq
\mathrm{GL}_n(E_w) \times \mathrm{GL}_n(E_{\bar{w}})$ carries the twisted split involution
$\vartheta_J(g_1, g_2) = ((J^{\mathsf{T}})^{-1} (g_2^{-1})^{\mathsf{T}} J^{\mathsf{T}},\,
J^{-1} (g_1^{-1})^{\mathsf{T}} J)$ whose fixed-point subgroup
$U^{\mathrm{split}}(J) = \{(g_1, g_2) \mid g_1^{\mathsf{T}} J g_2 = J\}$ identifies with
$\mathrm{GL}_n(E_w)$ via first-factor projection (Rogawski 1990, §2.1; Labesse 2011, §2.5 & §4.3;
Mínguez 2011).

This module develops three unconditional foundations under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Split semilocal involution and fixed-point unitary isomorphism**: for any commutative ring $R$
   and invertible matrix $J \in \mathrm{GL}_n(R)$, constructs `splitUnitaryCompanion J`
   ($g \mapsto J^{-1} (g^{-1})^{\mathsf{T}} J$) and the strictly involutive group automorphism
   `splitUnitaryInvolution J` on $\mathrm{GL}_n(R) \times \mathrm{GL}_n(R)$, proves conjugacy
   between companions attached to arbitrary forms $J_1, J_2$ (and in particular to the anti-diagonal
   Cartan–Weyl companion at $w_0 = \mathrm{permGL}\,\mathrm{Fin.revPerm}$), characterizes its
   fixed-point subgroup `splitUnitarySubgroup J` by $g_1^{\mathsf{T}} J g_2 = J$, constructs the
   first- and second-factor isomorphisms `splitUnitaryEquivGL J` and `splitUnitarySndEquivGL J`,
   upgrades `splitUnitaryEquivGL J` to a topological homeomorphism `splitUnitaryHomeomorphGL J`
   over any topological ring $R$, and connects `splitUnitarySubgroup J` with
   `UnitarySimilitude.U` over `UnitarySimilitude.SwapProd R`.
2. **CM split-place completion realization and hyperspecial preservation**: proves that whenever
   $J \in K_v = \mathrm{GL}_n(\mathcal{O}_{F_v})$ is unramified, `splitUnitaryEquivGL J` restricts
   to a topological group isomorphism `splitUnitaryHyperspecialEquiv` between
   `splitUnitarySubgroup J ∩ (K_v × K_v)` and $K_v$ (establishing compactness of the split
   hyperspecial subgroup). For a CM field $E$ and a split prime $w \neq \bar{w}$, constructs the
   isometric completion equivalence `cmSplitLocalRingEquiv E w : E_w ≃+* E_{\bar{w}}`, the
   injective semilocal adelic product embedding `cmSplitPairAdelicHom`, proves that entrywise
   adelic CM conjugation intertwines the two factors $(E_w, E_{\bar{w}})$, and embeds
   `splitUnitarySubgroup J` into $\mathrm{GL}_n(\mathbb{A}_E)$ at $(w, \bar{w})$.
3. **Concrete rank-$2$ realizations and hypothesis-sharpness counterexamples**: constructs an
   explicit non-abelian rank-$2$ realization in `splitUnitarySubgroup` over $\mathbb{Z}[i]$
   (`GaussianInt`), proves that for every number field $F$, finite place $v$, rank $n \ge 2$, and
   non-unramified diagonal form $J = \mathrm{diag}(\varpi_v, 1, \dots, 1) \notin K_v$ the image of
   $K_v$ under $g_1 \mapsto J^{-1} (g_1^{-1})^{\mathsf{T}} J$ leaves $K_v$, and proves sharpness
   of the split-prime hypothesis $w \neq \bar{w}$.

## Main definitions

* `splitUnitaryCompanion`, `splitUnitaryInvolution`, `splitUnitaryInvolutionHomeomorph`,
  `splitUnitarySubgroup`, `splitUnitaryEquivGL`, `splitUnitarySndEquivGL`,
  `splitUnitaryHomeomorphGL`, `splitUnitaryEquivSwapProdU`.
* `splitUnitaryHyperspecialSubgroup`, `splitUnitaryHyperspecialEquiv`,
  `splitUnitaryHyperspecialHomeomorph`, `cmSplitLocalRingEquiv`, `cmSplitLocalGLEquiv`,
  `cmSplitPairAdelicHom`, `cmSplitUnitaryAdelicHom`.

## Main results

* `splitUnitaryCompanion_eq_conj`, `splitUnitaryCompanion_eq_conj_revPerm`,
  `splitUnitaryInvolution_involutive`, `mem_splitUnitarySubgroup_iff_bilinear`,
  `det_mul_eq_one_of_mem_splitUnitarySubgroup`, `isClosed_splitUnitarySubgroup`,
  `uHermSwapProdMulEquiv_splitUnitaryEquivSwapProdU`.
* `splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff`,
  `mem_splitUnitaryHyperspecialSubgroup_iff_fst`, `isCompact_splitUnitaryHyperspecialSubgroup`,
  `adeleCMConj_glOfAdicCompletion_eq_cmSplitLocalGLEquiv`, `cmSplitPairAdelicHom_injective`,
  `adeleCMConj_cmSplitPairAdelicHom`, `cmSplitUnitaryAdelicHom_injective`.
* `splitUnitary_rankTwo_unipotent_realization`, `splitUnitary_gaussianInt_rankTwo_nonabelian`,
  `exists_splitUnitary_companion_not_mem_hyperspecial_of_uniformizerDiag`,
  `exists_splitUnitary_rankTwo_nonUnramified_fails_hyperspecial`,
  `exists_splitPlace_not_commute_of_eq_prime`.

## References

* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011),
  ISBN 978-2-85629-304-1, §2.5 & §4.3.
* A. Mínguez, *Unramified representations of unitary groups*, in *On the stabilization of the trace
  formula*, Vol. 1, International Press, Somerville, MA (2011), ISBN 978-1-57146-227-5, 389–410.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies **123**, Princeton University Press (1990), ISBN 978-0-691-08586-9, §2.1.

## Tags

split unitary group, twisted involution, hyperspecial subgroup, CM field, base change
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Topology
open TauCeti TauCeti.GlobalNumberFields
open PaperLib.NumberTheory.Automorphic.SphericalSatake
open scoped AdicCompletionExtension BigOperators MatrixGroups NumberField
open scoped RestrictedProduct TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### Section 1: Split Semilocal Involution and Fixed-Point Unitary Group -/

section SplitInvolutionAndGroup

private lemma transposeGL_eq_glTranspose {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    transposeGL g = glTranspose g := by
  apply Units.ext
  rw [coe_transposeGL, coe_glTranspose]

private lemma transposeGL_mul_rev {n : ℕ} {R : Type*} [CommRing R] (a b : GL (Fin n) R) :
    transposeGL (a * b) = transposeGL b * transposeGL a := by
  rw [transposeGL_eq_glTranspose, transposeGL_eq_glTranspose, transposeGL_eq_glTranspose]
  exact glTranspose_mul a b

private lemma transposeGL_one_eq {n : ℕ} {R : Type*} [CommRing R] :
    transposeGL (1 : GL (Fin n) R) = 1 := by
  apply Units.ext
  change (transposeGL (1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1
  rw [coe_transposeGL]
  exact Matrix.transpose_one

private lemma transposeGL_inv_eq {n : ℕ} {R : Type*} [CommRing R] (a : GL (Fin n) R) :
    transposeGL a⁻¹ = (transposeGL a)⁻¹ :=
  (inv_eq_of_mul_eq_one_right <| by
    rw [← transposeGL_mul_rev a⁻¹ a, inv_mul_cancel, transposeGL_one_eq]).symm

private lemma continuous_transposeGL {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    Continuous (transposeGL (n := n) (R := R)) := by
  have heq : (transposeGL (n := n) (R := R)) = glTranspose := funext transposeGL_eq_glTranspose
  rw [heq]
  exact continuous_glTranspose

private lemma splitCompanion_left_inv {n : ℕ} {R : Type*} [CommRing R] (J g : GL (Fin n) R) :
    (transposeGL J)⁻¹ * transposeGL (J⁻¹ * transposeGL g⁻¹ * J)⁻¹ * transposeGL J = g := by
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, transposeGL_mul_rev, transposeGL_mul_rev]
  simp only [transposeGL_inv_eq, transposeGL_transposeGL, inv_inv]
  group

private lemma splitCompanion_right_inv {n : ℕ} {R : Type*} [CommRing R] (J g : GL (Fin n) R) :
    J⁻¹ * transposeGL ((transposeGL J)⁻¹ * transposeGL g⁻¹ * transposeGL J)⁻¹ * J = g := by
  have h := splitCompanion_left_inv (transposeGL J) g
  rwa [transposeGL_transposeGL] at h

/-- **Split unitary companion automorphism** $\phi_J : \mathrm{GL}_n(R) \simeq_* \mathrm{GL}_n(R)$
attached to $J \in \mathrm{GL}_n(R)$, sending $g \mapsto J^{-1} (g^{-1})^{\mathsf{T}} J$, with
inverse $\phi_{J^{\mathsf{T}}}(g) = (J^{\mathsf{T}})^{-1} (g^{-1})^{\mathsf{T}} J^{\mathsf{T}}$.
-/
def splitUnitaryCompanion {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R) :
    GL (Fin n) R ≃* GL (Fin n) R where
  toFun g := J⁻¹ * transposeGL g⁻¹ * J
  invFun g := (transposeGL J)⁻¹ * transposeGL g⁻¹ * transposeGL J
  left_inv := splitCompanion_left_inv J
  right_inv := splitCompanion_right_inv J
  map_mul' a b := by
    rw [_root_.mul_inv_rev, transposeGL_mul_rev]
    group

/-- Underlying matrix formula for `splitUnitaryCompanion J g`:
$J^{-1} (g^{-1})^{\mathsf{T}} J$. -/
theorem coe_splitUnitaryCompanion {n : ℕ} {R : Type*} [CommRing R] (J g : GL (Fin n) R) :
    (splitUnitaryCompanion J g : Matrix (Fin n) (Fin n) R) =
      (J⁻¹ : GL (Fin n) R).val * (g⁻¹ : GL (Fin n) R).valᵀ * J.val := by
  change (J⁻¹ * transposeGL g⁻¹ * J).val = _
  rw [Units.val_mul, Units.val_mul, coe_transposeGL]

/-- Underlying matrix formula for `(splitUnitaryCompanion J g)⁻¹`:
$J^{-1} g^{\mathsf{T}} J$. -/
theorem coe_inv_splitUnitaryCompanion {n : ℕ} {R : Type*} [CommRing R] (J g : GL (Fin n) R) :
    (((splitUnitaryCompanion J g)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (J⁻¹ : GL (Fin n) R).val * g.valᵀ * J.val := by
  rw [← map_inv, coe_splitUnitaryCompanion, inv_inv]

/-- Explicit inverse identity `(splitUnitaryCompanion J).symm =
splitUnitaryCompanion (transposeGL J)`. -/
theorem splitUnitaryCompanion_symm_eq {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R) :
    (splitUnitaryCompanion J).symm = splitUnitaryCompanion (transposeGL J) := by
  ext g
  rfl

/-- Exact two-sided cancellation $\phi_{J^{\mathsf{T}}}(\phi_J(g)) = g$ for arbitrary
$J \in \mathrm{GL}_n(R)$. -/
@[simp]
theorem splitUnitaryCompanion_transposeGL_apply {n : ℕ} {R : Type*} [CommRing R]
    (J g : GL (Fin n) R) :
    splitUnitaryCompanion (transposeGL J) (splitUnitaryCompanion J g) = g :=
  (splitUnitaryCompanion J).left_inv g

/-- When $J$ is symmetric (`J.valᵀ = J.val`), `splitUnitaryCompanion J` is involutive. -/
theorem splitUnitaryCompanion_involutive_of_symm {n : ℕ} {R : Type*} [CommRing R]
    {J : GL (Fin n) R} (hJ : J.valᵀ = J.val) :
    Function.Involutive (splitUnitaryCompanion J) := by
  intro g
  have htr : transposeGL J = J := Units.ext (by rw [coe_transposeGL, hJ])
  simpa only [htr] using splitUnitaryCompanion_transposeGL_apply J g

/-- At $J = 1$, `splitUnitaryCompanion 1 g = transposeGL g⁻¹`. -/
@[simp]
theorem splitUnitaryCompanion_one {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    splitUnitaryCompanion (1 : GL (Fin n) R) g = transposeGL g⁻¹ := by
  change (1 : GL (Fin n) R)⁻¹ * transposeGL g⁻¹ * 1 = transposeGL g⁻¹
  simp

private lemma permGL_rev_sq {n : ℕ} {R : Type*} [CommRing R] :
    (permGL (Fin.revPerm : Equiv.Perm (Fin n)) : GL (Fin n) R) *
      permGL (Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · simp [coe_permGL_apply, Matrix.one_apply, eq_comm]
  · intro l _ hl
    rw [coe_permGL_apply, coe_permGL_apply, Fin.revPerm_apply]
    simp [hl]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma permGL_rev_inv {n : ℕ} {R : Type*} [CommRing R] :
    ((permGL (Fin.revPerm : Equiv.Perm (Fin n)) : GL (Fin n) R)⁻¹) =
      permGL (Fin.revPerm : Equiv.Perm (Fin n)) :=
  inv_eq_of_mul_eq_one_right permGL_rev_sq

/-- **General Conjugacy Between Split Unitary Companions**: for any two invertible forms
$J_1, J_2 \in \mathrm{GL}_n(R)$ and every $g \in \mathrm{GL}_n(R)$,
$\phi_{J_2}(g) = (J_1^{-1} J_2)^{-1} \phi_{J_1}(g) (J_1^{-1} J_2)$. -/
theorem splitUnitaryCompanion_eq_conj {n : ℕ} {R : Type*} [CommRing R]
    (J₁ J₂ g : GL (Fin n) R) :
    splitUnitaryCompanion J₂ g =
      (J₁⁻¹ * J₂)⁻¹ * splitUnitaryCompanion J₁ g * (J₁⁻¹ * J₂) := by
  change J₂⁻¹ * transposeGL g⁻¹ * J₂ =
    (J₁⁻¹ * J₂)⁻¹ * (J₁⁻¹ * transposeGL g⁻¹ * J₁) * (J₁⁻¹ * J₂)
  group

/-- **Conjugacy to the Anti-Diagonal Cartan–Weyl Companion**: for every $J \in \mathrm{GL}_n(R)$
and $g \in \mathrm{GL}_n(R)$, `splitUnitaryCompanion J g` is conjugate by $C_J = w_0 J$ to the
anti-diagonal Cartan–Weyl companion `splitUnitaryCompanion (permGL Fin.revPerm) g`. -/
theorem splitUnitaryCompanion_eq_conj_revPerm {n : ℕ} {R : Type*} [CommRing R]
    (J g : GL (Fin n) R) :
    splitUnitaryCompanion J g =
      (permGL Fin.revPerm * J)⁻¹ *
        splitUnitaryCompanion (permGL (Fin.revPerm : Equiv.Perm (Fin n)) : GL (Fin n) R) g *
        (permGL Fin.revPerm * J) := by
  have h := splitUnitaryCompanion_eq_conj
    (permGL (Fin.revPerm : Equiv.Perm (Fin n)) : GL (Fin n) R) J g
  rwa [permGL_rev_inv] at h

/-- The anti-diagonal Cartan–Weyl companion `splitUnitaryCompanion (permGL Fin.revPerm)` is
involutive. -/
theorem splitUnitaryCompanion_revPerm_involutive {n : ℕ} {R : Type*} [CommRing R] :
    Function.Involutive
      (splitUnitaryCompanion (permGL (Fin.revPerm : Equiv.Perm (Fin n)) : GL (Fin n) R)) := by
  refine splitUnitaryCompanion_involutive_of_symm (Matrix.ext fun i j ↦ ?_)
  rw [Matrix.transpose_apply, coe_permGL_apply, coe_permGL_apply, Fin.revPerm_apply,
    Fin.revPerm_apply]
  have heq : (i = Fin.rev j) ↔ (j = Fin.rev i) :=
    ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp [heq]

/-- Entrywise formula for the anti-diagonal Cartan–Weyl companion:
$(\phi_{w_0}(g))_{i, j} = (g^{-1})_{n - 1 - j, n - 1 - i}$. -/
theorem splitUnitaryCompanion_revPerm_val_apply {n : ℕ} {R : Type*} [CommRing R]
    (g : GL (Fin n) R) (i j : Fin n) :
    (splitUnitaryCompanion (permGL (Fin.revPerm : Equiv.Perm (Fin n)) : GL (Fin n) R) g).val i j =
      (g⁻¹ : GL (Fin n) R).val (Fin.rev j) (Fin.rev i) := by
  rw [coe_splitUnitaryCompanion, permGL_rev_inv, Matrix.mul_apply,
    Finset.sum_eq_single (Fin.rev j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
    · simp [coe_permGL_apply, Fin.revPerm_apply]
    · intro l _ hl
      simp [coe_permGL_apply, Fin.revPerm_apply, hl]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro l _ hl
    have hne : j ≠ Fin.rev l := fun hj ↦ hl (by rw [hj, Fin.rev_rev])
    simp [coe_permGL_apply, Fin.revPerm_apply, hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Action of `splitUnitaryCompanion J` on diagonal matrices:
$\phi_J(\mathrm{diag}(d)) = J^{-1} \mathrm{diag}(d^{-1}) J$. -/
theorem splitUnitaryCompanion_diagonalGL {n : ℕ} {R : Type*} [CommRing R]
    (J : GL (Fin n) R) (d : Fin n → Rˣ) :
    splitUnitaryCompanion J (AutomorphicForm.diagonalGL d) =
      J⁻¹ * AutomorphicForm.diagonalGL (fun j ↦ (d j)⁻¹) * J := by
  have hd_inv : (AutomorphicForm.diagonalGL d)⁻¹ =
      AutomorphicForm.diagonalGL (fun j ↦ (d j)⁻¹) :=
    inv_eq_of_mul_eq_one_right <| Units.ext <| by
      rw [Units.val_mul, AutomorphicForm.coe_diagonalGL, AutomorphicForm.coe_diagonalGL,
        Matrix.diagonal_mul_diagonal]
      simp
  have hd_tr : transposeGL (AutomorphicForm.diagonalGL (fun j ↦ (d j)⁻¹)) =
      AutomorphicForm.diagonalGL (fun j ↦ (d j)⁻¹) :=
    Units.ext <| Matrix.ext fun i j ↦ by
      rw [coe_transposeGL, Matrix.transpose_apply, AutomorphicForm.coe_diagonalGL]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  change J⁻¹ * transposeGL (AutomorphicForm.diagonalGL d)⁻¹ * J = _
  rw [hd_inv, hd_tr]

/-- Determinant inversion under `splitUnitaryCompanion J`:
$\det(\phi_J(g)) = \det(g)^{-1}$ in $R^\times$. -/
@[simp]
theorem det_splitUnitaryCompanion {n : ℕ} {R : Type*} [CommRing R] (J g : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.det (splitUnitaryCompanion J g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change (splitUnitaryCompanion J g).val.det = ((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ).val
  rw [coe_splitUnitaryCompanion, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hJJ : (J⁻¹ : GL (Fin n) R).val.det * J.val.det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have hdet_inv : ((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ).val =
      (g⁻¹ : GL (Fin n) R).val.det := by
    rw [← map_inv Matrix.GeneralLinearGroup.det g]
    rfl
  rw [hdet_inv]
  calc (J⁻¹ : GL (Fin n) R).val.det * (g⁻¹ : GL (Fin n) R).val.det * J.val.det
      = ((J⁻¹ : GL (Fin n) R).val.det * J.val.det) * (g⁻¹ : GL (Fin n) R).val.det := by ring
    _ = (g⁻¹ : GL (Fin n) R).val.det := by rw [hJJ, one_mul]

/-- Continuity of `splitUnitaryCompanion J` over any topological commutative ring $R$. -/
theorem continuous_splitUnitaryCompanion {n : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (J : GL (Fin n) R) :
    Continuous (splitUnitaryCompanion J) :=
  (continuous_const.mul (continuous_transposeGL.comp continuous_inv)).mul continuous_const

/-- **Twisted split semilocal involution** on $\mathrm{GL}_n(R) \times \mathrm{GL}_n(R)$ attached
to an arbitrary invertible matrix $J \in \mathrm{GL}_n(R)$:
$$\vartheta_J(g_1, g_2) = \bigl((J^{\mathsf{T}})^{-1} (g_2^{-1})^{\mathsf{T}} J^{\mathsf{T}},\;
  J^{-1} (g_1^{-1})^{\mathsf{T}} J\bigr).$$
Strictly involutive for every $J \in \mathrm{GL}_n(R)$ without assuming $J^{\mathsf{T}} = J$. -/
def splitUnitaryInvolution {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R) :
    (GL (Fin n) R × GL (Fin n) R) ≃* (GL (Fin n) R × GL (Fin n) R) where
  toFun p := (splitUnitaryCompanion (transposeGL J) p.2, splitUnitaryCompanion J p.1)
  invFun p := (splitUnitaryCompanion (transposeGL J) p.2, splitUnitaryCompanion J p.1)
  left_inv p := Prod.ext (splitUnitaryCompanion_transposeGL_apply J p.1)
    (by simpa only [transposeGL_transposeGL] using
      splitUnitaryCompanion_transposeGL_apply (transposeGL J) p.2)
  right_inv p := Prod.ext (splitUnitaryCompanion_transposeGL_apply J p.1)
    (by simpa only [transposeGL_transposeGL] using
      splitUnitaryCompanion_transposeGL_apply (transposeGL J) p.2)
  map_mul' p q := Prod.ext (map_mul _ p.2 q.2) (map_mul _ p.1 q.1)

/-- Explicit coordinate formula for `splitUnitaryInvolution J (g₁, g₂)`. -/
theorem splitUnitaryInvolution_apply {n : ℕ} {R : Type*} [CommRing R]
    (J g₁ g₂ : GL (Fin n) R) :
    splitUnitaryInvolution J (g₁, g₂) =
      (splitUnitaryCompanion (transposeGL J) g₂, splitUnitaryCompanion J g₁) := by
  rfl

/-- **Strict involutivity of `splitUnitaryInvolution J`** for every $J \in \mathrm{GL}_n(R)$:
$\vartheta_J(\vartheta_J(p)) = p$. -/
@[simp]
theorem splitUnitaryInvolution_involutive {n : ℕ} {R : Type*} [CommRing R]
    (J : GL (Fin n) R) (p : GL (Fin n) R × GL (Fin n) R) :
    splitUnitaryInvolution J (splitUnitaryInvolution J p) = p :=
  (splitUnitaryInvolution J).left_inv p

/-- Self-inversion `(splitUnitaryInvolution J).symm = splitUnitaryInvolution J`. -/
@[simp]
theorem splitUnitaryInvolution_symm_eq {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R) :
    (splitUnitaryInvolution J).symm = splitUnitaryInvolution J := by
  ext p <;> rfl

/-- When $J^{\mathsf{T}} = J$, `splitUnitaryInvolution J` acts symmetrically by
$(g_1, g_2) \mapsto (\phi_J(g_2), \phi_J(g_1))$. -/
theorem splitUnitaryInvolution_of_symm {n : ℕ} {R : Type*} [CommRing R]
    {J : GL (Fin n) R} (hJ : J.valᵀ = J.val) (g₁ g₂ : GL (Fin n) R) :
    splitUnitaryInvolution J (g₁, g₂) =
      (splitUnitaryCompanion J g₂, splitUnitaryCompanion J g₁) := by
  have htr : transposeGL J = J := Units.ext (by rw [coe_transposeGL, hJ])
  rw [splitUnitaryInvolution_apply, htr]

/-- Continuity of `splitUnitaryInvolution J` over any topological commutative ring $R$. -/
theorem continuous_splitUnitaryInvolution {n : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (J : GL (Fin n) R) :
    Continuous (splitUnitaryInvolution J) :=
  ((continuous_splitUnitaryCompanion (transposeGL J)).comp continuous_snd).prodMk
    ((continuous_splitUnitaryCompanion J).comp continuous_fst)

/-- Topological homeomorphism upgrading `splitUnitaryInvolution J` over a topological ring $R$. -/
def splitUnitaryInvolutionHomeomorph {n : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (J : GL (Fin n) R) :
    (GL (Fin n) R × GL (Fin n) R) ≃ₜ (GL (Fin n) R × GL (Fin n) R) where
  toEquiv := (splitUnitaryInvolution J).toEquiv
  continuous_toFun := continuous_splitUnitaryInvolution J
  continuous_invFun := continuous_splitUnitaryInvolution J

/-- Underlying map of `splitUnitaryInvolutionHomeomorph J` agrees with `splitUnitaryInvolution J`.
-/
theorem splitUnitaryInvolutionHomeomorph_apply {n : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (J : GL (Fin n) R)
    (p : GL (Fin n) R × GL (Fin n) R) :
    splitUnitaryInvolutionHomeomorph J p = splitUnitaryInvolution J p := by
  rfl

/-- **Split unitary fixed-point subgroup**
$U^{\mathrm{split}}(J) = \{(g_1, g_2) \in \mathrm{GL}_n(R) \times \mathrm{GL}_n(R) \mid
\vartheta_J(g_1, g_2) = (g_1, g_2)\} = \{(g_1, g_2) \mid g_1^{\mathsf{T}} J g_2 = J\}$. -/
def splitUnitarySubgroup {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R) :
    Subgroup (GL (Fin n) R × GL (Fin n) R) where
  carrier := {p | splitUnitaryInvolution J p = p}
  one_mem' := map_one (splitUnitaryInvolution J)
  mul_mem' {a b} ha hb := by
    change splitUnitaryInvolution J (a * b) = a * b
    rw [map_mul, ha, hb]
  inv_mem' {a} ha := by
    change splitUnitaryInvolution J a⁻¹ = a⁻¹
    rw [map_inv, ha]

/-- Fixed-point membership characterization for `splitUnitarySubgroup J`. -/
theorem mem_splitUnitarySubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    {J : GL (Fin n) R} {p : GL (Fin n) R × GL (Fin n) R} :
    p ∈ splitUnitarySubgroup J ↔ splitUnitaryInvolution J p = p := by
  rfl

/-- Second-coordinate characterization: $(g_1, g_2) \in U^{\mathrm{split}}(J)$ if and only if
$g_2 = J^{-1} (g_1^{-1})^{\mathsf{T}} J$. -/
theorem mem_splitUnitarySubgroup_iff_snd {n : ℕ} {R : Type*} [CommRing R]
    {J : GL (Fin n) R} {p : GL (Fin n) R × GL (Fin n) R} :
    p ∈ splitUnitarySubgroup J ↔ p.2 = splitUnitaryCompanion J p.1 := by
  rw [mem_splitUnitarySubgroup_iff, Prod.ext_iff]
  change (splitUnitaryCompanion (transposeGL J) p.2 = p.1 ∧
    splitUnitaryCompanion J p.1 = p.2) ↔ p.2 = splitUnitaryCompanion J p.1
  refine ⟨fun h ↦ h.2.symm, fun h ↦ ⟨?_, h.symm⟩⟩
  rw [h, splitUnitaryCompanion_transposeGL_apply]

/-- First-coordinate characterization: $(g_1, g_2) \in U^{\mathrm{split}}(J)$ if and only if
$g_1 = (J^{\mathsf{T}})^{-1} (g_2^{-1})^{\mathsf{T}} J^{\mathsf{T}}$. -/
theorem mem_splitUnitarySubgroup_iff_fst {n : ℕ} {R : Type*} [CommRing R]
    {J : GL (Fin n) R} {p : GL (Fin n) R × GL (Fin n) R} :
    p ∈ splitUnitarySubgroup J ↔ p.1 = splitUnitaryCompanion (transposeGL J) p.2 := by
  rw [mem_splitUnitarySubgroup_iff_snd]
  exact ⟨fun h ↦ by rw [h, splitUnitaryCompanion_transposeGL_apply],
    fun h ↦ by rw [h]; exact ((splitUnitaryCompanion J).right_inv p.2).symm⟩

/-- **Bilinear-form characterization of `splitUnitarySubgroup J`**: $(g_1, g_2)$ belongs to
`splitUnitarySubgroup J` if and only if $g_1^{\mathsf{T}} J g_2 = J$. -/
theorem mem_splitUnitarySubgroup_iff_bilinear {n : ℕ} {R : Type*} [CommRing R]
    {J : GL (Fin n) R} {p : GL (Fin n) R × GL (Fin n) R} :
    p ∈ splitUnitarySubgroup J ↔ p.1.valᵀ * J.val * p.2.val = J.val := by
  rw [mem_splitUnitarySubgroup_iff_snd]
  constructor
  · intro h
    have hval := congrArg Units.val h
    rw [coe_splitUnitaryCompanion] at hval
    have hgt : p.1.valᵀ * (p.1⁻¹ : GL (Fin n) R).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    calc p.1.valᵀ * J.val * p.2.val
        = p.1.valᵀ * J.val * ((J⁻¹ : GL (Fin n) R).val * (p.1⁻¹ : GL (Fin n) R).valᵀ * J.val) := by
          rw [hval]
      _ = p.1.valᵀ * (J.val * (J⁻¹ : GL (Fin n) R).val) *
            (p.1⁻¹ : GL (Fin n) R).valᵀ * J.val := by simp [Matrix.mul_assoc]
      _ = (p.1.valᵀ * (p.1⁻¹ : GL (Fin n) R).valᵀ) * J.val := by
          rw [Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = J.val := by rw [hgt, Matrix.one_mul]
  · intro hbil
    apply Units.ext
    rw [coe_splitUnitaryCompanion]
    have hgt : (p.1⁻¹ : GL (Fin n) R).valᵀ * p.1.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    calc p.2.val
        = (J⁻¹ : GL (Fin n) R).val * (((p.1⁻¹ : GL (Fin n) R).valᵀ * p.1.valᵀ) * J.val) *
            p.2.val := by
          rw [hgt, Matrix.one_mul, Units.inv_mul, Matrix.one_mul]
      _ = (J⁻¹ : GL (Fin n) R).val * (p.1⁻¹ : GL (Fin n) R).valᵀ *
            (p.1.valᵀ * J.val * p.2.val) := by
          simp only [Matrix.mul_assoc]
      _ = (J⁻¹ : GL (Fin n) R).val * (p.1⁻¹ : GL (Fin n) R).valᵀ * J.val := by
          rw [hbil]

/-- Determinant reciprocity on `splitUnitarySubgroup J`:
$\det(g_1) \cdot \det(g_2) = 1$ in $R^\times$. -/
theorem det_mul_eq_one_of_mem_splitUnitarySubgroup {n : ℕ} {R : Type*} [CommRing R]
    {J : GL (Fin n) R} {p : GL (Fin n) R × GL (Fin n) R} (hp : p ∈ splitUnitarySubgroup J) :
    Matrix.GeneralLinearGroup.det p.1 * Matrix.GeneralLinearGroup.det p.2 = 1 := by
  rw [mem_splitUnitarySubgroup_iff_snd.mp hp, det_splitUnitaryCompanion, mul_inv_cancel]

/-- Over any Hausdorff topological commutative ring $R$, `splitUnitarySubgroup J` is a closed
subgroup of $\mathrm{GL}_n(R) \times \mathrm{GL}_n(R)$. -/
theorem isClosed_splitUnitarySubgroup {n : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (J : GL (Fin n) R) :
    IsClosed (splitUnitarySubgroup J : Set (GL (Fin n) R × GL (Fin n) R)) := by
  have : T2Space (GL (Fin n) R) :=
    T2Space.of_injective_continuous (Units.embedProduct_injective (Matrix (Fin n) (Fin n) R))
      Units.continuous_embedProduct
  exact isClosed_eq (continuous_splitUnitaryInvolution J) continuous_id

/-- **Canonical Split Unitary Isomorphism**
`splitUnitaryEquivGL J : splitUnitarySubgroup J ≃* GL (Fin n) R` given by first-factor projection
$(g_1, J^{-1} (g_1^{-1})^{\mathsf{T}} J) \mapsto g_1$. -/
def splitUnitaryEquivGL {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R) :
    splitUnitarySubgroup J ≃* GL (Fin n) R where
  toFun u := u.1.1
  invFun g₁ := ⟨(g₁, splitUnitaryCompanion J g₁), mem_splitUnitarySubgroup_iff_snd.mpr rfl⟩
  left_inv u := Subtype.ext <| Prod.ext rfl (mem_splitUnitarySubgroup_iff_snd.mp u.2).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Explicit forward evaluation of `splitUnitaryEquivGL J`. -/
theorem splitUnitaryEquivGL_apply {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R)
    (u : splitUnitarySubgroup J) :
    splitUnitaryEquivGL J u = u.1.1 := by
  rfl

/-- Explicit inverse evaluation of `splitUnitaryEquivGL J`. -/
theorem splitUnitaryEquivGL_symm_apply {n : ℕ} {R : Type*} [CommRing R] (J g₁ : GL (Fin n) R) :
    ((splitUnitaryEquivGL J).symm g₁ : GL (Fin n) R × GL (Fin n) R) =
      (g₁, splitUnitaryCompanion J g₁) := by
  rfl

/-- **Second-Factor Split Unitary Isomorphism**
`splitUnitarySndEquivGL J : splitUnitarySubgroup J ≃* GL (Fin n) R` given by second-factor
projection $(g_1, g_2) \mapsto g_2$. -/
def splitUnitarySndEquivGL {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R) :
    splitUnitarySubgroup J ≃* GL (Fin n) R where
  toFun u := u.1.2
  invFun g₂ :=
    ⟨(splitUnitaryCompanion (transposeGL J) g₂, g₂), mem_splitUnitarySubgroup_iff_fst.mpr rfl⟩
  left_inv u := Subtype.ext <| Prod.ext (mem_splitUnitarySubgroup_iff_fst.mp u.2).symm rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Exact relation between the second- and first-factor projections on `splitUnitarySubgroup J`:
`splitUnitarySndEquivGL J u = splitUnitaryCompanion J (splitUnitaryEquivGL J u)`. -/
theorem splitUnitarySndEquivGL_eq_companion_fst {n : ℕ} {R : Type*} [CommRing R]
    (J : GL (Fin n) R) (u : splitUnitarySubgroup J) :
    splitUnitarySndEquivGL J u = splitUnitaryCompanion J (splitUnitaryEquivGL J u) :=
  mem_splitUnitarySubgroup_iff_snd.mp u.2

/-- **Topological Homeomorphism** `splitUnitaryHomeomorphGL J : splitUnitarySubgroup J ≃ₜ
GL (Fin n) R` upgrading `splitUnitaryEquivGL J` over any topological commutative ring $R$. -/
def splitUnitaryHomeomorphGL {n : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (J : GL (Fin n) R) :
    splitUnitarySubgroup J ≃ₜ GL (Fin n) R where
  toEquiv := (splitUnitaryEquivGL J).toEquiv
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun :=
    Continuous.subtype_mk (continuous_id.prodMk (continuous_splitUnitaryCompanion J)) _

/-- Underlying map of `splitUnitaryHomeomorphGL J` agrees with `splitUnitaryEquivGL J`. -/
theorem splitUnitaryHomeomorphGL_apply {n : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (J : GL (Fin n) R) (u : splitUnitarySubgroup J) :
    splitUnitaryHomeomorphGL J u = splitUnitaryEquivGL J u := by
  rfl

/-- **Bridge to `UnitarySimilitude.SwapProd`**: sending $(g_1, g_2) \mapsto
((g_1^{-1})^{\mathsf{T}}, (g_2^{-1})^{\mathsf{T}})$ yields a canonical group isomorphism between
`splitUnitarySubgroup J` and `UnitarySimilitude.U (SwapProd.pairMatrix J.val J.valᵀ)`. -/
def splitUnitaryEquivSwapProdU {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R) :
    splitUnitarySubgroup J ≃*
      UnitarySimilitude.U (UnitarySimilitude.SwapProd.pairMatrix J.val J.valᵀ) :=
  (splitUnitaryEquivGL J).trans
    ((splitUnitaryCompanion (1 : GL (Fin n) R)).trans
      (uHermSwapProdMulEquiv J).symm)

/-- Compatibility of `splitUnitaryEquivSwapProdU J` with `uHermSwapProdMulEquiv J`:
the first-factor image is $(u.1.1^{-1})^{\mathsf{T}}$. -/
theorem uHermSwapProdMulEquiv_splitUnitaryEquivSwapProdU {n : ℕ} {R : Type*} [CommRing R]
    (J : GL (Fin n) R) (u : splitUnitarySubgroup J) :
    uHermSwapProdMulEquiv J (splitUnitaryEquivSwapProdU J u) =
      transposeGL u.1.1⁻¹ := by
  rw [splitUnitaryEquivSwapProdU, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, splitUnitaryEquivGL_apply, splitUnitaryCompanion_one]

end SplitInvolutionAndGroup

/-! ### Section 2: CM Split-Place Completion Realization and Hyperspecial Preservation -/

section CMCompletionAndHyperspecial

section LocalHyperspecial

/-- Integral/hyperspecial subgroup $U^{\mathrm{split}}(J) \cap (K_v \times K_v)$ inside
`splitUnitarySubgroup J`. -/
def splitUnitaryHyperspecialSubgroup (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (J : GL (Fin n) (v.adicCompletion F)) :
    Subgroup (splitUnitarySubgroup J) :=
  ((AutomorphicForm.localHyperspecialSubgroup F n v).prod
    (AutomorphicForm.localHyperspecialSubgroup F n v)).comap
      (splitUnitarySubgroup J).subtype

variable {F : Type*} [Field F] [NumberField F]

/-- When $J \in K_v = \mathrm{localHyperspecialSubgroup}\ F\ n\ v$, `splitUnitaryCompanion J`
preserves $K_v$ bijectively: $\phi_J(g) \in K_v \iff g \in K_v$. -/
theorem splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff {n : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v)
    (g : GL (Fin n) (v.adicCompletion F)) :
    splitUnitaryCompanion J g ∈ AutomorphicForm.localHyperspecialSubgroup F n v ↔
      g ∈ AutomorphicForm.localHyperspecialSubgroup F n v := by
  have hmem : ∀ {A : GL (Fin n) (v.adicCompletion F)},
      A ∈ AutomorphicForm.localHyperspecialSubgroup F n v →
      ∀ h ∈ AutomorphicForm.localHyperspecialSubgroup F n v,
        splitUnitaryCompanion A h ∈ AutomorphicForm.localHyperspecialSubgroup F n v := by
    intro A hA h hh
    change A⁻¹ * transposeGL h⁻¹ * A ∈ AutomorphicForm.localHyperspecialSubgroup F n v
    rw [transposeGL_eq_glTranspose]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ hA)
        (glTranspose_mem_localHyperspecialSubgroup (Subgroup.inv_mem _ hh))) hA
  refine ⟨fun h ↦ ?_, hmem hJ g⟩
  have hJtr : transposeGL J ∈ AutomorphicForm.localHyperspecialSubgroup F n v := by
    rw [transposeGL_eq_glTranspose]
    exact glTranspose_mem_localHyperspecialSubgroup hJ
  have hback := hmem hJtr (splitUnitaryCompanion J g) h
  rwa [splitUnitaryCompanion_transposeGL_apply] at hback

/-- When $J \in K_v$, `splitUnitaryInvolution J` preserves the product hyperspecial subgroup
$K_v \times K_v$. -/
theorem splitUnitaryInvolution_mem_prod_hyperspecial_iff {n : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v)
    (p : GL (Fin n) (v.adicCompletion F) × GL (Fin n) (v.adicCompletion F)) :
    splitUnitaryInvolution J p ∈
        (AutomorphicForm.localHyperspecialSubgroup F n v).prod
          (AutomorphicForm.localHyperspecialSubgroup F n v) ↔
      p ∈ (AutomorphicForm.localHyperspecialSubgroup F n v).prod
        (AutomorphicForm.localHyperspecialSubgroup F n v) := by
  have hJtr : transposeGL J ∈ AutomorphicForm.localHyperspecialSubgroup F n v := by
    rw [transposeGL_eq_glTranspose]
    exact glTranspose_mem_localHyperspecialSubgroup hJ
  change (splitUnitaryCompanion (transposeGL J) p.2 ∈
      AutomorphicForm.localHyperspecialSubgroup F n v ∧
    splitUnitaryCompanion J p.1 ∈ AutomorphicForm.localHyperspecialSubgroup F n v) ↔
    (p.1 ∈ AutomorphicForm.localHyperspecialSubgroup F n v ∧
      p.2 ∈ AutomorphicForm.localHyperspecialSubgroup F n v)
  rw [splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hJtr,
    splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hJ, and_comm]

/-- Membership in `splitUnitaryHyperspecialSubgroup F n v J` unfolds to integrality of both
matrix coordinates in $K_v$. -/
theorem mem_splitUnitaryHyperspecialSubgroup_iff {n : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} {J : GL (Fin n) (v.adicCompletion F)}
    (u : splitUnitarySubgroup J) :
    u ∈ splitUnitaryHyperspecialSubgroup F n v J ↔
      u.1.1 ∈ AutomorphicForm.localHyperspecialSubgroup F n v ∧
      u.1.2 ∈ AutomorphicForm.localHyperspecialSubgroup F n v := by
  rfl

/-- **Hyperspecial Preservation Criterion**: when $J \in K_v$, an element $u \in
\mathrm{splitUnitarySubgroup}\,J$ lies in $U^{\mathrm{split}}(J) \cap (K_v \times K_v)$ if and
only if its first projection `splitUnitaryEquivGL J u` lies in $K_v$. -/
theorem mem_splitUnitaryHyperspecialSubgroup_iff_fst {n : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v)
    (u : splitUnitarySubgroup J) :
    u ∈ splitUnitaryHyperspecialSubgroup F n v J ↔
      splitUnitaryEquivGL J u ∈ AutomorphicForm.localHyperspecialSubgroup F n v := by
  rw [mem_splitUnitaryHyperspecialSubgroup_iff, splitUnitaryEquivGL_apply,
    mem_splitUnitarySubgroup_iff_snd.mp u.2,
    splitUnitaryCompanion_mem_localHyperspecialSubgroup_iff hJ, and_self]

/-- **Split Hyperspecial Group Isomorphism**: for any unramified matrix $J \in K_v$, restricting
`splitUnitaryEquivGL J` maps `splitUnitaryHyperspecialSubgroup F n v J` isomorphically onto
`localHyperspecialSubgroup F n v`. -/
def splitUnitaryHyperspecialEquiv {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v) :
    splitUnitaryHyperspecialSubgroup F n v J ≃*
      AutomorphicForm.localHyperspecialSubgroup F n v where
  toFun u := ⟨splitUnitaryEquivGL J u.1,
    (mem_splitUnitaryHyperspecialSubgroup_iff_fst hJ u.1).mp u.2⟩
  invFun k := ⟨(splitUnitaryEquivGL J).symm k.1,
    (mem_splitUnitaryHyperspecialSubgroup_iff_fst hJ _).mpr (by simp [k.2])⟩
  left_inv u := Subtype.ext ((splitUnitaryEquivGL J).left_inv u.1)
  right_inv k := Subtype.ext ((splitUnitaryEquivGL J).right_inv k.1)
  map_mul' _ _ := Subtype.ext rfl

/-- Topological homeomorphism upgrading `splitUnitaryHyperspecialEquiv hJ`. -/
def splitUnitaryHyperspecialHomeomorph {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v) :
    splitUnitaryHyperspecialSubgroup F n v J ≃ₜ
      AutomorphicForm.localHyperspecialSubgroup F n v where
  toEquiv := (splitUnitaryHyperspecialEquiv hJ).toEquiv
  continuous_toFun :=
    Continuous.subtype_mk
      ((splitUnitaryHomeomorphGL J).continuous.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk
      ((splitUnitaryHomeomorphGL J).symm.continuous.comp continuous_subtype_val) _

/-- Underlying map of `splitUnitaryHyperspecialHomeomorph hJ` agrees with
`splitUnitaryHyperspecialEquiv hJ`. -/
theorem splitUnitaryHyperspecialHomeomorph_apply {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v)
    (u : splitUnitaryHyperspecialSubgroup F n v J) :
    splitUnitaryHyperspecialHomeomorph hJ u = splitUnitaryHyperspecialEquiv hJ u := by
  rfl

/-- **Compactness of `splitUnitaryHyperspecialSubgroup`**: for any unramified $J \in K_v$,
$U^{\mathrm{split}}(J) \cap (K_v \times K_v)$ is a compact subgroup of `splitUnitarySubgroup J`. -/
theorem isCompact_splitUnitaryHyperspecialSubgroup {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {J : GL (Fin n) (v.adicCompletion F)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup F n v) :
    IsCompact (splitUnitaryHyperspecialSubgroup F n v J : Set (splitUnitarySubgroup J)) := by
  have hpre : (splitUnitaryHyperspecialSubgroup F n v J : Set (splitUnitarySubgroup J)) =
      (splitUnitaryHomeomorphGL J) ⁻¹'
        (AutomorphicForm.localHyperspecialSubgroup F n v :
          Set (GL (Fin n) (v.adicCompletion F))) := by
    ext u
    exact mem_splitUnitaryHyperspecialSubgroup_iff_fst hJ u
  rw [hpre, (splitUnitaryHomeomorphGL J).isCompact_preimage]
  exact isCompact_localHyperspecialSubgroup F n v

end LocalHyperspecial

section CMSplitCompletion

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- Canonical valuation-preserving ring isomorphism $c_w : E_w \simeq_{+*} E_{\bar{w}}$ induced
by CM complex conjugation `IsCMField.complexConj E` between the completions at $w$ and
`conjPrime E w`. -/
def cmSplitLocalRingEquiv (w : HeightOneSpectrum (𝓞 E)) :
    w.adicCompletion E ≃+* (conjPrime E w).adicCompletion E :=
  let v := w.under (𝓞 (maximalRealSubfield E))
  have : (conjPrime E w).asIdeal.LiesOver v.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp (under_conjPrime E w)
  (HeightOneSpectrum.completionCongr v (IsCMField.complexConj E)
    (asIdeal_conjPrime_eq_smul E w)).toRingEquiv

/-- `cmSplitLocalRingEquiv E w` preserves the `Valued.v` adic valuation. -/
@[simp]
theorem valued_cmSplitLocalRingEquiv (w : HeightOneSpectrum (𝓞 E)) (x : w.adicCompletion E) :
    Valued.v (cmSplitLocalRingEquiv E w x) = Valued.v x := by
  let v := w.under (𝓞 (maximalRealSubfield E))
  have : (conjPrime E w).asIdeal.LiesOver v.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp (under_conjPrime E w)
  exact HeightOneSpectrum.valued_completionCongr (v := v) (IsCMField.complexConj E)
    (asIdeal_conjPrime_eq_smul E w) x

/-- Inverse of `cmSplitLocalRingEquiv E w` preserves the `Valued.v` adic valuation. -/
@[simp]
theorem valued_cmSplitLocalRingEquiv_symm (w : HeightOneSpectrum (𝓞 E))
    (y : (conjPrime E w).adicCompletion E) :
    Valued.v ((cmSplitLocalRingEquiv E w).symm y) = Valued.v y := by
  have h := valued_cmSplitLocalRingEquiv E w ((cmSplitLocalRingEquiv E w).symm y)
  simpa only [RingEquiv.apply_symm_apply] using h.symm

/-- `cmSplitLocalRingEquiv E w` preserves uniformizers between $E_w^\times$ and
$E_{\bar{w}}^\times$. -/
theorem isUniformizer_cmSplitLocalRingEquiv_iff (w : HeightOneSpectrum (𝓞 E))
    (ϖ : (w.adicCompletion E)ˣ) :
    TauCeti.IsUniformizer ((conjPrime E w).adicCompletion E)
        (Units.map (cmSplitLocalRingEquiv E w).toMonoidHom ϖ) ↔
      TauCeti.IsUniformizer (w.adicCompletion E) ϖ := by
  rw [(conjPrime E w).isUniformizer_iff_valued_eq_exp_neg_one,
    w.isUniformizer_iff_valued_eq_exp_neg_one]
  change Valued.v (cmSplitLocalRingEquiv E w (ϖ : w.adicCompletion E)) = _ ↔ _
  rw [valued_cmSplitLocalRingEquiv]

/-- Induced general-linear group isomorphism $\mathrm{GL}_n(E_w) \simeq_*
\mathrm{GL}_n(E_{\bar{w}})$ from `cmSplitLocalRingEquiv E w`. -/
def cmSplitLocalGLEquiv (n : ℕ) (w : HeightOneSpectrum (𝓞 E)) :
    GL (Fin n) (w.adicCompletion E) ≃* GL (Fin n) ((conjPrime E w).adicCompletion E) where
  toFun := Matrix.GeneralLinearGroup.map (cmSplitLocalRingEquiv E w).toRingHom
  invFun := Matrix.GeneralLinearGroup.map (cmSplitLocalRingEquiv E w).symm.toRingHom
  left_inv _ := Units.ext <| Matrix.ext fun _ _ ↦ (cmSplitLocalRingEquiv E w).symm_apply_apply _
  right_inv _ := Units.ext <| Matrix.ext fun _ _ ↦ (cmSplitLocalRingEquiv E w).apply_symm_apply _
  map_mul' := map_mul (Matrix.GeneralLinearGroup.map (cmSplitLocalRingEquiv E w).toRingHom)

/-- Entrywise formula for `cmSplitLocalGLEquiv E n w`. -/
theorem cmSplitLocalGLEquiv_val_apply {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (g : GL (Fin n) (w.adicCompletion E)) (i j : Fin n) :
    (cmSplitLocalGLEquiv E n w g).val i j = cmSplitLocalRingEquiv E w (g.val i j) := by
  rfl

/-- `cmSplitLocalGLEquiv E n w` maps $K_w$ bijectively onto $K_{\bar{w}}$. -/
theorem cmSplitLocalGLEquiv_mem_localHyperspecialSubgroup_iff {n : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (g : GL (Fin n) (w.adicCompletion E)) :
    cmSplitLocalGLEquiv E n w g ∈
        AutomorphicForm.localHyperspecialSubgroup E n (conjPrime E w) ↔
      g ∈ AutomorphicForm.localHyperspecialSubgroup E n w := by
  rw [mem_localHyperspecialSubgroup_iff_entries, mem_localHyperspecialSubgroup_iff_entries]
  have hmem : ∀ {u : HeightOneSpectrum (𝓞 E)} (z : u.adicCompletion E),
      z ∈ u.adicCompletionIntegers E ↔ Valued.v z ≤ 1 := fun z ↦ Valuation.mem_integer_iff _ _
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ ?_)
    (forall_congr' fun i ↦ forall_congr' fun j ↦ ?_)
  · rw [hmem, hmem, cmSplitLocalGLEquiv_val_apply, valued_cmSplitLocalRingEquiv]
  · rw [← map_inv, hmem, hmem, cmSplitLocalGLEquiv_val_apply, valued_cmSplitLocalRingEquiv]

/-- `cmSplitLocalGLEquiv E n w` maps fundamental coweight matrices to fundamental coweight matrices
under the transported uniformizer. -/
theorem cmSplitLocalGLEquiv_fundamentalCoweightDiag {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (ϖ : (w.adicCompletion E)ˣ) (r : ℕ) :
    cmSplitLocalGLEquiv E n w (AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ r) =
      AutomorphicForm.fundamentalCoweightDiag (n := n)
        (Units.map (cmSplitLocalRingEquiv E w).toMonoidHom ϖ) r := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  rw [cmSplitLocalGLEquiv_val_apply, AutomorphicForm.coe_fundamentalCoweightDiag,
    AutomorphicForm.coe_fundamentalCoweightDiag]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    split_ifs
    · rfl
    · simp only [Units.val_one, map_one]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

private lemma finiteAdeleEquiv_cm_split_apply (a : FiniteAdeleRing (𝓞 E) E)
    (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdeleEquiv E E (IsCMField.complexConj E).toRingEquiv a (conjPrime E w) =
      cmSplitLocalRingEquiv E w (a w) := by
  let v := w.under (𝓞 (maximalRealSubfield E))
  let w' := conjPrime E w
  have hw' : w'.asIdeal.LiesOver v.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp (under_conjPrime E w)
  let c := IsCMField.complexConj E
  have hsemi := congrFun (semilocalEquiv_finiteAdeleSemilocalHom (K := maximalRealSubfield E)
    (L := E) (v := v) (finiteAdeleEquiv E E c.toRingEquiv a)) ⟨w', hw'⟩
  rw [← hsemi, finiteAdeleSemilocalHom_finiteAdeleEquiv v c a]
  have hmap_eq : Algebra.TensorProduct.map (AlgHom.id (v.adicCompletion (maximalRealSubfield E))
        (v.adicCompletion (maximalRealSubfield E))) (c : E →ₐ[maximalRealSubfield E] E)
        (finiteAdeleSemilocalHom E v a) =
      Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion (maximalRealSubfield E)) E c
        (finiteAdeleSemilocalHom E v a) := by
    induction (finiteAdeleSemilocalHom E v a) using TensorProduct.inductionOn with
    | tmul r x =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.baseChangeAutHom_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hmap_eq, semilocalEquiv_baseChangeAutHom (w := ⟨w, inferInstance⟩) (w' := ⟨w', hw'⟩)
    c (asIdeal_conjPrime_eq_smul E w), semilocalEquiv_finiteAdeleSemilocalHom]
  rfl

/-- **Local-Adelic CM Conjugation Intertwining**: entrywise adelic CM conjugation maps the local
embedding at $w$ to the local embedding at `conjPrime E w` composed with
`cmSplitLocalGLEquiv E n w`. -/
theorem adeleCMConj_glOfAdicCompletion_eq_cmSplitLocalGLEquiv {n : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (g : GL (Fin n) (w.adicCompletion E)) :
    Matrix.GeneralLinearGroup.map
        (adeleEquiv E E (IsCMField.complexConj E).toRingEquiv).toRingHom
        (AutomorphicForm.glOfAdicCompletion E n w g) =
      AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) (cmSplitLocalGLEquiv E n w g) := by
  let c := (IsCMField.complexConj E).toRingEquiv
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext E fun u ↦ ?_)
  · change (adeleEquiv E E c ((AutomorphicForm.glOfAdicCompletion E n w g).val i j)).1 = _
    rw [adeleEquiv_fst]
    have h1 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_def E n w g).1 i) j
    have h2 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_def E n (conjPrime E w)
      (cmSplitLocalGLEquiv E n w g)).1 i) j
    rw [Matrix.map_apply] at h1 h2
    rw [h1, h2]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · change (adeleEquiv E E c ((AutomorphicForm.glOfAdicCompletion E n w g).val i j)).2 u = _
    rw [adeleEquiv_snd]
    let u₀ := conjPrime E u
    have hu_eq : conjPrime E u₀ = u := conjPrime_conjPrime E u
    rw [← hu_eq, finiteAdeleEquiv_cm_split_apply E _ u₀]
    by_cases huw : u₀ = w
    · subst huw
      have h1 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_def E n u₀ g).2 i) j
      have h2 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_def E n (conjPrime E u₀)
        (cmSplitLocalGLEquiv E n u₀ g)).2 i) j
      rw [Matrix.map_apply] at h1 h2
      rw [h1, h2]
      rfl
    · have hc_ne : conjPrime E u₀ ≠ conjPrime E w := fun hEq ↦ huw <| by
        rw [← conjPrime_conjPrime E u₀, hEq, conjPrime_conjPrime]
      have h1 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_val_snd_of_ne
        E n huw g) i) j
      have h2 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_val_snd_of_ne
        E n hc_ne (cmSplitLocalGLEquiv E n w g)) i) j
      rw [Matrix.map_apply] at h1 h2
      rw [h1, h2]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Reverse local-adelic CM conjugation intertwining from `conjPrime E w` back to $w$. -/
theorem adeleCMConj_glOfAdicCompletion_conjPrime_eq_symm {n : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (g : GL (Fin n) ((conjPrime E w).adicCompletion E)) :
    Matrix.GeneralLinearGroup.map
        (adeleEquiv E E (IsCMField.complexConj E).toRingEquiv).toRingHom
        (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) g) =
      AutomorphicForm.glOfAdicCompletion E n w ((cmSplitLocalGLEquiv E n w).symm g) := by
  have hinv : ∀ x : GL (Fin n) (AdeleRing (𝓞 E) E),
      Matrix.GeneralLinearGroup.map
        (adeleEquiv E E (IsCMField.complexConj E).toRingEquiv).toRingHom
        (Matrix.GeneralLinearGroup.map
          (adeleEquiv E E (IsCMField.complexConj E).toRingEquiv).toRingHom x) = x := fun x ↦ by
    let c := (IsCMField.complexConj E).toRingEquiv
    have hc2 : c.trans c = RingEquiv.refl E := RingEquiv.ext (IsCMField.complexConj_apply_apply E)
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    change adeleEquiv E E c (adeleEquiv E E c (x.val i j)) = x.val i j
    have h := RingEquiv.congr_fun (adeleEquiv_trans E E E c c) (x.val i j)
    rwa [hc2, adeleEquiv_refl] at h
  have h := congrArg (Matrix.GeneralLinearGroup.map
      (adeleEquiv E E (IsCMField.complexConj E).toRingEquiv).toRingHom)
    (adeleCMConj_glOfAdicCompletion_eq_cmSplitLocalGLEquiv E w ((cmSplitLocalGLEquiv E n w).symm g))
  simpa only [hinv, MulEquiv.apply_symm_apply] using h.symm

/-- Local embeddings at two distinct finite places $w_1 \neq w_2$ of a number field commute
elementwise in $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem glOfAdicCompletion_comm_of_ne {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w₁ w₂ : HeightOneSpectrum (𝓞 F)} (hne : w₁ ≠ w₂)
    (g₁ : GL (Fin n) (w₁.adicCompletion F)) (g₂ : GL (Fin n) (w₂.adicCompletion F)) :
    AutomorphicForm.glOfAdicCompletion F n w₁ g₁ * AutomorphicForm.glOfAdicCompletion F n w₂ g₂ =
      AutomorphicForm.glOfAdicCompletion F n w₂ g₂ *
        AutomorphicForm.glOfAdicCompletion F n w₁ g₁ := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun u ↦ ?_)
  · let p₁ : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    have hmap (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
        p₁ ((A * B) i j) = (A.map Prod.fst * B.map Prod.fst) i j := by
      simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
      rfl
    change p₁ (((AutomorphicForm.glOfAdicCompletion F n w₁ g₁).val *
        (AutomorphicForm.glOfAdicCompletion F n w₂ g₂).val) i j) =
      p₁ (((AutomorphicForm.glOfAdicCompletion F n w₂ g₂).val *
        (AutomorphicForm.glOfAdicCompletion F n w₁ g₁).val) i j)
    rw [hmap, hmap, (AutomorphicForm.glOfAdicCompletion_def F n w₁ g₁).1,
      (AutomorphicForm.glOfAdicCompletion_def F n w₂ g₂).1]
  · let pu : AdeleRing (𝓞 F) F →+* u.adicCompletion F :=
      (RestrictedProduct.evalRingHom _ u).comp (RingHom.snd _ _)
    have hmap (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
        pu ((A * B) i j) = (A.map (fun a ↦ a.2 u) * B.map (fun a ↦ a.2 u)) i j := by
      simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
      rfl
    change pu (((AutomorphicForm.glOfAdicCompletion F n w₁ g₁).val *
        (AutomorphicForm.glOfAdicCompletion F n w₂ g₂).val) i j) =
      pu (((AutomorphicForm.glOfAdicCompletion F n w₂ g₂).val *
        (AutomorphicForm.glOfAdicCompletion F n w₁ g₁).val) i j)
    rw [hmap, hmap]
    by_cases hu1 : u = w₁
    · subst hu1
      rw [AutomorphicForm.glOfAdicCompletion_val_snd_of_ne F n hne g₂,
        Matrix.mul_one, Matrix.one_mul]
    · rw [AutomorphicForm.glOfAdicCompletion_val_snd_of_ne F n hu1 g₁,
        Matrix.one_mul, Matrix.mul_one]

/-- **Semilocal Split-Pair Adelic Embedding**: at any split height-one prime $w$ of $\mathcal{O}_E$
with `hsplit : conjPrime E w ≠ w`, embeds $\mathrm{GL}_n(E_w) \times \mathrm{GL}_n(E_{\bar{w}})$
multiplicatively into $\mathrm{GL}_n(\mathbb{A}_E)$ as
$(g_w, g_{\bar{w}}) \mapsto \iota_w(g_w) \cdot \iota_{\bar{w}}(g_{\bar{w}})$. -/
def cmSplitPairAdelicHom (n : ℕ) (w : HeightOneSpectrum (𝓞 E))
    (hsplit : conjPrime E w ≠ w) :
    GL (Fin n) (w.adicCompletion E) × GL (Fin n) ((conjPrime E w).adicCompletion E) →*
      GL (Fin n) (AdeleRing (𝓞 E) E) where
  toFun p :=
    AutomorphicForm.glOfAdicCompletion E n w p.1 *
      AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2
  map_one' := by simp
  map_mul' p q := by
    change AutomorphicForm.glOfAdicCompletion E n w (p.1 * q.1) *
        AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) (p.2 * q.2) =
      (AutomorphicForm.glOfAdicCompletion E n w p.1 *
        AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2) *
      (AutomorphicForm.glOfAdicCompletion E n w q.1 *
        AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) q.2)
    rw [map_mul, map_mul, mul_assoc,
      ← mul_assoc (AutomorphicForm.glOfAdicCompletion E n w q.1),
      glOfAdicCompletion_comm_of_ne hsplit.symm q.1 p.2]
    group

/-- Evaluation formula for `cmSplitPairAdelicHom E n w hsplit`. -/
theorem cmSplitPairAdelicHom_apply {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (hsplit : conjPrime E w ≠ w)
    (p : GL (Fin n) (w.adicCompletion E) × GL (Fin n) ((conjPrime E w).adicCompletion E)) :
    cmSplitPairAdelicHom E n w hsplit p =
      AutomorphicForm.glOfAdicCompletion E n w p.1 *
        AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2 := by
  rfl

/-- Coordinate evaluation of `cmSplitPairAdelicHom E n w hsplit` at $w$ and `conjPrime E w`. -/
theorem cmSplitPairAdelicHom_eval_components {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (hsplit : conjPrime E w ≠ w)
    (p : GL (Fin n) (w.adicCompletion E) × GL (Fin n) ((conjPrime E w).adicCompletion E)) :
    (cmSplitPairAdelicHom E n w hsplit p).val.map (fun a ↦ a.2 w) = p.1.val ∧
    (cmSplitPairAdelicHom E n w hsplit p).val.map (fun a ↦ a.2 (conjPrime E w)) = p.2.val := by
  let pw : AdeleRing (𝓞 E) E →+* w.adicCompletion E :=
    (RestrictedProduct.evalRingHom _ w).comp (RingHom.snd _ _)
  let pcw : AdeleRing (𝓞 E) E →+* (conjPrime E w).adicCompletion E :=
    (RestrictedProduct.evalRingHom _ (conjPrime E w)).comp (RingHom.snd _ _)
  refine ⟨?_, ?_⟩
  · have hmul : ((AutomorphicForm.glOfAdicCompletion E n w p.1).val *
        (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2).val).map (fun a ↦ a.2 w) =
      (AutomorphicForm.glOfAdicCompletion E n w p.1).val.map (fun a ↦ a.2 w) *
        (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2).val.map (fun a ↦ a.2 w) := by
      refine Matrix.ext fun i j ↦ ?_
      change pw (((AutomorphicForm.glOfAdicCompletion E n w p.1).val *
        (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2).val) i j) = _
      simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
      rfl
    change ((AutomorphicForm.glOfAdicCompletion E n w p.1).val *
      (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2).val).map
        (fun a ↦ a.2 w) = p.1.val
    rw [hmul, (AutomorphicForm.glOfAdicCompletion_def E n w p.1).2,
      AutomorphicForm.glOfAdicCompletion_val_snd_of_ne E n hsplit.symm p.2, Matrix.mul_one]
  · have hmul : ((AutomorphicForm.glOfAdicCompletion E n w p.1).val *
        (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2).val).map
          (fun a ↦ a.2 (conjPrime E w)) =
      (AutomorphicForm.glOfAdicCompletion E n w p.1).val.map (fun a ↦ a.2 (conjPrime E w)) *
        (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2).val.map
          (fun a ↦ a.2 (conjPrime E w)) := by
      refine Matrix.ext fun i j ↦ ?_
      change pcw (((AutomorphicForm.glOfAdicCompletion E n w p.1).val *
        (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2).val) i j) = _
      simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
      rfl
    change ((AutomorphicForm.glOfAdicCompletion E n w p.1).val *
      (AutomorphicForm.glOfAdicCompletion E n (conjPrime E w) p.2).val).map
        (fun a ↦ a.2 (conjPrime E w)) = p.2.val
    rw [hmul, AutomorphicForm.glOfAdicCompletion_val_snd_of_ne E n hsplit p.1,
      (AutomorphicForm.glOfAdicCompletion_def E n (conjPrime E w) p.2).2, Matrix.one_mul]

/-- **Injectivity of `cmSplitPairAdelicHom`**: the semilocal split-pair embedding
$\mathrm{GL}_n(E_w) \times \mathrm{GL}_n(E_{\bar{w}}) \hookrightarrow \mathrm{GL}_n(\mathbb{A}_E)$
is injective whenever `conjPrime E w ≠ w`. -/
theorem cmSplitPairAdelicHom_injective {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (hsplit : conjPrime E w ≠ w) :
    Function.Injective (cmSplitPairAdelicHom E n w hsplit) := by
  intro p q hpq
  have hp := cmSplitPairAdelicHom_eval_components E w hsplit p
  have hq := cmSplitPairAdelicHom_eval_components E w hsplit q
  rw [hpq] at hp
  exact Prod.ext (Units.ext (hp.1.symm.trans hq.1)) (Units.ext (hp.2.symm.trans hq.2))

/-- **CM Local-Conjugation Factor Intertwining**: on the split-pair image
$\mathrm{GL}_n(E_w) \times \mathrm{GL}_n(E_{\bar{w}}) \hookrightarrow \mathrm{GL}_n(\mathbb{A}_E)$,
entrywise adelic CM conjugation swaps the two factors via `cmSplitLocalGLEquiv E n w`. -/
theorem adeleCMConj_cmSplitPairAdelicHom {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (hsplit : conjPrime E w ≠ w)
    (g_w : GL (Fin n) (w.adicCompletion E))
    (g_cw : GL (Fin n) ((conjPrime E w).adicCompletion E)) :
    Matrix.GeneralLinearGroup.map
        (adeleEquiv E E (IsCMField.complexConj E).toRingEquiv).toRingHom
        (cmSplitPairAdelicHom E n w hsplit (g_w, g_cw)) =
      cmSplitPairAdelicHom E n w hsplit
        ((cmSplitLocalGLEquiv E n w).symm g_cw, cmSplitLocalGLEquiv E n w g_w) := by
  rw [cmSplitPairAdelicHom_apply, cmSplitPairAdelicHom_apply, map_mul,
    adeleCMConj_glOfAdicCompletion_eq_cmSplitLocalGLEquiv,
    adeleCMConj_glOfAdicCompletion_conjPrime_eq_symm,
    glOfAdicCompletion_comm_of_ne hsplit]

/-- **Adelic Split-Place Unitary Embedding**: embeds `splitUnitarySubgroup J` into
$\mathrm{GL}_n(\mathbb{A}_E)$ at the split pair $(w, \bar{w})$ by sending
$(g_1, g_2) \mapsto \iota_w(g_1) \cdot \iota_{\bar{w}}(c_w(g_2))$. -/
def cmSplitUnitaryAdelicHom {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (hsplit : conjPrime E w ≠ w) (J : GL (Fin n) (w.adicCompletion E)) :
    splitUnitarySubgroup J →* GL (Fin n) (AdeleRing (𝓞 E) E) :=
  (cmSplitPairAdelicHom E n w hsplit).comp
    ((MulEquiv.prodCongr (MulEquiv.refl (GL (Fin n) (w.adicCompletion E)))
      (cmSplitLocalGLEquiv E n w)).toMonoidHom.comp (splitUnitarySubgroup J).subtype)

/-- Explicit formula for `cmSplitUnitaryAdelicHom` applied to `(splitUnitaryEquivGL J).symm g`. -/
theorem cmSplitUnitaryAdelicHom_symm_apply {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (hsplit : conjPrime E w ≠ w) (J g : GL (Fin n) (w.adicCompletion E)) :
    cmSplitUnitaryAdelicHom E w hsplit J ((splitUnitaryEquivGL J).symm g) =
      AutomorphicForm.glOfAdicCompletion E n w g *
        AutomorphicForm.glOfAdicCompletion E n (conjPrime E w)
          (cmSplitLocalGLEquiv E n w (splitUnitaryCompanion J g)) := by
  rfl

/-- `cmSplitUnitaryAdelicHom E w hsplit J` is injective for every $J \in \mathrm{GL}_n(E_w)$. -/
theorem cmSplitUnitaryAdelicHom_injective {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (hsplit : conjPrime E w ≠ w) (J : GL (Fin n) (w.adicCompletion E)) :
    Function.Injective (cmSplitUnitaryAdelicHom E w hsplit J) := by
  intro u₁ u₂ hEq
  have hpair := cmSplitPairAdelicHom_injective E w hsplit hEq
  change (u₁.1.1, cmSplitLocalGLEquiv E n w u₁.1.2) =
    (u₂.1.1, cmSplitLocalGLEquiv E n w u₂.1.2) at hpair
  obtain ⟨h1, h2'⟩ := Prod.mk.inj hpair
  exact Subtype.ext (Prod.ext h1 ((cmSplitLocalGLEquiv E n w).injective h2'))

/-- For unramified $J \in K_w$, `cmSplitUnitaryAdelicHom` maps every hyperspecial element
$u \in \mathrm{splitUnitaryHyperspecialSubgroup}\ E\ n\ w\ J$ into the product $K_w \times
K_{\bar{w}}$ inside $\mathrm{GL}_n(\mathbb{A}_E)$. -/
theorem cmSplitUnitaryAdelicHom_hyperspecial_components {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (hsplit : conjPrime E w ≠ w) {J : GL (Fin n) (w.adicCompletion E)}
    (hJ : J ∈ AutomorphicForm.localHyperspecialSubgroup E n w)
    (u : splitUnitarySubgroup J)
    (hu : splitUnitaryEquivGL J u ∈ AutomorphicForm.localHyperspecialSubgroup E n w) :
    u ∈ splitUnitaryHyperspecialSubgroup E n w J ∧
    cmSplitLocalGLEquiv E n w u.1.2 ∈
      AutomorphicForm.localHyperspecialSubgroup E n (conjPrime E w) ∧
    (cmSplitUnitaryAdelicHom E w hsplit J u).val.map (fun a ↦ a.2 w) = u.1.1.val ∧
    (cmSplitUnitaryAdelicHom E w hsplit J u).val.map (fun a ↦ a.2 (conjPrime E w)) =
      (cmSplitLocalGLEquiv E n w u.1.2).val := by
  have hu_mem := (mem_splitUnitaryHyperspecialSubgroup_iff_fst hJ u).mpr hu
  have hcomp := cmSplitPairAdelicHom_eval_components E w hsplit
    (u.1.1, cmSplitLocalGLEquiv E n w u.1.2)
  exact ⟨hu_mem,
    (cmSplitLocalGLEquiv_mem_localHyperspecialSubgroup_iff E w u.1.2).mpr hu_mem.2,
    hcomp.1, hcomp.2⟩

end CMSplitCompletion

end CMCompletionAndHyperspecial

/-! ### Section 3: Concrete Rank-Two Realizations and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

private def upperUnip2GL {R : Type*} [CommRing R] (t : R) : GL (Fin 2) R where
  val := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then t else 0
  inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -t else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def lowerElemGL {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] : GL (Fin n) R :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
  { val := Matrix.of fun i j ↦ if i = j then 1 else if i = i1 ∧ j = i0 then 1 else 0
    inv := Matrix.of fun i j ↦ if i = j then 1 else if i = i1 ∧ j = i0 then -1 else 0
    val_inv := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hi1 : i = i1
      · subst hi1
        have hsum : (∑ k : Fin n,
              (if i1 = k then (1 : R) else if i1 = i1 ∧ k = i0 then 1 else 0) *
              (if k = j then (1 : R) else if k = i1 ∧ j = i0 then -1 else 0)) =
            (if i0 = j then (1 : R) else 0) +
              (if i1 = j then (1 : R) else if j = i0 then -1 else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
          have hrest : (∑ k ∈ (Finset.univ.erase i0).erase i1,
                (if i1 = k then (1 : R) else if i1 = i1 ∧ k = i0 then 1 else 0) *
                (if k = j then (1 : R) else if k = i1 ∧ j = i0 then -1 else 0)) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
            have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hk1.symm, hk0]
          rw [hrest, add_zero]
          simp [h01, h01.symm]
        change (∑ k : Fin n,
          (if i1 = k then (1 : R) else if i1 = i1 ∧ k = i0 then 1 else 0) *
          (if k = j then (1 : R) else if k = i1 ∧ j = i0 then -1 else 0)) = _
        rw [hsum]
        by_cases hj0 : j = i0
        · subst hj0; simp [h01.symm]
        · by_cases hj1 : j = i1
          · subst hj1; simp [h01]
          · simp [hj0, Ne.symm hj0, Ne.symm hj1]
      · rw [Finset.sum_eq_single i]
        · simp [hi1]
        · intro k _ hki
          simp [hi1, hki.symm]
        · exact fun h ↦ False.elim (h (Finset.mem_univ i))
    inv_val := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hi1 : i = i1
      · subst hi1
        have hsum : (∑ k : Fin n,
              (if i1 = k then (1 : R) else if i1 = i1 ∧ k = i0 then -1 else 0) *
              (if k = j then (1 : R) else if k = i1 ∧ j = i0 then 1 else 0)) =
            -(if i0 = j then (1 : R) else 0) +
              (if i1 = j then (1 : R) else if j = i0 then 1 else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
          have hrest : (∑ k ∈ (Finset.univ.erase i0).erase i1,
                (if i1 = k then (1 : R) else if i1 = i1 ∧ k = i0 then -1 else 0) *
                (if k = j then (1 : R) else if k = i1 ∧ j = i0 then 1 else 0)) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
            have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hk1.symm, hk0]
          rw [hrest, add_zero]
          by_cases hj : i0 = j
          · subst hj; simp [h01.symm]
          · simp [h01, h01.symm, hj]
        change (∑ k : Fin n,
          (if i1 = k then (1 : R) else if i1 = i1 ∧ k = i0 then -1 else 0) *
          (if k = j then (1 : R) else if k = i1 ∧ j = i0 then 1 else 0)) = _
        rw [hsum]
        by_cases hj0 : j = i0
        · subst hj0; simp [h01.symm]
        · by_cases hj1 : j = i1
          · subst hj1; simp [h01]
          · simp [hj0, Ne.symm hj0, Ne.symm hj1]
      · rw [Finset.sum_eq_single i]
        · simp [hi1]
        · intro k _ hki
          simp [hi1, hki.symm]
        · exact fun h ↦ False.elim (h (Finset.mem_univ i)) }

/-- **Concrete Rank-$2$ Unipotent Split Unitary Realization**: over any commutative ring $R$ and
element $t \in R$, with anti-diagonal form $J = w_0 = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$, the companion of $u(t) = \bigl(\begin{smallmatrix} 1 & t \\ 0 & 1
\end{smallmatrix}\bigr)$ is $u(-t)$, so $(u(t), u(-t)) \in U^{\mathrm{split}}(w_0)$ satisfies
$u(t)^{\mathsf{T}} w_0 u(-t) = w_0$ and $\det(u(t)) = \det(u(-t)) = 1$. -/
theorem splitUnitary_rankTwo_unipotent_realization {R : Type*} [CommRing R] (t : R) :
    let J : GL (Fin 2) R := permGL Fin.revPerm
    ∃ g₁ g₂ : GL (Fin 2) R,
      g₁.val 0 1 = t ∧ g₂.val 0 1 = -t ∧
      ∃ hmem : (g₁, g₂) ∈ splitUnitarySubgroup J,
        splitUnitaryEquivGL J ⟨(g₁, g₂), hmem⟩ = g₁ ∧
        Matrix.GeneralLinearGroup.det g₁ = 1 ∧ Matrix.GeneralLinearGroup.det g₂ = 1 := by
  intro J
  let g₁ : GL (Fin 2) R := upperUnip2GL t
  let g₂ : GL (Fin 2) R := upperUnip2GL (-t)
  have hmem : (g₁, g₂) ∈ splitUnitarySubgroup J := by
    rw [mem_splitUnitarySubgroup_iff_bilinear]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [J, g₁, g₂, upperUnip2GL, Matrix.mul_apply, Function.swap, Fin.sum_univ_two,
        coe_permGL_apply, Fin.revPerm_apply]
  refine ⟨g₁, g₂, by simp [g₁, upperUnip2GL], by simp [g₂, upperUnip2GL], hmem, rfl, ?_, ?_⟩
  · apply Units.ext
    change g₁.val.det = 1
    rw [Matrix.det_fin_two]
    simp [g₁, upperUnip2GL]
  · apply Units.ext
    change g₂.val.det = 1
    rw [Matrix.det_fin_two]
    simp [g₂, upperUnip2GL]

/-- **Concrete Non-Abelian Rank-$2$ Split Unitary Realization over $\mathbb{Z}[i]$
(`GaussianInt`)**: for $J = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr) \in
\mathrm{GL}_2(\mathbb{Z}[i])$, there exist two explicit non-commuting elements
$p_1, p_2 \in U^{\mathrm{split}}(J)$ over the Gaussian integers $\mathbb{Z}[i] \subset
\mathbb{Q}(i)$ with $p_1 \neq 1$, distinct coordinates $p_1.1 \neq p_1.2$, and
$p_1 p_2 \neq p_2 p_1$. -/
theorem splitUnitary_gaussianInt_rankTwo_nonabelian :
    let J : GL (Fin 2) GaussianInt := permGL Fin.revPerm
    ∃ p₁ p₂ : splitUnitarySubgroup J,
      p₁ ≠ 1 ∧ p₁.1.1 ≠ p₁.1.2 ∧ p₁ * p₂ ≠ p₂ * p₁ := by
  intro J
  let iG : GaussianInt := ⟨0, 1⟩
  let uI : GaussianIntˣ := ⟨iG, ⟨0, -1⟩, by ext <;> norm_num [iG], by ext <;> norm_num [iG]⟩
  let g₁ : GL (Fin 2) GaussianInt := upperUnip2GL iG
  let g₂ : GL (Fin 2) GaussianInt := AutomorphicForm.diagonalGL ![uI, 1]
  let p₁ : splitUnitarySubgroup J := (splitUnitaryEquivGL J).symm g₁
  let p₂ : splitUnitarySubgroup J := (splitUnitaryEquivGL J).symm g₂
  have hp₁_snd : p₁.1.2 = upperUnip2GL (-iG) := by
    have hbil : g₁.valᵀ * J.val * (upperUnip2GL (-iG)).val = J.val := by
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;>
        simp [J, g₁, upperUnip2GL, Matrix.mul_apply, Function.swap, Fin.sum_univ_two,
          coe_permGL_apply, Fin.revPerm_apply]
    have hmem : (g₁, upperUnip2GL (-iG)) ∈ splitUnitarySubgroup J :=
      mem_splitUnitarySubgroup_iff_bilinear.mpr hbil
    have hcomp : upperUnip2GL (-iG) = splitUnitaryCompanion J g₁ :=
      mem_splitUnitarySubgroup_iff_snd.mp hmem
    dsimp only [p₁]
    rw [splitUnitaryEquivGL_symm_apply]
    exact hcomp.symm
  refine ⟨p₁, p₂, ?_, ?_, ?_⟩
  · intro h1
    have h01 := congrArg (fun u : splitUnitarySubgroup J ↦ u.1.1.val 0 1) h1
    have him := congrArg Zsqrtd.im h01
    norm_num [p₁, splitUnitaryEquivGL_symm_apply, g₁, upperUnip2GL, iG] at him
  · intro heq
    have h01 := congrArg (fun M : GL (Fin 2) GaussianInt ↦ M.val 0 1) heq
    rw [hp₁_snd] at h01
    have him := congrArg Zsqrtd.im h01
    norm_num [p₁, splitUnitaryEquivGL_symm_apply, g₁, upperUnip2GL, iG] at him
  · intro hcomm
    have h1 := congrArg (fun u : splitUnitarySubgroup J ↦ u.1.1.val 0 1) hcomm
    have hre := congrArg Zsqrtd.re h1
    simp only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at hre
    norm_num [p₁, p₂, splitUnitaryEquivGL_symm_apply, g₁, g₂, upperUnip2GL, uI, iG] at hre

/-- **Sharpness of the Unramified Hypothesis $J \in K_v$ (All Ranks $n \ge 2$)**: over any number
field $F$, finite place $v$, rank $n \ge 2$, and uniformizer $\varpi$ of $F_v$, the non-unramified
diagonal matrix $J = \mathrm{diag}(\varpi, 1, \dots, 1)$ lies outside $K_v =
\mathrm{localHyperspecialSubgroup}\ F\ n\ v$, and there exists $g_1 \in K_v$ whose companion
`splitUnitaryCompanion J g₁` $= J^{-1} (g_1^{-1})^{\mathsf{T}} J$ fails to belong to $K_v$
(so `(splitUnitaryEquivGL J).symm g₁ ∉ splitUnitaryHyperspecialSubgroup F n v J`). -/
theorem exists_splitUnitary_companion_not_mem_hyperspecial_of_uniformizerDiag
    {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 2 ≤ n)
    (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ)
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) :
    let J : GL (Fin n) (v.adicCompletion F) := AutomorphicForm.fundamentalCoweightDiag (n := n) ϖ 1
    J ∉ AutomorphicForm.localHyperspecialSubgroup F n v ∧
    ∃ g₁ : GL (Fin n) (v.adicCompletion F),
      g₁ ∈ AutomorphicForm.localHyperspecialSubgroup F n v ∧
      splitUnitaryCompanion J g₁ ∉ AutomorphicForm.localHyperspecialSubgroup F n v ∧
      (splitUnitaryEquivGL J).symm g₁ ∉ splitUnitaryHyperspecialSubgroup F n v J := by
  intro J
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
  have hϖ_inv_not : (ϖ : v.adicCompletion F)⁻¹ ∉ v.adicCompletionIntegers F := by
    intro hmem
    have hge := (uniformizer_zpow_mem_integers_iff hϖ (-1)).mp
      (by simpa only [_root_.zpow_neg_one] using hmem)
    omega
  have hJ_inv : (J⁻¹ : GL (Fin n) (v.adicCompletion F)) =
      AutomorphicForm.diagonalGL (fun i : Fin n ↦ if i.1 < 1 then ϖ⁻¹ else 1) :=
    inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun i j ↦ by
      rw [Units.val_mul, AutomorphicForm.coe_fundamentalCoweightDiag,
        AutomorphicForm.coe_diagonalGL]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq]
        split_ifs
        · exact Units.mul_inv ϖ
        · simp
      · rw [Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hij, zero_mul, Units.val_one,
          Matrix.one_apply_ne hij]
  have hJ_not : J ∉ AutomorphicForm.localHyperspecialSubgroup F n v := by
    intro hJ
    have hent := (mem_localHyperspecialSubgroup_iff_entries.mp hJ).2 i0 i0
    rw [hJ_inv, AutomorphicForm.coe_diagonalGL, Matrix.diagonal_apply_eq] at hent
    have hlt : i0.1 < 1 := by dsimp only [i0]; omega
    simp only [hlt, ↓reduceIte, Units.val_inv_eq_inv_val] at hent
    exact hϖ_inv_not hent
  let g₁ : GL (Fin n) (v.adicCompletion F) := lowerElemGL hn
  have hg₁_mem : g₁ ∈ AutomorphicForm.localHyperspecialSubgroup F n v := by
    rw [mem_localHyperspecialSubgroup_iff_entries]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [g₁, lowerElemGL, Matrix.of_apply]
      split_ifs
      · exact one_mem _
      · exact one_mem _
      · exact zero_mem _
    · dsimp only [g₁, lowerElemGL, Matrix.of_apply]
      change (if i = j then (1 : v.adicCompletion F)
        else if i = i1 ∧ j = i0 then -1 else 0) ∈ v.adicCompletionIntegers F
      split_ifs
      · exact one_mem _
      · exact neg_mem (one_mem _)
      · exact zero_mem _
  have hcomp_entry : (splitUnitaryCompanion J g₁).val i0 i1 = -(ϖ : v.adicCompletion F)⁻¹ := by
    rw [coe_splitUnitaryCompanion, hJ_inv, AutomorphicForm.coe_diagonalGL,
      AutomorphicForm.coe_fundamentalCoweightDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h0 : i0.1 < 1 := by dsimp only [i0]; omega
    have h1 : ¬ (i1.1 < 1) := by dsimp only [i1]; omega
    simp only [h0, h1, ↓reduceIte, Units.val_one, mul_one, Units.val_inv_eq_inv_val,
      Matrix.transpose_apply]
    change (ϖ : v.adicCompletion F)⁻¹ *
      (if i1 = i0 then (1 : v.adicCompletion F) else if i1 = i1 ∧ i0 = i0 then -1 else 0) = _
    simp [h01.symm]
  have hcomp_not : splitUnitaryCompanion J g₁ ∉ AutomorphicForm.localHyperspecialSubgroup F n v :=
    fun hmem ↦ by
      have hent := (mem_localHyperspecialSubgroup_iff_entries.mp hmem).1 i0 i1
      rw [hcomp_entry] at hent
      exact hϖ_inv_not (by simpa using neg_mem hent)
  exact ⟨hJ_not, g₁, hg₁_mem, hcomp_not,
    fun hmem ↦ hcomp_not ((mem_splitUnitaryHyperspecialSubgroup_iff _).mp hmem).2⟩

/-- **Unconditional Rank-$2$ Non-Unramified Sharpness**: over every number field $F$ and every
finite place $v$ of $\mathcal{O}_F$, there exist $J \in \mathrm{GL}_2(F_v) \setminus K_v$ and
$g_1 \in K_v$ such that $J^{-1} (g_1^{-1})^{\mathsf{T}} J \notin K_v$. -/
theorem exists_splitUnitary_rankTwo_nonUnramified_fails_hyperspecial
    (F : Type*) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (J g₁ : GL (Fin 2) (v.adicCompletion F)),
      J ∉ AutomorphicForm.localHyperspecialSubgroup F 2 v ∧
      g₁ ∈ AutomorphicForm.localHyperspecialSubgroup F 2 v ∧
      splitUnitaryCompanion J g₁ ∉ AutomorphicForm.localHyperspecialSubgroup F 2 v := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  obtain ⟨hJ, g₁, hg₁, hcomp, _⟩ :=
    exists_splitUnitary_companion_not_mem_hyperspecial_of_uniformizerDiag (le_refl 2) v ϖ hϖ
  exact ⟨AutomorphicForm.fundamentalCoweightDiag (n := 2) ϖ 1, g₁, hJ, hg₁, hcomp⟩

/-- **Sharpness of the Split-Prime Condition $w \neq \bar{w}$**: at any single finite place $w$
(violating $w \neq w'$), the local embedding $\mathrm{glOfAdicCompletion}\ E\ 2\ w$ has
non-commuting images, so the split-pair product homomorphism `cmSplitPairAdelicHom` strictly
requires $w \neq \bar{w}$. -/
theorem exists_splitPlace_not_commute_of_eq_prime
    (E : Type*) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    ∃ g₁ g₂ : GL (Fin 2) (w.adicCompletion E),
      AutomorphicForm.glOfAdicCompletion E 2 w g₁ *
          AutomorphicForm.glOfAdicCompletion E 2 w g₂ ≠
        AutomorphicForm.glOfAdicCompletion E 2 w g₂ *
          AutomorphicForm.glOfAdicCompletion E 2 w g₁ := by
  let g₁ : GL (Fin 2) (w.adicCompletion E) := upperUnip2GL (1 : w.adicCompletion E)
  let g₂ : GL (Fin 2) (w.adicCompletion E) := lowerElemGL (le_refl 2)
  refine ⟨g₁, g₂, fun hcomm ↦ ?_⟩
  let ev : GL (Fin 2) (AdeleRing (𝓞 E) E) →* GL (Fin 2) (w.adicCompletion E) :=
    Matrix.GeneralLinearGroup.map ((RestrictedProduct.evalRingHom _ w).comp (RingHom.snd _ _))
  have hev : ∀ g : GL (Fin 2) (w.adicCompletion E),
      ev (AutomorphicForm.glOfAdicCompletion E 2 w g) = g := fun g ↦
    Units.ext (AutomorphicForm.glOfAdicCompletion_def E 2 w g).2
  have hloc := congrArg ev hcomm
  rw [map_mul, map_mul, hev, hev] at hloc
  have h00 := congrArg (fun g : GL (Fin 2) (w.adicCompletion E) ↦ g.val 0 0) hloc
  have hg₂ : ∀ i j : Fin 2, g₂.val i j = if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g₂, lowerElemGL]
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, g₁, upperUnip2GL, hg₂] at h00

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

end
