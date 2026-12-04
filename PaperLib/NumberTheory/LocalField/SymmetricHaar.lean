module

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Symmetric Matrix Lattices, Congruence Jacobians, and Matrix Hensel Square Roots

Over a nonarchimedean local field $F$ with valuation ring $\mathcal{O}_F$, maximal ideal
$\mathfrak{m}_F$, finite residue field $\kappa_F$ of cardinality $q = |\kappa_F|$, and normalized
additive Haar measure $\mu_F$, this module develops the measure-theoretic and $\mathfrak{m}_F$-adic
Hensel foundation of the symmetric matrix space $\mathrm{Sym}_n(F)$:

1. **Symmetric matrix space, fractional lattices, and normalized Haar measures**:
   $\mathrm{Sym}_n(F)$ as an $F$-submodule of $M_n(F)$, upper-triangular coordinate topological
   linear isomorphism $\mathrm{Sym}_n(F) \simeq_L F^{n(n+1)/2}$, open nondegenerate symmetric locus
   $S_n(F) = \{X \in \mathrm{Sym}_n(F) \mid \det X \neq 0\}$, compact open fractional lattices
   $M_n(\mathfrak{m}_F^k)$ and $\mathrm{Sym}_n(\mathfrak{m}_F^k)$, and canonical regular additive
   Haar measures normalized on $M_n(\mathcal{O}_F)$ and $\mathrm{Sym}_n(\mathcal{O}_F)$.
2. **Congruence Jacobian and nullity of the singular locus**: for every $g \in \mathrm{GL}_n(F)$
   and $E \subseteq \mathrm{Sym}_n(F)$, the congruence actions $X \mapsto g X g^{\mathrm{T}}$ and
   $X \mapsto g^{\mathrm{T}} X g$ scale $\mu_{\mathrm{Sym}_n}$ by $|\det g|_F^{n+1}$, and the
   singular locus $\{X \in \mathrm{Sym}_n(F) \mid \det X = 0\}$ has measure zero.
3. **Non-dyadic matrix Hensel square root**: when $2 \in \mathcal{O}_F^\times$ and
   $Z \in M_m(\mathfrak{m}_F^r)$ ($r \ge 1$), the polynomial Newton iteration converges in
   $M_m(\mathcal{O}_F)$ to $R \in \mathrm{GL}_m(\mathcal{O}_F)$ with $R - I_m \in
   M_m(\mathfrak{m}_F^r)$, $R^2 = I_m + Z$, $R Z = Z R$, and $R S = S R^{\mathrm{T}}$ whenever
   $Z S = S Z^{\mathrm{T}}$.

All results are proved under standard Lean axioms.

## Main declarations

* `IsNonarchimedeanLocalField.symSubmodule`, `IsNonarchimedeanLocalField.symCongr`,
  `IsNonarchimedeanLocalField.symCongrTranspose`, `IsNonarchimedeanLocalField.symUpperEquiv`,
  `IsNonarchimedeanLocalField.nondegSymSet`: symmetric matrix space, congruence actions,
  upper-triangular coordinate equivalence, and nondegenerate symmetric locus.
* `IsNonarchimedeanLocalField.matrixLattice`, `IsNonarchimedeanLocalField.symLattice`,
  `IsNonarchimedeanLocalField.matrixAddHaar`, `IsNonarchimedeanLocalField.symAddHaar`: fractional
  lattices and normalized additive Haar measures on $M_n(F)$ and $\mathrm{Sym}_n(F)$.
* `IsNonarchimedeanLocalField.symAddHaar_image_symCongr`,
  `IsNonarchimedeanLocalField.symAddHaar_image_symCongrTranspose`,
  `IsNonarchimedeanLocalField.symAddHaar_compl_nondegSymSet`: congruence Jacobian $|\det g|_F^{n+1}$
  and measure-zero singular locus.
* `IsNonarchimedeanLocalField.exists_integral_matrix_sq_eq_one_add`,
  `IsNonarchimedeanLocalField.exists_matrix_sq_eq_one_add`: non-dyadic matrix Hensel square roots.

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer, 1963, §§91C–92:1; J. W. S. Cassels,
  *Rational Quadratic Forms*, Academic Press, 1978, Chapter 8; A. Weil, *Basic Number Theory*,
  Springer, 1967, Chapter II;
  (`\label{sec:lf_sh_main}`):
  - `\label{def:lf_sh_sym_matrix_haar}`: `IsNonarchimedeanLocalField.symSubmodule`,
    `IsNonarchimedeanLocalField.mkSym`, `IsNonarchimedeanLocalField.symCongr`,
    `IsNonarchimedeanLocalField.symCongrTranspose`, `IsNonarchimedeanLocalField.symDiagonal`,
    `IsNonarchimedeanLocalField.UpperIdx`, `IsNonarchimedeanLocalField.card_upperIdx`,
    `IsNonarchimedeanLocalField.symUpperEquiv`, `IsNonarchimedeanLocalField.nondegSymSet`,
    `IsNonarchimedeanLocalField.isOpen_nondegSymSet`, `IsNonarchimedeanLocalField.matrixLattice`,
    `IsNonarchimedeanLocalField.isOpen_matrixLattice`,
    `IsNonarchimedeanLocalField.isCompact_matrixLattice`, `IsNonarchimedeanLocalField.symLattice`,
    `IsNonarchimedeanLocalField.symUpperEquiv_image_symLattice`,
    `IsNonarchimedeanLocalField.isOpen_symLattice`,
    `IsNonarchimedeanLocalField.isCompact_symLattice`,
    `IsNonarchimedeanLocalField.matrixPositiveCompacts`,
    `IsNonarchimedeanLocalField.symPositiveCompacts`, `IsNonarchimedeanLocalField.matrixAddHaar`,
    `IsNonarchimedeanLocalField.matrixAddHaar_eq_pi`,
    `IsNonarchimedeanLocalField.matrixAddHaar_matrixLattice`,
    `IsNonarchimedeanLocalField.symAddHaar`, `IsNonarchimedeanLocalField.symAddHaar_eq_map_pi`,
    `IsNonarchimedeanLocalField.measurePreserving_symUpperEquiv`,
    `IsNonarchimedeanLocalField.symAddHaar_symLattice`.
  - `\label{thm:lf_sh_congruence_jacobian_singular}`:
    `IsNonarchimedeanLocalField.symAddHaar_image_symCongr`,
    `IsNonarchimedeanLocalField.symAddHaar_image_symCongrTranspose`,
    `IsNonarchimedeanLocalField.symAddHaar_compl_nondegSymSet`.
  - `\label{lem:lf_sh_matrix_hensel_sqrt}`:
    `IsNonarchimedeanLocalField.exists_integral_matrix_sq_eq_one_add`,
    `IsNonarchimedeanLocalField.exists_matrix_sq_eq_one_add`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal Matrix NNRat NNReal Pointwise WithZero

namespace IsNonarchimedeanLocalField

/-! ### 1. Symmetric Matrix Space, Fractional Lattices, and Normalized Haar Measures -/

section SymmetricSpace

/-- The $F$-submodule $\mathrm{Sym}_n(F) \subseteq M_n(F)$ of symmetric $n \times n$ matrices over
a commutative ring $F$. -/
def symSubmodule (F : Type*) [CommRing F] (n : ℕ) : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {X : Matrix (Fin n) (Fin n) F | X.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := fun hX hY ↦ hX.add hY
  smul_mem' := fun c _ hX ↦ hX.smul c

theorem symSubmodule_def (F : Type*) [CommRing F] (n : ℕ) :
    (symSubmodule F n : Set (Matrix (Fin n) (Fin n) F)) =
      {X : Matrix (Fin n) (Fin n) F | X.IsSymm} := by rfl

@[simp, grind =]
theorem mem_symSubmodule_iff {F : Type*} [CommRing F] {n : ℕ} {X : Matrix (Fin n) (Fin n) F} :
    X ∈ symSubmodule F n ↔ X.IsSymm := by rfl

@[simp]
theorem isSymm_coe {F : Type*} [CommRing F] {n : ℕ} (X : symSubmodule F n) :
    (X : Matrix (Fin n) (Fin n) F).IsSymm := (mem_symSubmodule_iff).mp X.2

/-- Constructor bundling a symmetric $n \times n$ matrix into `symSubmodule F n`. -/
def mkSym {F : Type*} [CommRing F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (hX : X.IsSymm) :
    symSubmodule F n := ⟨X, (mem_symSubmodule_iff).mpr hX⟩

theorem mkSym_def {F : Type*} [CommRing F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    (hX : X.IsSymm) : mkSym X hX = ⟨X, (mem_symSubmodule_iff).mpr hX⟩ := by rfl

@[simp, grind =]
theorem coe_mkSym {F : Type*} [CommRing F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    (hX : X.IsSymm) : (mkSym X hX : Matrix (Fin n) (Fin n) F) = X := by rfl

/-- Left congruence action $X \mapsto g X g^{\mathrm{T}}$ on `symSubmodule F n`. -/
def symCongr {F : Type*} [CommRing F] {n : ℕ} (g : Matrix (Fin n) (Fin n) F)
    (X : symSubmodule F n) : symSubmodule F n :=
  mkSym (g * (X : Matrix (Fin n) (Fin n) F) * gᵀ) (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_coe X).eq, Matrix.mul_assoc])

theorem symCongr_def {F : Type*} [CommRing F] {n : ℕ} (g : Matrix (Fin n) (Fin n) F)
    (X : symSubmodule F n) :
    symCongr g X = mkSym (g * (X : Matrix (Fin n) (Fin n) F) * gᵀ) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_coe X).eq, Matrix.mul_assoc]) := by rfl

@[simp, grind =]
theorem coe_symCongr {F : Type*} [CommRing F] {n : ℕ} (g : Matrix (Fin n) (Fin n) F)
    (X : symSubmodule F n) :
    (symCongr g X : Matrix (Fin n) (Fin n) F) = g * (X : Matrix (Fin n) (Fin n) F) * gᵀ := by rfl

@[simp]
theorem symCongr_one {F : Type*} [CommRing F] {n : ℕ} (X : symSubmodule F n) :
    symCongr (1 : Matrix (Fin n) (Fin n) F) X = X := by ext i j; simp

theorem symCongr_mul {F : Type*} [CommRing F] {n : ℕ} (g h : Matrix (Fin n) (Fin n) F)
    (X : symSubmodule F n) : symCongr (g * h) X = symCongr g (symCongr h X) := by
  ext i j; simp [Matrix.mul_assoc]

/-- Right/transpose congruence action $X \mapsto g^{\mathrm{T}} X g$ on `symSubmodule F n`. -/
def symCongrTranspose {F : Type*} [CommRing F] {n : ℕ} (g : Matrix (Fin n) (Fin n) F)
    (X : symSubmodule F n) : symSubmodule F n := symCongr gᵀ X

theorem symCongrTranspose_def {F : Type*} [CommRing F] {n : ℕ} (g : Matrix (Fin n) (Fin n) F) :
    symCongrTranspose g = symCongr gᵀ := by rfl

@[simp, grind =]
theorem coe_symCongrTranspose {F : Type*} [CommRing F] {n : ℕ} (g : Matrix (Fin n) (Fin n) F)
    (X : symSubmodule F n) :
    (symCongrTranspose g X : Matrix (Fin n) (Fin n) F) =
      gᵀ * (X : Matrix (Fin n) (Fin n) F) * g := by simp [symCongrTranspose_def]

/-- Diagonal symmetric matrix $\mathrm{diag}(d_1, \dots, d_n) \in \mathrm{Sym}_n(F)$. -/
def symDiagonal {F : Type*} [CommRing F] {n : ℕ} (d : Fin n → F) : symSubmodule F n :=
  mkSym (Matrix.diagonal d) (Matrix.isSymm_diagonal d)

theorem symDiagonal_def {F : Type*} [CommRing F] {n : ℕ} (d : Fin n → F) :
    symDiagonal d = mkSym (Matrix.diagonal d) (Matrix.isSymm_diagonal d) := by rfl

@[simp, grind =]
theorem coe_symDiagonal {F : Type*} [CommRing F] {n : ℕ} (d : Fin n → F) :
    (symDiagonal d : Matrix (Fin n) (Fin n) F) = Matrix.diagonal d := by rfl

/-- Index type $\{(i, j) \in \{0, \dots, n-1\}^2 \mid i \le j\}$ of upper-triangular matrix
coordinates. -/
abbrev UpperIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≤ p.2}

private def upperPairEquiv (n : ℕ) : (Fin n × Fin n) ⊕ Fin n ≃ UpperIdx n ⊕ UpperIdx n where
  toFun
    | .inl (i, j) => if h : i ≤ j then .inl ⟨(i, j), h⟩ else .inr ⟨(j, i), le_of_not_ge h⟩
    | .inr i => .inr ⟨(i, i), le_rfl⟩
  invFun
    | .inl ⟨(i, j), _⟩ => .inl (i, j)
    | .inr ⟨(i, j), _⟩ => if i = j then .inr i else .inl (j, i)
  left_inv x := by
    rcases x with ⟨i, j⟩ | i
    · by_cases h : i ≤ j
      · simp [h]
      · simp [h, (lt_of_not_ge h).ne]
    · simp
  right_inv y := by
    rcases y with ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩
    · simp [h]
    · by_cases heq : i = j
      · subst heq; simp
      · simp [heq, not_le.mpr (lt_of_le_of_ne h heq)]

/-- The upper-triangular index set `UpperIdx n` has cardinality $n(n + 1)/2$. -/
theorem card_upperIdx (n : ℕ) : Fintype.card (UpperIdx n) = n * (n + 1) / 2 := by
  have hcard := Fintype.card_congr (upperPairEquiv n)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  have : n * (n + 1) = n * n + n := by ring
  omega

/-- Continuous $F$-linear equivalence $\Phi_n : \mathrm{Sym}_n(F) \simeq_L F^{\mathrm{UpperIdx}\,n}$
projecting a symmetric matrix onto its upper-triangular entries. -/
def symUpperEquiv (F : Type*) [CommRing F] [TopologicalSpace F] (n : ℕ) :
    symSubmodule F n ≃L[F] (UpperIdx n → F) where
  toFun X p := (X : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := mkSym
    (Matrix.of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩) (by
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hij : j ≤ i <;> by_cases hji : i ≤ j
      · obtain rfl : i = j := le_antisymm hji hij; simp
      · simp [hij, hji]
      · simp [hij, hji]
      · omega)
  left_inv X := by
    ext i j
    change (if h : i ≤ j then (X : Matrix (Fin n) (Fin n) F) i j
      else (X : Matrix (Fin n) (Fin n) F) j i) = (X : Matrix (Fin n) (Fin n) F) i j
    split_ifs
    · rfl
    · exact (isSymm_coe X).apply i j
  right_inv u := by
    ext ⟨⟨i, j⟩, h⟩
    change (if h' : (i, j).1 ≤ (i, j).2 then u ⟨(i, j), h'⟩ else u ⟨(j, i), le_of_not_ge h'⟩) = _
    rw [dite_eq_left]
  continuous_toFun := continuous_pi fun p ↦ continuous_subtype_val.matrix_elem p.1.1 p.1.2
  continuous_invFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    by_cases h : i ≤ j <;> simp only [Matrix.of_apply, h, ↓reduceDIte] <;>
      exact continuous_apply _) _

@[simp, grind =]
theorem symUpperEquiv_apply {F : Type*} [CommRing F] [TopologicalSpace F] {n : ℕ}
    (X : symSubmodule F n) (p : UpperIdx n) :
    symUpperEquiv F n X p = (X : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 := by rfl

theorem symUpperEquiv_symm_apply_of_le {F : Type*} [CommRing F] [TopologicalSpace F] {n : ℕ}
    (u : UpperIdx n → F) {i j : Fin n} (h : i ≤ j) :
    ((symUpperEquiv F n).symm u : Matrix (Fin n) (Fin n) F) i j = u ⟨(i, j), h⟩ := by
  change (if h' : i ≤ j then u ⟨(i, j), h'⟩ else u ⟨(j, i), le_of_not_ge h'⟩) = _; rw [dite_eq_left]

/-- If $F$ is locally compact, then $\mathrm{Sym}_n(F)$ is locally compact. -/
instance instLocallyCompactSpaceSymSubmodule (F : Type*) [CommRing F] [TopologicalSpace F]
    [LocallyCompactSpace F] (n : ℕ) : LocallyCompactSpace (symSubmodule F n) :=
  (symUpperEquiv F n).toHomeomorph.isClosedEmbedding.locallyCompactSpace

/-- If $F$ is second countable, then $\mathrm{Sym}_n(F)$ is second countable. -/
instance instSecondCountableTopologySymSubmodule (F : Type*) [CommRing F] [TopologicalSpace F]
    [SecondCountableTopology F] (n : ℕ) : SecondCountableTopology (symSubmodule F n) :=
  (symUpperEquiv F n).toHomeomorph.isEmbedding.secondCountableTopology

/-- If $F$ is second countable, then $M_n(F)$ is second countable. -/
scoped instance instSecondCountableTopologyMatrix (F : Type*) [TopologicalSpace F]
    [SecondCountableTopology F] (n : ℕ) : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  let e : Matrix (Fin n) (Fin n) F ≃ₜ (Fin n → Fin n → F) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_id, continuous_invFun := continuous_id }
  e.isEmbedding.secondCountableTopology

/-- Open locus $S_n(F) = \{X \in \mathrm{Sym}_n(F) \mid \det X \neq 0\}$ of nondegenerate symmetric
$n \times n$ matrices. -/
def nondegSymSet (F : Type*) [CommRing F] (n : ℕ) : Set (symSubmodule F n) :=
  {X : symSubmodule F n | (X : Matrix (Fin n) (Fin n) F).det ≠ 0}

theorem nondegSymSet_def (F : Type*) [CommRing F] (n : ℕ) :
    nondegSymSet F n = {X : symSubmodule F n | (X : Matrix (Fin n) (Fin n) F).det ≠ 0} := by rfl

@[simp, grind =]
theorem mem_nondegSymSet_iff {F : Type*} [CommRing F] {n : ℕ} {X : symSubmodule F n} :
    X ∈ nondegSymSet F n ↔ (X : Matrix (Fin n) (Fin n) F).det ≠ 0 := by rfl

end SymmetricSpace

section LatticesAndHaar

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F) in
/-- The nondegenerate symmetric locus $S_n(F) \subseteq \mathrm{Sym}_n(F)$ is open. -/
theorem isOpen_nondegSymSet (n : ℕ) : IsOpen (nondegSymSet F n) :=
  isOpen_compl_singleton.preimage (Continuous.matrix_det continuous_subtype_val)

private theorem isOpen_valuationBall (k : ℤ) : IsOpen (TauCeti.valuationBall F k) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  rw [TauCeti.valuationBall_eq_smul_integer ((TauCeti.isUniformizer_def ϖ).mp hϖ) k]
  exact (Homeomorph.mulLeft₀ ((ϖ ^ k : Fˣ) : F) (ϖ ^ k).ne_zero).isOpenMap _
    Valuation.isOpen_integer

private theorem isCompact_valuationBall (k : ℤ) : IsCompact (TauCeti.valuationBall F k) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  rw [TauCeti.valuationBall_eq_smul_integer ((TauCeti.isUniformizer_def ϖ).mp hϖ) k]
  exact (isCompact_closedBall F 1).image (continuous_const_smul _)

variable (F) in
/-- Fractional matrix lattice $M_n(\mathfrak{m}_F^k) = \{A \in M_n(F) \mid \forall i\,j,\,
A_{ij} \in \mathfrak{m}_F^k\}$ of valuation depth $k \in \mathbb{Z}$. -/
def matrixLattice (n : ℕ) (k : ℤ) : Set (Matrix (Fin n) (Fin n) F) :=
  {A : Matrix (Fin n) (Fin n) F | ∀ i j, A i j ∈ TauCeti.valuationBall F k}

variable (F) in
theorem matrixLattice_def (n : ℕ) (k : ℤ) :
    matrixLattice F n k =
      {A : Matrix (Fin n) (Fin n) F | ∀ i j, A i j ∈ TauCeti.valuationBall F k} := by rfl

@[simp, grind =]
theorem mem_matrixLattice_iff {n : ℕ} {k : ℤ} {A : Matrix (Fin n) (Fin n) F} :
    A ∈ matrixLattice F n k ↔ ∀ i j, A i j ∈ TauCeti.valuationBall F k := by rfl

variable (F) in
theorem matrixLattice_eq_pi (n : ℕ) (k : ℤ) :
    matrixLattice F n k = univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin n ↦
      TauCeti.valuationBall F k := by
  ext A; exact ⟨fun h i _ j _ ↦ (mem_matrixLattice_iff.mp h) i j,
    fun h ↦ mem_matrixLattice_iff.mpr fun i j ↦ h i (mem_univ i) j (mem_univ j)⟩

variable (F) in
theorem matrixLattice_zero (n : ℕ) :
    matrixLattice F n 0 = {A : Matrix (Fin n) (Fin n) F | ∀ i j, A i j ∈ 𝒪[F]} := by
  ext A; simp [TauCeti.valuationBall_zero]

variable (F) in
/-- Fractional matrix lattices $M_n(\mathfrak{m}_F^k)$ are open in $M_n(F)$. -/
theorem isOpen_matrixLattice (n : ℕ) (k : ℤ) : IsOpen (matrixLattice F n k) := by
  rw [matrixLattice_eq_pi]
  exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_set_pi finite_univ fun _ _ ↦
    isOpen_valuationBall k

variable (F) in
/-- Fractional matrix lattices $M_n(\mathfrak{m}_F^k)$ are compact in $M_n(F)$. -/
theorem isCompact_matrixLattice (n : ℕ) (k : ℤ) : IsCompact (matrixLattice F n k) := by
  rw [matrixLattice_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_valuationBall k

variable (F) in
/-- Symmetric fractional lattice $\mathrm{Sym}_n(\mathfrak{m}_F^k) = \mathrm{Sym}_n(F) \cap
M_n(\mathfrak{m}_F^k)$ of valuation depth $k \in \mathbb{Z}$. -/
def symLattice (n : ℕ) (k : ℤ) : Set (symSubmodule F n) :=
  {X : symSubmodule F n | (X : Matrix (Fin n) (Fin n) F) ∈ matrixLattice F n k}

variable (F) in
theorem symLattice_def (n : ℕ) (k : ℤ) :
    symLattice F n k =
      {X : symSubmodule F n | (X : Matrix (Fin n) (Fin n) F) ∈ matrixLattice F n k} := by rfl

@[simp, grind =]
theorem mem_symLattice_iff {n : ℕ} {k : ℤ} {X : symSubmodule F n} :
    X ∈ symLattice F n k ↔ (X : Matrix (Fin n) (Fin n) F) ∈ matrixLattice F n k := by rfl

variable (F) in
theorem symLattice_zero (n : ℕ) :
    symLattice F n 0 =
      {X : symSubmodule F n | ∀ i j, (X : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]} := by
  ext X; simp [matrixLattice_zero]

variable (F) in
/-- Under `symUpperEquiv F n`, the symmetric lattice `symLattice F n k` maps onto the product ball
$(\mathfrak{m}_F^k)^{\mathrm{UpperIdx}\,n}$. -/
theorem symUpperEquiv_image_symLattice (n : ℕ) (k : ℤ) :
    (symUpperEquiv F n) '' (symLattice F n k) =
      univ.pi fun _ : UpperIdx n ↦ TauCeti.valuationBall F k := by
  ext u
  refine ⟨by rintro ⟨X, hX, rfl⟩ p -; exact (mem_matrixLattice_iff.mp hX) p.1.1 p.1.2,
    fun hu ↦ ⟨(symUpperEquiv F n).symm u, ?_, (symUpperEquiv F n).apply_symm_apply u⟩⟩
  rw [mem_symLattice_iff, mem_matrixLattice_iff]; intro i j
  by_cases h : i ≤ j
  · rw [symUpperEquiv_symm_apply_of_le u h]; exact hu ⟨(i, j), h⟩ (mem_univ _)
  · rw [← (isSymm_coe ((symUpperEquiv F n).symm u)).apply i j,
      symUpperEquiv_symm_apply_of_le u (le_of_not_ge h)]
    exact hu ⟨(j, i), le_of_not_ge h⟩ (mem_univ _)

variable (F) in
theorem symLattice_eq_preimage_pi (n : ℕ) (k : ℤ) :
    symLattice F n k =
      (symUpperEquiv F n) ⁻¹' (univ.pi fun _ : UpperIdx n ↦ TauCeti.valuationBall F k) := by
  rw [← symUpperEquiv_image_symLattice F n k, Set.preimage_image_eq _ (symUpperEquiv F n).injective]

variable (F) in
/-- Symmetric fractional lattices $\mathrm{Sym}_n(\mathfrak{m}_F^k)$ are open in
$\mathrm{Sym}_n(F)$. -/
theorem isOpen_symLattice (n : ℕ) (k : ℤ) : IsOpen (symLattice F n k) :=
  (isOpen_matrixLattice F n k).preimage continuous_subtype_val

variable (F) in
/-- Symmetric fractional lattices $\mathrm{Sym}_n(\mathfrak{m}_F^k)$ are compact in
$\mathrm{Sym}_n(F)$. -/
theorem isCompact_symLattice (n : ℕ) (k : ℤ) : IsCompact (symLattice F n k) := by
  have hpre : symLattice F n k =
      (symUpperEquiv F n).symm '' (univ.pi fun _ : UpperIdx n ↦ TauCeti.valuationBall F k) := by
    rw [← symUpperEquiv_image_symLattice, ← Set.image_comp]; ext X; simp
  rw [hpre]
  exact (isCompact_univ_pi fun _ ↦ isCompact_valuationBall k).image
    (symUpperEquiv F n).symm.continuous

variable (F) in
/-- The integral matrix lattice $M_n(\mathcal{O}_F)$ bundled in `PositiveCompacts`. -/
noncomputable def matrixPositiveCompacts (n : ℕ) :
    TopologicalSpace.PositiveCompacts (Matrix (Fin n) (Fin n) F) :=
  ⟨⟨matrixLattice F n 0, isCompact_matrixLattice F n 0⟩, by
    rw [(isOpen_matrixLattice F n 0).interior_eq]
    exact ⟨0, mem_matrixLattice_iff.mpr fun _ _ ↦ TauCeti.zero_mem_valuationBall 0⟩⟩

variable (F) in
/-- The integral symmetric lattice $\mathrm{Sym}_n(\mathcal{O}_F)$ bundled in
`PositiveCompacts`. -/
noncomputable def symPositiveCompacts (n : ℕ) :
    TopologicalSpace.PositiveCompacts (symSubmodule F n) :=
  ⟨⟨symLattice F n 0, isCompact_symLattice F n 0⟩, by
    rw [(isOpen_symLattice F n 0).interior_eq]
    exact ⟨0, mem_symLattice_iff.mpr
      (mem_matrixLattice_iff.mpr fun _ _ ↦ TauCeti.zero_mem_valuationBall 0)⟩⟩

private theorem ennreal_zpow_pow {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxtop : x ≠ ∞) (m : ℤ) (k : ℕ) :
    (x ^ m) ^ k = x ^ (m * (k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← ENNReal.zpow_add hx0 hxtop]; congr 1; push_cast; ring

section HaarMeasures

variable [MeasurableSpace F] [BorelSpace F]

private theorem isAddHaarMeasure_pi_localAddHaar (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι ↦ TauCeti.localAddHaar F).IsAddHaarMeasure := by
  let K_ι : TopologicalSpace.PositiveCompacts (ι → F) :=
    ⟨⟨univ.pi fun _ ↦ (𝒪[F] : Set F), isCompact_univ_pi fun _ ↦ isCompact_closedBall F 1⟩, by
      rw [(isOpen_set_pi finite_univ fun _ _ ↦ Valuation.isOpen_integer).interior_eq]
      exact ⟨0, fun _ _ ↦ zero_mem _⟩⟩
  have heq : addHaarMeasure K_ι = Measure.pi fun _ : ι ↦ TauCeti.localAddHaar F := by
    rw [addHaarMeasure_eq_iff]
    change (Measure.pi fun _ : ι ↦ TauCeti.localAddHaar F) (univ.pi fun _ ↦ (𝒪[F] : Set F)) = 1
    rw [Measure.pi_pi]; simp
  rw [← heq]; infer_instance

variable (F) in
/-- Canonical regular additive Haar measure on $M_n(F)$ normalized by
$\mu_{M_n}(M_n(\mathcal{O}_F)) = 1$. -/
noncomputable def matrixAddHaar (n : ℕ) : Measure (Matrix (Fin n) (Fin n) F) :=
  addHaarMeasure (matrixPositiveCompacts F n)

variable (F) in
theorem matrixAddHaar_def (n : ℕ) :
    matrixAddHaar F n = addHaarMeasure (matrixPositiveCompacts F n) := by rfl

/-- `matrixAddHaar F n` is an additive Haar measure on $M_n(F)$. -/
instance instIsAddHaarMeasureMatrixAddHaar (n : ℕ) : IsAddHaarMeasure (matrixAddHaar F n) := by
  rw [matrixAddHaar_def]; exact isAddHaarMeasure_addHaarMeasure (matrixPositiveCompacts F n)

/-- `matrixAddHaar F n` is a regular measure on $M_n(F)$. -/
instance instRegularMatrixAddHaar (n : ℕ) : Regular (matrixAddHaar F n) := by
  rw [matrixAddHaar_def]; exact regular_addHaarMeasure

/-- `matrixAddHaar F n` is $\sigma$-finite on $M_n(F)$. -/
instance instSigmaFiniteMatrixAddHaar (n : ℕ) : SigmaFinite (matrixAddHaar F n) := by
  rw [matrixAddHaar_def]; exact sigmaFinite_addHaarMeasure

variable (F) in
/-- Normalization of `matrixAddHaar F n` on the integral lattice $M_n(\mathcal{O}_F)$. -/
@[grind =]
theorem matrixAddHaar_zero (n : ℕ) : matrixAddHaar F n (matrixLattice F n 0) = 1 := by
  rw [matrixAddHaar_def]; exact addHaarMeasure_self

variable (F) in
/-- `matrixAddHaar F n` coincides with the $n \times n$ iterated product of
`TauCeti.localAddHaar F`. -/
theorem matrixAddHaar_eq_pi (n : ℕ) :
    matrixAddHaar F n =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F := by
  have hRow : (Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F).IsAddHaarMeasure :=
    isAddHaarMeasure_pi_localAddHaar (F := F) (Fin n)
  let K_mat : TopologicalSpace.PositiveCompacts (Fin n → Fin n → F) :=
    ⟨⟨univ.pi fun _ ↦ univ.pi fun _ ↦ (𝒪[F] : Set F),
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall F 1⟩, by
      change (interior (univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin n ↦ (𝒪[F] : Set F))).Nonempty
      rw [(isOpen_set_pi finite_univ fun _ _ ↦
        isOpen_set_pi finite_univ fun _ _ ↦ Valuation.isOpen_integer).interior_eq]
      exact ⟨0, fun _ _ _ _ ↦ zero_mem _⟩⟩
  have hPi : (Measure.pi fun _ : Fin n ↦
      Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F).IsAddHaarMeasure := by
    have heq : addHaarMeasure K_mat =
        Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F := by
      rw [addHaarMeasure_eq_iff]
      change (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F)
        (univ.pi fun _ ↦ univ.pi fun _ ↦ (𝒪[F] : Set F)) = 1
      rw [Measure.pi_pi]; simp_rw [Measure.pi_pi]; simp
    rw [← heq]; infer_instance
  let K : TopologicalSpace.PositiveCompacts (Fin n → Fin n → F) := matrixPositiveCompacts F n
  have heq : addHaarMeasure K =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F := by
    rw [addHaarMeasure_eq_iff]
    have hK : (K : Set (Fin n → Fin n → F)) =
        univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin n ↦ TauCeti.valuationBall F 0 :=
      matrixLattice_eq_pi F n 0
    change (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F)
      (K : Set (Fin n → Fin n → F)) = 1
    rw [hK, Measure.pi_pi]; simp_rw [Measure.pi_pi]; simp [TauCeti.valuationBall_zero]
  exact heq

variable (F) in
/-- Volume of the fractional matrix lattice $M_n(\mathfrak{m}_F^k)$ under `matrixAddHaar F n`. -/
@[simp, grind =]
theorem matrixAddHaar_matrixLattice (n : ℕ) (k : ℤ) :
    matrixAddHaar F n (matrixLattice F n k) = (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-k * (n ^ 2 : ℤ)) := by
  have hq0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqtop : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [matrixAddHaar_eq_pi, matrixLattice_eq_pi]
  change (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F)
    (univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin n ↦ TauCeti.valuationBall F k) = _
  rw [Measure.pi_pi]; simp_rw [Measure.pi_pi]
  simp only [TauCeti.localAddHaar_valuationBall, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ennreal_zpow_pow hq0 hqtop]
  congr 1; ring

variable (F) in
/-- Canonical regular additive Haar measure on $\mathrm{Sym}_n(F)$ normalized by
$\mu_{\mathrm{Sym}_n}(\mathrm{Sym}_n(\mathcal{O}_F)) = 1$. -/
noncomputable def symAddHaar (n : ℕ) : Measure (symSubmodule F n) :=
  addHaarMeasure (symPositiveCompacts F n)

variable (F) in
theorem symAddHaar_def (n : ℕ) :
    symAddHaar F n = addHaarMeasure (symPositiveCompacts F n) := by rfl

/-- `symAddHaar F n` is an additive Haar measure on $\mathrm{Sym}_n(F)$. -/
instance instIsAddHaarMeasureSymAddHaar (n : ℕ) : IsAddHaarMeasure (symAddHaar F n) := by
  rw [symAddHaar_def]; exact isAddHaarMeasure_addHaarMeasure (symPositiveCompacts F n)

/-- `symAddHaar F n` is a regular measure on $\mathrm{Sym}_n(F)$. -/
instance instRegularSymAddHaar (n : ℕ) : Regular (symAddHaar F n) := by
  rw [symAddHaar_def]; exact regular_addHaarMeasure

/-- `symAddHaar F n` is $\sigma$-finite on $\mathrm{Sym}_n(F)$. -/
instance instSigmaFiniteSymAddHaar (n : ℕ) : SigmaFinite (symAddHaar F n) := by
  rw [symAddHaar_def]; exact sigmaFinite_addHaarMeasure

variable (F) in
/-- Normalization of `symAddHaar F n` on the integral symmetric lattice
$\mathrm{Sym}_n(\mathcal{O}_F)$. -/
@[grind =]
theorem symAddHaar_zero (n : ℕ) : symAddHaar F n (symLattice F n 0) = 1 := by
  rw [symAddHaar_def]; exact addHaarMeasure_self

variable (F) in
/-- `symAddHaar F n` equals the pullback along `symUpperEquiv F n` of the product Haar measure on
`UpperIdx n → F`. -/
theorem symAddHaar_eq_map_pi (n : ℕ) :
    symAddHaar F n =
      (Measure.pi fun _ : UpperIdx n ↦ TauCeti.localAddHaar F).map (symUpperEquiv F n).symm := by
  have hPi : (Measure.pi fun _ : UpperIdx n ↦ TauCeti.localAddHaar F).IsAddHaarMeasure :=
    isAddHaarMeasure_pi_localAddHaar (ι := UpperIdx n)
  have hHaar : IsAddHaarMeasure
      ((Measure.pi fun _ : UpperIdx n ↦ TauCeti.localAddHaar F).map (symUpperEquiv F n).symm) :=
    (symUpperEquiv F n).symm.isAddHaarMeasure_map _
  rw [symAddHaar_def, addHaarMeasure_eq_iff]
  change ((Measure.pi fun _ : UpperIdx n ↦ TauCeti.localAddHaar F).map
    (symUpperEquiv F n).symm.toHomeomorph.toMeasurableEquiv) (symLattice F n 0) = 1
  rw [(symUpperEquiv F n).symm.toHomeomorph.toMeasurableEquiv.map_apply]
  have hpre : (symUpperEquiv F n).symm ⁻¹' symLattice F n 0 =
      univ.pi fun _ : UpperIdx n ↦ TauCeti.valuationBall F 0 := by
    rw [symLattice_eq_preimage_pi]; ext u
    simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
  change (Measure.pi fun _ : UpperIdx n ↦ TauCeti.localAddHaar F)
    ((symUpperEquiv F n).symm ⁻¹' symLattice F n 0) = 1
  rw [hpre, Measure.pi_pi]; simp [TauCeti.valuationBall_zero]

variable (F) in
/-- `symUpperEquiv F n` is measure-preserving from `symAddHaar F n` to the product Haar measure on
`UpperIdx n → F`. -/
theorem measurePreserving_symUpperEquiv (n : ℕ) :
    MeasurePreserving (symUpperEquiv F n) (symAddHaar F n)
      (Measure.pi fun _ : UpperIdx n ↦ TauCeti.localAddHaar F) where
  measurable := (symUpperEquiv F n).continuous.measurable
  map_eq := by
    rw [symAddHaar_eq_map_pi, Measure.map_map (symUpperEquiv F n).continuous.measurable
      (symUpperEquiv F n).symm.continuous.measurable]
    have hcomp : (symUpperEquiv F n : symSubmodule F n → UpperIdx n → F) ∘
        (symUpperEquiv F n).symm = id := by
      ext u p; exact congrFun ((symUpperEquiv F n).apply_symm_apply u) p
    rw [hcomp, Measure.map_id]

variable (F) in
/-- Volume of the symmetric fractional lattice $\mathrm{Sym}_n(\mathfrak{m}_F^k)$ under
`symAddHaar F n`. -/
@[simp, grind =]
theorem symAddHaar_symLattice (n : ℕ) (k : ℤ) :
    symAddHaar F n (symLattice F n k) =
      (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-k * ((n * (n + 1) / 2 : ℕ) : ℤ)) := by
  have hq0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqtop : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [symLattice_eq_preimage_pi, (measurePreserving_symUpperEquiv F n).measure_preimage
      ((MeasurableSet.univ_pi fun _ ↦ (isOpen_valuationBall k).measurableSet).nullMeasurableSet),
    Measure.pi_pi]
  simp only [TauCeti.localAddHaar_valuationBall, Finset.prod_const, Finset.card_univ,
    card_upperIdx, ennreal_zpow_pow hq0 hqtop]

/-! ### 2. Congruence Jacobian and Nullity of the Singular Locus -/

private noncomputable def symCongrEquiv {n : ℕ} (g : GL (Fin n) F) :
    symSubmodule F n ≃L[F] symSubmodule F n where
  toFun := symCongr g.val
  map_add' X Y := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by ext i j; simp
  invFun := symCongr g⁻¹.val
  left_inv X := by rw [← symCongr_mul, Units.inv_mul, symCongr_one]
  right_inv X := by rw [← symCongr_mul, Units.mul_inv, symCongr_one]
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  continuous_invFun :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

private theorem symAddHaar_image_symCongr_eq_mul_zero {n : ℕ} (g : GL (Fin n) F)
    (E : Set (symSubmodule F n)) :
    symAddHaar F n (symCongr (g : Matrix (Fin n) (Fin n) F) '' E) =
      symAddHaar F n (symCongr (g : Matrix (Fin n) (Fin n) F) '' symLattice F n 0) *
        symAddHaar F n E := by
  let e := symCongrEquiv g
  let ν : Measure (symSubmodule F n) := (symAddHaar F n).map e.symm
  have hHaar : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map (symAddHaar F n)
  have hReg : ν.Regular := Regular.map e.symm.toHomeomorph
  have happly : ∀ S : Set (symSubmodule F n),
      ν S = symAddHaar F n (symCongr (g : Matrix (Fin n) (Fin n) F) '' S) := fun S ↦ by
    change ((symAddHaar F n).map e.symm.toHomeomorph.toMeasurableEquiv) S = _
    rw [e.symm.toHomeomorph.toMeasurableEquiv.map_apply]; congr 1; ext Y
    refine ⟨fun hY ↦ ⟨e.symm Y, hY, e.apply_symm_apply Y⟩, ?_⟩
    rintro ⟨X, hX, rfl⟩; change e.symm (e X) ∈ S; rwa [e.symm_apply_apply]
  have hsmul := isAddLeftInvariant_eq_smul_of_regular ν (symAddHaar F n)
  have h0 : ν (symLattice F n 0) = (ν.addHaarScalarFactor (symAddHaar F n) : ℝ≥0∞) := by
    simpa [symAddHaar_zero] using congrArg (fun μ : Measure _ ↦ μ (symLattice F n 0)) hsmul
  have hE := congrArg (fun μ : Measure (symSubmodule F n) ↦ μ E) hsmul
  simp only [smul_apply, nnreal_smul_coe_apply] at hE
  rw [← happly E, hE, ← h0, happly (symLattice F n 0)]

private theorem prod_upperIdx_mul {n : ℕ} (a : Fin n → ℝ≥0∞) :
    (∏ p : UpperIdx n, a p.1.1 * a p.1.2) = (∏ i : Fin n, a i) ^ (n + 1) := by
  rw [Finset.prod_mul_distrib]
  let fR : UpperIdx n ⊕ UpperIdx n → ℝ≥0∞ | .inl p => a p.1.1 | .inr p => a p.1.2
  let fL : (Fin n × Fin n) ⊕ Fin n → ℝ≥0∞ | .inl q => a q.1 | .inr i => a i
  have heq : (∏ x : (Fin n × Fin n) ⊕ Fin n, fL x) = ∏ y : UpperIdx n ⊕ UpperIdx n, fR y :=
    Fintype.prod_equiv (upperPairEquiv n) fL fR fun x ↦ by
      rcases x with ⟨i, j⟩ | i
      · dsimp [upperPairEquiv, fL]; split_ifs <;> rfl
      · rfl
  simp only [Fintype.prod_sum_type, fR, fL, Fintype.prod_prod_type, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at heq
  rw [← heq, Finset.prod_pow, ← pow_succ]

private theorem nnrat_cast_ennreal_mul (x y : ℚ≥0) :
    ((x * y : ℚ≥0) : ℝ≥0∞) = (x : ℝ≥0∞) * (y : ℝ≥0∞) := by
  change (((x * y : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = _; rw [NNRat.cast_mul (α := ℝ≥0)]; rfl

private theorem nnrat_cast_ennreal_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ≥0) :
    ((∏ i ∈ s, f i : ℚ≥0) : ℝ≥0∞) = ∏ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => change (((1 : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = 1; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, nnrat_cast_ennreal_mul, ih]

omit [MeasurableSpace F] [BorelSpace F] in
private theorem coe_normalizedAbsoluteValue_mul (x y : F) :
    ((TauCeti.normalizedAbsoluteValue F (x * y) : ℚ≥0) : ℝ≥0∞) =
      (TauCeti.normalizedAbsoluteValue F x : ℝ≥0∞) *
        (TauCeti.normalizedAbsoluteValue F y : ℝ≥0∞) := by rw [map_mul, nnrat_cast_ennreal_mul]

private theorem symAddHaar_image_diagonal_zero {n : ℕ} (D : Fin n → F) :
    symAddHaar F n (symCongr (Matrix.diagonal D) '' symLattice F n 0) =
      (TauCeti.normalizedAbsoluteValue F (Matrix.diagonal D).det : ℝ≥0∞) ^ (n + 1) := by
  have himg : (symUpperEquiv F n) '' (symCongr (Matrix.diagonal D) '' symLattice F n 0) =
      univ.pi fun p : UpperIdx n ↦ (D p.1.1 * D p.1.2) • (𝒪[F] : Set F) := by
    ext u; refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩ p -
      refine ⟨(X : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2, ?_, ?_⟩
      · have hX' := (mem_matrixLattice_iff.mp (mem_symLattice_iff.mp hX)) p.1.1 p.1.2
        rwa [TauCeti.valuationBall_zero] at hX'
      · simp only [symUpperEquiv_apply, coe_symCongr, Matrix.diagonal_transpose,
          Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]; ring
    · choose v hv using fun p : UpperIdx n ↦ hu p (mem_univ p)
      refine ⟨symCongr (Matrix.diagonal D) ((symUpperEquiv F n).symm v),
        ⟨(symUpperEquiv F n).symm v, ?_, rfl⟩, ?_⟩
      · rw [symLattice_eq_preimage_pi]
        change (symUpperEquiv F n) ((symUpperEquiv F n).symm v) ∈
          univ.pi fun _ : UpperIdx n ↦ TauCeti.valuationBall F 0
        rw [(symUpperEquiv F n).apply_symm_apply]
        exact fun p _ ↦ (TauCeti.valuationBall_zero (K := F)).symm ▸ (hv p).1
      · ext p
        simp only [symUpperEquiv_apply, coe_symCongr, Matrix.diagonal_transpose,
          Matrix.diagonal_mul, Matrix.mul_diagonal, symUpperEquiv_symm_apply_of_le v p.2]
        linear_combination (hv p).2
  have hmeas : symAddHaar F n (symCongr (Matrix.diagonal D) '' symLattice F n 0) =
      (Measure.pi fun _ : UpperIdx n ↦ TauCeti.localAddHaar F)
        ((symUpperEquiv F n) '' (symCongr (Matrix.diagonal D) '' symLattice F n 0)) := by
    rw [symAddHaar_eq_map_pi]
    change ((Measure.pi fun _ : UpperIdx n ↦ TauCeti.localAddHaar F).map
      (symUpperEquiv F n).symm.toHomeomorph.toMeasurableEquiv) _ = _
    rw [(symUpperEquiv F n).symm.toHomeomorph.toMeasurableEquiv.map_apply]; congr 1; ext u
    refine ⟨fun hu ↦ ⟨(symUpperEquiv F n).symm u, hu, (symUpperEquiv F n).apply_symm_apply u⟩, ?_⟩
    rintro ⟨X, hX, rfl⟩
    change ((symUpperEquiv F n).symm (symUpperEquiv F n X)) ∈
      symCongr (Matrix.diagonal D) '' symLattice F n 0
    rwa [(symUpperEquiv F n).symm_apply_apply]
  rw [hmeas, himg, Measure.pi_pi]
  simp only [TauCeti.addHaar_smul_of_isNonarchimedeanLocalField, TauCeti.localAddHaar_integer,
    mul_one, coe_normalizedAbsoluteValue_mul]
  rw [prod_upperIdx_mul (fun i ↦ (TauCeti.normalizedAbsoluteValue F (D i) : ℝ≥0∞)),
    Matrix.det_diagonal, map_prod, nnrat_cast_ennreal_prod]

private theorem symAddHaar_image_unit_integral_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hAB : A * B = 1) (hA : ∀ i j, A i j ∈ 𝒪[F]) (hB : ∀ i j, B i j ∈ 𝒪[F]) :
    symAddHaar F n (symCongr A '' symLattice F n 0) = 1 := by
  suffices hset : symCongr A '' symLattice F n 0 = symLattice F n 0 by rw [hset, symAddHaar_zero]
  have hmap : ∀ {M : Matrix (Fin n) (Fin n) F}, (∀ i j, M i j ∈ 𝒪[F]) →
      ∀ {X : symSubmodule F n}, X ∈ symLattice F n 0 → symCongr M X ∈ symLattice F n 0 := by
    intro M hM X hX; rw [symLattice_zero] at hX ⊢; intro i j
    simp only [coe_symCongr, Matrix.mul_apply, Matrix.transpose_apply]
    exact Subring.sum_mem _ fun k _ ↦
      Subring.mul_mem _ (Subring.sum_mem _ fun l _ ↦ Subring.mul_mem _ (hM i l) (hX l k)) (hM j k)
  ext Y; refine ⟨by rintro ⟨X, hX, rfl⟩; exact hmap hA hX,
    fun hY ↦ ⟨symCongr B Y, hmap hB hY, by rw [← symCongr_mul, hAB, symCongr_one]⟩⟩

variable (F) in
/-- **Congruence Jacobian on $\mathrm{Sym}_n(F)$.** For every $g \in \mathrm{GL}_n(F)$ and every
subset $E \subseteq \mathrm{Sym}_n(F)$, the congruence map $X \mapsto g X g^{\mathrm{T}}$ scales
`symAddHaar F n` by $|\det g|_F^{n+1}$. -/
theorem symAddHaar_image_symCongr {n : ℕ} (g : GL (Fin n) F) (E : Set (symSubmodule F n)) :
    symAddHaar F n (symCongr (g : Matrix (Fin n) (Fin n) F) '' E) =
      (TauCeti.normalizedAbsoluteValue F g.val.det : ℝ≥0∞) ^ (n + 1) * symAddHaar F n E := by
  rw [symAddHaar_image_symCongr_eq_mul_zero]; congr 1
  let P : Matrix (Fin n) (Fin n) F → Prop := fun M ↦
    ∀ _ : IsUnit M.det,
      symAddHaar F n (symCongr M '' symLattice F n 0) =
        (TauCeti.normalizedAbsoluteValue F M.det : ℝ≥0∞) ^ (n + 1)
  have hmul : ∀ A B : Matrix (Fin n) (Fin n) F,
      A.det ≠ 0 → B.det ≠ 0 → P A → P B → P (A * B) := by
    intro A B hAdet hBdet hPA hPB _
    let gA : GL (Fin n) F := Matrix.GeneralLinearGroup.mk'' A (Ne.isUnit hAdet)
    have himg : symCongr (A * B) '' symLattice F n 0 =
        symCongr (gA : Matrix (Fin n) (Fin n) F) '' (symCongr B '' symLattice F n 0) := by
      ext Y; refine ⟨by rintro ⟨X, hX, rfl⟩; exact ⟨symCongr B X, ⟨X, hX, rfl⟩,
          (symCongr_mul A B X).symm⟩,
        by rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨X, hX, symCongr_mul ..⟩⟩
    rw [himg, symAddHaar_image_symCongr_eq_mul_zero gA]
    change symAddHaar F n (symCongr A '' symLattice F n 0) * _ = _
    rw [hPA (Ne.isUnit hAdet), hPB (Ne.isUnit hBdet), Matrix.det_mul,
      coe_normalizedAbsoluteValue_mul, mul_pow]
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val g.det.ne_zero
    (fun D _ _ ↦ symAddHaar_image_diagonal_zero D) (fun t _ ↦ ?_) hmul
    (Units.isUnit (Matrix.GeneralLinearGroup.det g))
  rcases t with ⟨i, j, hij, c⟩
  have hcast1 : (((1 : ℚ≥0) : ℝ≥0∞) ^ (n + 1)) = 1 := by
    change (((1 : ℚ≥0) : ℝ≥0) : ℝ≥0∞) ^ (n + 1) = 1; simp
  simp only [Matrix.TransvectionStruct.toMatrix_mk, Matrix.det_transvection_of_ne i j hij,
    map_one, hcast1]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Matrix.transvection_zero]
  · let d₁ : Fin n → F := Function.update 1 i c
    let d₂ : Fin n → F := Function.update 1 i c⁻¹
    have hd₁ : (Matrix.diagonal d₁).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by by_cases hk : k = i <;> simp [d₁, hk, hc]
    have hd₂ : (Matrix.diagonal d₂).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by by_cases hk : k = i <;> simp [d₂, hk, hc]
    have hconj : Matrix.transvection i j c =
        Matrix.diagonal d₁ * Matrix.transvection i j (1 : F) * Matrix.diagonal d₂ := by
      ext a b
      simp only [Matrix.transvection, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      by_cases hab : a = b
      · subst hab; have hnot : ¬ (i = a ∧ j = a) := fun h ↦ hij (h.1.trans h.2.symm)
        simp only [↓reduceIte, hnot, add_zero, mul_one]
        by_cases hai : a = i <;> simp [d₁, d₂, hai, mul_inv_cancel₀ hc]
      · simp only [hab, ↓reduceIte, zero_add]
        by_cases hia : i = a <;> by_cases hjb : j = b
        · subst hia; subst hjb; simp [d₁, d₂, hij.symm]
        · simp [hia, hjb]
        · simp [hia, hjb]
        · simp [hia, hjb]
    have ht1 : P (Matrix.transvection i j (1 : F)) := fun _ ↦ by
      rw [Matrix.det_transvection_of_ne i j hij, map_one, hcast1]
      refine symAddHaar_image_unit_integral_zero (B := Matrix.transvection i j (-1 : F))
        (by rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
          Matrix.transvection_zero]) ?_ ?_
      · intro a b; simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply]
        exact Subring.add_mem _ (by split_ifs <;> simp) (by split_ifs <;> simp)
      · intro a b; simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply]
        exact Subring.add_mem _ (by split_ifs <;> simp) (by split_ifs <;> simp)
    have hdet1 : (Matrix.transvection i j (1 : F)).det ≠ 0 := by
      rw [Matrix.det_transvection_of_ne i j hij]; exact one_ne_zero
    have hdet1d : (Matrix.diagonal d₁ * Matrix.transvection i j (1 : F)).det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero hd₁ hdet1
    have hprod := hmul _ _ hdet1d hd₂
      (hmul _ _ hd₁ hdet1 (fun _ ↦ symAddHaar_image_diagonal_zero d₁) ht1)
      (fun _ ↦ symAddHaar_image_diagonal_zero d₂)
    rw [hconj, hprod (by rw [← hconj, Matrix.det_transvection_of_ne i j hij]; exact isUnit_one),
      ← hconj, Matrix.det_transvection_of_ne i j hij, map_one, hcast1]

variable (F) in
/-- **Transpose Congruence Jacobian on $\mathrm{Sym}_n(F)$.** For every $g \in \mathrm{GL}_n(F)$
and every subset $E \subseteq \mathrm{Sym}_n(F)$, the congruence map $X \mapsto g^{\mathrm{T}} X g$
scales `symAddHaar F n` by $|\det g|_F^{n+1}$. -/
theorem symAddHaar_image_symCongrTranspose {n : ℕ} (g : GL (Fin n) F)
    (E : Set (symSubmodule F n)) :
    symAddHaar F n (symCongrTranspose (g : Matrix (Fin n) (Fin n) F) '' E) =
      (TauCeti.normalizedAbsoluteValue F g.val.det : ℝ≥0∞) ^ (n + 1) * symAddHaar F n E := by
  let gT : GL (Fin n) F :=
    Matrix.GeneralLinearGroup.mk'' g.valᵀ (by rw [Matrix.det_transpose]; exact g.det.isUnit)
  simpa [symCongrTranspose_def, gT, Matrix.det_transpose] using symAddHaar_image_symCongr F gT E

private def symBlockEquiv (n : ℕ) :
    ((symSubmodule F n × (Fin n → F)) × F) ≃L[F] symSubmodule F (n + 1) where
  toFun p :=
    mkSym (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (p.1.1 : Matrix (Fin n) (Fin n) F) (Matrix.of fun i _ ↦ p.1.2 i)
        (Matrix.of fun _ j ↦ p.1.2 j) (Matrix.of fun _ _ ↦ p.2)))
      ((Matrix.IsSymm.fromBlocks (isSymm_coe p.1.1) (by ext; rfl) (by ext; rfl)).submatrix _)
  map_add' p q := by
    ext i j; obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    rcases i' with i₀ | i₁ <;> rcases j' with j₀ | j₁ <;> simp
  map_smul' c p := by
    ext i j; obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    rcases i' with i₀ | i₁ <;> rcases j' with j₀ | j₁ <;> simp
  invFun X :=
    ((mkSym ((X : Matrix (Fin (n + 1)) (Fin (n + 1)) F).submatrix
        (fun i ↦ finSumFinEquiv (.inl i)) (fun j ↦ finSumFinEquiv (.inl j)))
        ((isSymm_coe X).submatrix _),
      fun i ↦ (X : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr 0))),
      (X : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        (finSumFinEquiv (.inr 0)) (finSumFinEquiv (.inr 0)))
  left_inv p := by rcases p with ⟨⟨A, b⟩, d⟩; ext <;> simp
  right_inv X := by
    ext i j; obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    rcases i' with i₀ | i₁ <;> rcases j' with j₀ | j₁
    · simp
    · rw [Fin.eq_zero j₁]; simp
    · rw [Fin.eq_zero i₁]
      simpa using (isSymm_coe X).apply (finSumFinEquiv (.inr 0)) (finSumFinEquiv (.inl j₀))
    · rw [Fin.eq_zero i₁, Fin.eq_zero j₁]; simp
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    rcases i' with i₀ | i₁ <;> rcases j' with j₀ | j₁ <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).matrix_elem i₀ j₀
    · exact (continuous_apply i₀).comp (continuous_snd.comp continuous_fst)
    · exact (continuous_apply j₀).comp (continuous_snd.comp continuous_fst)
    · exact continuous_snd) _
  continuous_invFun := Continuous.prodMk (Continuous.prodMk
    (Continuous.subtype_mk (continuous_matrix fun _ _ ↦ continuous_subtype_val.matrix_elem _ _) _)
    (continuous_pi fun _ ↦ continuous_subtype_val.matrix_elem _ _))
    (continuous_subtype_val.matrix_elem _ _)

variable (F) in
/-- **Nullity of the singular symmetric locus.** Over any nonarchimedean local field $F$, the set
$\{X \in \mathrm{Sym}_n(F) \mid \det X = 0\}$ has `symAddHaar F n`-measure zero. -/
theorem symAddHaar_compl_nondegSymSet (n : ℕ) : symAddHaar F n (nondegSymSet F n)ᶜ = 0 := by
  induction n with
  | zero => have hemp : (nondegSymSet F 0)ᶜ = ∅ := by ext X; simp
            simp [hemp]
  | succ n ih =>
    let μB : Measure (Fin n → F) := Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F
    let μP : Measure ((symSubmodule F n × (Fin n → F)) × F) :=
      ((symAddHaar F n).prod μB).prod (TauCeti.localAddHaar F)
    have hHaarB : μB.IsAddHaarMeasure := isAddHaarMeasure_pi_localAddHaar (Fin n)
    have hHaarP : μP.IsAddHaarMeasure := inferInstance
    have hmapHaar : (μP.map (symBlockEquiv n)).IsAddHaarMeasure :=
      (symBlockEquiv n).isAddHaarMeasure_map μP
    have hsymEq : symAddHaar F (n + 1) = μP.map (symBlockEquiv n) := by
      rw [symAddHaar_def, addHaarMeasure_eq_iff]
      change (μP.map (symBlockEquiv n).toHomeomorph.toMeasurableEquiv)
        (symLattice F (n + 1) 0) = 1
      rw [(symBlockEquiv n).toHomeomorph.toMeasurableEquiv.map_apply]
      have hpre : (symBlockEquiv n) ⁻¹' symLattice F (n + 1) 0 =
          (symLattice F n 0 ×ˢ (univ.pi fun _ ↦ (𝒪[F] : Set F))) ×ˢ (𝒪[F] : Set F) := by
        ext ⟨⟨A, b⟩, d⟩
        simp only [mem_preimage, mem_prod, symLattice_zero,
          Set.mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left]
        refine ⟨fun h ↦ ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ?_⟩, fun ⟨⟨hA, hb⟩, hd⟩ i j ↦ ?_⟩
        · simpa [symBlockEquiv] using h (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j))
        · simpa [symBlockEquiv] using h (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr 0))
        · simpa [symBlockEquiv] using h (finSumFinEquiv (.inr 0)) (finSumFinEquiv (.inr 0))
        · obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
          obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
          rcases i' with i₀ | i₁ <;> rcases j' with j₀ | j₁
          · simpa [symBlockEquiv] using hA i₀ j₀
          · simpa [symBlockEquiv] using hb i₀
          · simpa [symBlockEquiv] using hb j₀
          · simpa [symBlockEquiv] using hd
      change μP ((symBlockEquiv n) ⁻¹' symLattice F (n + 1) 0) = 1
      rw [hpre, Measure.prod_prod, Measure.prod_prod, symAddHaar_zero, Measure.pi_pi]; simp
    set S : Set ((symSubmodule F n × (Fin n → F)) × F) :=
      (symBlockEquiv n) ⁻¹' (nondegSymSet F (n + 1))ᶜ
    have hclosed : MeasurableSet (nondegSymSet F (n + 1))ᶜ :=
      (isOpen_nondegSymSet F (n + 1)).isClosed_compl.measurableSet
    have hpreMeas : MeasurableSet S := hclosed.preimage (symBlockEquiv n).continuous.measurable
    have hmeasSlice : Measurable fun p : symSubmodule F n × (Fin n → F) ↦
        TauCeti.localAddHaar F (Prod.mk p ⁻¹' S) := by
      have heq : (fun p : symSubmodule F n × (Fin n → F) ↦
          TauCeti.localAddHaar F (Prod.mk p ⁻¹' S)) =
          fun p ↦ ∫⁻ d, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, d) ∂(TauCeti.localAddHaar F) := by
        ext p
        have hInd : (fun d : F ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, d)) =
            (Prod.mk p ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext d; by_cases hd : (p, d) ∈ S <;> simp [hd]
        rw [hInd, lintegral_indicator (hpreMeas.preimage measurable_prodMk_left)]; simp
      rw [heq]; exact (measurable_const.indicator hpreMeas).lintegral_prod_right'
    rw [hsymEq, Measure.map_apply (symBlockEquiv n).continuous.measurable hclosed,
      Measure.prod_apply hpreMeas, lintegral_eq_zero_iff hmeasSlice]
    have hae : ∀ᵐ p : symSubmodule F n × (Fin n → F) ∂((symAddHaar F n).prod μB),
        p.1 ∈ nondegSymSet F n := by
      rw [ae_iff]
      have hsub : {p : symSubmodule F n × (Fin n → F) | p.1 ∉ nondegSymSet F n} =
          (nondegSymSet F n)ᶜ ×ˢ univ := by ext p; simp
      rw [hsub, Measure.prod_prod, ih, zero_mul]
    filter_upwards [hae] with ⟨A, b⟩ hA
    let _ : Invertible (A : Matrix (Fin n) (Fin n) F) :=
      ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hA)).invertible
    set B : Matrix (Fin n) (Fin 1) F := Matrix.of fun i _ ↦ b i
    set C : Matrix (Fin 1) (Fin n) F := Matrix.of fun _ j ↦ b j
    set c : F := (C * ⅟(A : Matrix (Fin n) (Fin n) F) * B) 0 0
    have hset : Prod.mk (A, b) ⁻¹' S = ({c} : Set F) := by
      ext d
      simp only [S, mem_preimage, mem_compl_iff, mem_nondegSymSet_iff, mem_singleton_iff]
      push Not
      have hblk : ((symBlockEquiv n ((A, b), d) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)).det =
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (A : Matrix (Fin n) (Fin n) F) B C
              (Matrix.of fun _ _ : Fin 1 ↦ d))).det := rfl
      rw [hblk, Matrix.det_reindex_self, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one,
        Matrix.sub_apply, Matrix.of_apply, mul_eq_zero, or_iff_right hA, sub_eq_zero]
    change TauCeti.localAddHaar F (Prod.mk (A, b) ⁻¹' S) = 0; rw [hset]
    exact TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField
      (TauCeti.localAddHaar F) c

end HaarMeasures

end LatticesAndHaar

/-! ### 3. Non-Dyadic Matrix Hensel Square Root -/

section HenselSqrt

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private noncomputable def newtonStep {m : ℕ} (half : 𝒪[F]) (Z₀ R : Matrix (Fin m) (Fin m) 𝒪[F]) :
    Matrix (Fin m) (Fin m) 𝒪[F] := R - half • (R ^ 2 - (1 + Z₀))

private noncomputable def newtonSeq {m : ℕ} (half : 𝒪[F]) (Z₀ : Matrix (Fin m) (Fin m) 𝒪[F]) :
    ℕ → Matrix (Fin m) (Fin m) 𝒪[F]
  | 0 => 1
  | k + 1 => newtonStep half Z₀ (newtonSeq half Z₀ k)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem newtonSeq_comm {m : ℕ} (half : 𝒪[F]) {Z₀ M : Matrix (Fin m) (Fin m) 𝒪[F]}
    (hZM : Z₀ * M = M * Z₀) (k : ℕ) : newtonSeq half Z₀ k * M = M * newtonSeq half Z₀ k := by
  induction k with
  | zero => simp [newtonSeq]
  | succ k ih =>
    have hsq : newtonSeq half Z₀ k ^ 2 * M = M * newtonSeq half Z₀ k ^ 2 := by
      rw [sq, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
    simp only [newtonSeq, newtonStep, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      ih, hsq, hZM]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem newtonSeq_transpose_intertwine {m : ℕ} (half : 𝒪[F])
    {Z₀ S₀ : Matrix (Fin m) (Fin m) 𝒪[F]} (hZS : Z₀ * S₀ = S₀ * Z₀ᵀ) (k : ℕ) :
    newtonSeq half Z₀ k * S₀ = S₀ * (newtonSeq half Z₀ k)ᵀ := by
  induction k with
  | zero => simp [newtonSeq]
  | succ k ih =>
    have hsq : newtonSeq half Z₀ k ^ 2 * S₀ = S₀ * (newtonSeq half Z₀ k ^ 2)ᵀ := by
      rw [sq, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ih, Matrix.transpose_mul, Matrix.mul_assoc]
    simp only [newtonSeq, newtonStep, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, ih, hsq, hZS]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem newtonStep_sq_sub {m : ℕ} {half : 𝒪[F]} (hhalf : 2 * half = 1)
    {Z₀ R : Matrix (Fin m) (Fin m) 𝒪[F]}
    (hcomm : R * (R ^ 2 - (1 + Z₀)) = (R ^ 2 - (1 + Z₀)) * R) :
    (newtonStep half Z₀ R) ^ 2 - (1 + Z₀) =
      (1 - R) * (R ^ 2 - (1 + Z₀)) + (half * half) • ((R ^ 2 - (1 + Z₀)) ^ 2) := by
  set E := R ^ 2 - (1 + Z₀)
  have h2 : half • (R * E) + half • (E * R) = R * E := by
    rw [← hcomm, ← add_smul, ← two_mul, hhalf, one_smul]
  have h1 : (R - half • E) ^ 2 - (1 + Z₀) =
      E - (half • (R * E) + half • (E * R)) + (half * half) • (E ^ 2) := by
    simp only [E, sq]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
  rw [newtonStep, h1, h2, Matrix.sub_mul, Matrix.one_mul]

private theorem matrix_mul_mem_ideal_pow {m a b : ℕ} {A B : Matrix (Fin m) (Fin m) 𝒪[F]}
    (hA : ∀ i j, A i j ∈ 𝓂[F] ^ a) (hB : ∀ i j, B i j ∈ 𝓂[F] ^ b) (i j : Fin m) :
    (A * B) i j ∈ 𝓂[F] ^ (a + b) := by
  rw [Matrix.mul_apply, pow_add]
  exact Submodule.sum_mem _ fun l _ ↦ Ideal.mul_mem_mul (hA i l) (hB l j)

private theorem newtonSeq_bounds {m r : ℕ} (hr : 1 ≤ r) {half : 𝒪[F]} (hhalf : 2 * half = 1)
    {Z₀ : Matrix (Fin m) (Fin m) 𝒪[F]} (hZ₀ : ∀ i j, Z₀ i j ∈ 𝓂[F] ^ r) (k : ℕ) :
    (∀ i j, (newtonSeq half Z₀ k - 1) i j ∈ 𝓂[F] ^ r) ∧
      (∀ i j, ((newtonSeq half Z₀ k ^ 2 - (1 + Z₀)) : Matrix (Fin m) (Fin m) 𝒪[F]) i j ∈
        𝓂[F] ^ (k + r)) := by
  induction k with
  | zero =>
    refine ⟨fun i j ↦ by simp [newtonSeq], fun i j ↦ ?_⟩
    have hE0 : (newtonSeq half Z₀ 0 ^ 2 - (1 + Z₀) : Matrix (Fin m) (Fin m) 𝒪[F]) = -Z₀ := by
      simp [newtonSeq]
    rw [hE0, Matrix.neg_apply, zero_add]; exact Submodule.neg_mem _ (hZ₀ i j)
  | succ k ih =>
    rcases ih with ⟨hR, hE⟩
    have hstep : ∀ i j, (newtonSeq half Z₀ (k + 1) - newtonSeq half Z₀ k) i j ∈ 𝓂[F] ^ (k + r) := by
      intro i j
      have hdiff : newtonSeq half Z₀ (k + 1) - newtonSeq half Z₀ k =
          -(half • (newtonSeq half Z₀ k ^ 2 - (1 + Z₀))) := by
        simp [newtonSeq, newtonStep, sub_eq_add_neg]
      rw [hdiff, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (hE i j))
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hdecomp : newtonSeq half Z₀ (k + 1) - 1 =
          (newtonSeq half Z₀ (k + 1) - newtonSeq half Z₀ k) + (newtonSeq half Z₀ k - 1) := by abel
      rw [hdecomp, Matrix.add_apply]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_add_left r k) (hstep i j)) (hR i j)
    · have hcomm : newtonSeq half Z₀ k * (newtonSeq half Z₀ k ^ 2 - (1 + Z₀)) =
          (newtonSeq half Z₀ k ^ 2 - (1 + Z₀)) * newtonSeq half Z₀ k := by
        have hRZ := newtonSeq_comm half (rfl : Z₀ * Z₀ = Z₀ * Z₀) k
        have hRsq : newtonSeq half Z₀ k * newtonSeq half Z₀ k ^ 2 =
            newtonSeq half Z₀ k ^ 2 * newtonSeq half Z₀ k := by rw [sq, Matrix.mul_assoc]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul, hRsq, hRZ]
      have hrew : ((newtonSeq half Z₀ (k + 1) ^ 2 - (1 + Z₀)) : Matrix (Fin m) (Fin m) 𝒪[F]) i j =
          ((newtonStep half Z₀ (newtonSeq half Z₀ k)) ^ 2 - (1 + Z₀) :
            Matrix (Fin m) (Fin m) 𝒪[F]) i j := rfl
      rw [hrew, newtonStep_sq_sub hhalf hcomm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1R : ∀ a b, (1 - newtonSeq half Z₀ k) a b ∈ 𝓂[F] ^ r := fun a b ↦ by
        have : (1 - newtonSeq half Z₀ k) a b = -((newtonSeq half Z₀ k - 1) a b) := by simp
        rw [this]; exact Submodule.neg_mem _ (hR a b)
      have hterm1 : (((1 - newtonSeq half Z₀ k) * (newtonSeq half Z₀ k ^ 2 - (1 + Z₀)) :
          Matrix (Fin m) (Fin m) 𝒪[F])) i j ∈ 𝓂[F] ^ (k + 1 + r) :=
        Ideal.pow_le_pow_right (by omega) (matrix_mul_mem_ideal_pow h1R hE i j)
      have hsqE : ∀ a b,
          ((newtonSeq half Z₀ k ^ 2 - (1 + Z₀)) ^ 2 : Matrix (Fin m) (Fin m) 𝒪[F]) a b ∈
            𝓂[F] ^ ((k + r) + (k + r)) := fun a b ↦ by
        rw [sq]; exact matrix_mul_mem_ideal_pow hE hE a b
      exact Ideal.add_mem _ hterm1
        (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (hsqE i j)))

private theorem smodeq_ideal_pow_iff {x y : 𝒪[F]} {k : ℕ} :
    x ≡ y [SMOD (𝓂[F] ^ k • (⊤ : Submodule 𝒪[F] 𝒪[F]))] ↔ x - y ∈ 𝓂[F] ^ k := by
  rw [SModEq.sub_mem]; simp

private theorem mem_maximalIdeal_pow_iff_val {n : ℕ} {x : 𝒪[F]} :
    x ∈ 𝓂[F] ^ n ↔ (x : F) ∈ TauCeti.valuationBall F n := by
  rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall n]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy⟩

private theorem isAdicComplete_maximalIdeal : IsAdicComplete 𝓂[F] 𝒪[F] where
  prec' {f} hf := by
    let B : ℕ → Set 𝒪[F] := fun n ↦ {y : 𝒪[F] | f n - y ∈ 𝓂[F] ^ n}
    have hBclosed : ∀ n : ℕ, IsClosed (B n) := fun n ↦ by
      have heq : B n = (fun y : 𝒪[F] ↦ (f n : F) - (y : F)) ⁻¹' TauCeti.valuationBall F n := by
        ext y; exact mem_maximalIdeal_pow_iff_val
      rw [heq]; exact (isCompact_valuationBall n).isClosed.preimage
        (continuous_const.sub continuous_subtype_val)
    have hBanti : Antitone B := fun a b hab y hy ↦ by
      change f a - y ∈ 𝓂[F] ^ a
      have : f a - y = (f a - f b) + (f b - y) := by abel
      rw [this]; exact Ideal.add_mem _ (smodeq_ideal_pow_iff.mp (hf hab))
        (Ideal.pow_le_pow_right hab hy)
    have hcomp : CompactSpace 𝒪[F] := isCompact_iff_compactSpace.mp (isCompact_closedBall F 1)
    have hnonempty : (⋂ n : ℕ, B n).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed B hBclosed (by simpa using hemp)
      let N : ℕ := t.sup id
      have hfN : f N ∈ ⋂ i ∈ t, B i := mem_iInter₂.mpr fun i hi ↦
        hBanti (Finset.le_sup (f := id) hi) (by change f N - f N ∈ 𝓂[F] ^ N; simp)
      exact Set.disjoint_left.mp ht (mem_univ _) hfN
    obtain ⟨L, hL⟩ := hnonempty
    exact ⟨L, fun n ↦ smodeq_ideal_pow_iff.mpr (mem_iInter.mp hL n)⟩
  haus' x h := by
    ext; by_contra hxne
    have hxne0 : (x : F) ≠ 0 := hxne
    let u : Fˣ := Units.mk0 (x : F) hxne0
    let k : ℕ := (TauCeti.normalizedValuation F u).toAdd.toNat + 1
    have hxk : (x : F) ∈ TauCeti.valuationBall F k :=
      mem_maximalIdeal_pow_iff_val.mp (by simpa using smodeq_ideal_pow_iff.mp (h k))
    rcases (TauCeti.mem_valuationBall_iff).mp hxk with h0 | hval
    · exact hxne0 h0
    · change WithZero.exp (k : ℤ) ≤ TauCeti.normalizedValuationWithZero F (u : F) at hval
      have hexp : (TauCeti.normalizedValuation F u : ℤᵐ⁰) =
          WithZero.exp (TauCeti.normalizedValuation F u).toAdd := by
        rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
      rw [TauCeti.normalizedValuationWithZero_coe u, hexp, WithZero.exp_le_exp] at hval
      have := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mp x.2; omega

variable (F) in
/-- Integral non-dyadic matrix Hensel square root over $\mathcal{O}_F$. -/
theorem exists_integral_matrix_sq_eq_one_add (h2u : IsUnit (2 : 𝒪[F])) {m r : ℕ} (hr : 1 ≤ r)
    {Z₀ : Matrix (Fin m) (Fin m) 𝒪[F]} (hZ₀ : ∀ i j, Z₀ i j ∈ 𝓂[F] ^ r) :
    ∃ R : GL (Fin m) 𝒪[F],
      (∀ i j, (R.val - 1) i j ∈ 𝓂[F] ^ r) ∧ R.val ^ 2 = 1 + Z₀ ∧ R.val * Z₀ = Z₀ * R.val ∧
      ∀ S₀ : Matrix (Fin m) (Fin m) 𝒪[F], Z₀ * S₀ = S₀ * Z₀ᵀ → R.val * S₀ = S₀ * R.valᵀ := by
  let half : 𝒪[F] := ((h2u.unit⁻¹ : 𝒪[F]ˣ) : 𝒪[F])
  have hhalf : 2 * half = 1 := by
    have hu : ((h2u.unit * h2u.unit⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by simp
    rwa [Units.val_mul, h2u.unit_spec] at hu
  have hcauchy : ∀ (i j : Fin m) {a b : ℕ}, a ≤ b →
      newtonSeq half Z₀ a i j ≡ newtonSeq half Z₀ b i j
        [SMOD (𝓂[F] ^ a • (⊤ : Submodule 𝒪[F] 𝒪[F]))] := by
    intro i j a b hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      refine (ih (Nat.le_add_right a d)).trans (smodeq_ideal_pow_iff.mpr ?_)
      have hdiff : newtonSeq half Z₀ (a + d) - newtonSeq half Z₀ (a + d + 1) =
          half • (newtonSeq half Z₀ (a + d) ^ 2 - (1 + Z₀)) := by simp [newtonSeq, newtonStep]
      change (newtonSeq half Z₀ (a + d) - newtonSeq half Z₀ (a + d + 1)) i j ∈ 𝓂[F] ^ a
      rw [hdiff, Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega)
        ((newtonSeq_bounds hr hhalf hZ₀ (a + d)).2 i j))
  choose Rlim hRlim using fun i j ↦
    (isAdicComplete_maximalIdeal (F := F)).toIsPrecomplete.prec (hcauchy i j)
  let Rmat : Matrix (Fin m) (Fin m) 𝒪[F] := Matrix.of Rlim
  have hRapprox : ∀ (k : ℕ) (i j : Fin m), (newtonSeq half Z₀ k - Rmat) i j ∈ 𝓂[F] ^ k :=
    fun k i j ↦ by rw [Matrix.sub_apply, ← smodeq_ideal_pow_iff]; exact hRlim i j k
  have hRdiff : ∀ (k : ℕ) (a b : Fin m), (Rmat - newtonSeq half Z₀ k) a b ∈ 𝓂[F] ^ k :=
    fun k a b ↦ by
      have : (Rmat - newtonSeq half Z₀ k) a b = -((newtonSeq half Z₀ k - Rmat) a b) := by simp
      rw [this]; exact Submodule.neg_mem _ (hRapprox k a b)
  have hRmod_r : ∀ i j, (Rmat - 1) i j ∈ 𝓂[F] ^ r := fun i j ↦ by
    have : Rmat - 1 = (newtonSeq half Z₀ r - 1) - (newtonSeq half Z₀ r - Rmat) := by abel
    rw [this, Matrix.sub_apply]
    exact Ideal.sub_mem _ ((newtonSeq_bounds hr hhalf hZ₀ r).1 i j) (hRapprox r i j)
  have hRunit : IsUnit Rmat := by
    rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.notMem_maximalIdeal]; intro hdet
    have hres_mat : Rmat.map (IsLocalRing.residue 𝒪[F]) = 1 := by
      ext i j; rw [Matrix.map_apply]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, ← map_one (IsLocalRing.residue 𝒪[F]), ← sub_eq_zero,
          ← map_sub, IsLocalRing.residue_eq_zero_iff]
        exact Ideal.pow_le_self (by omega : r ≠ 0) (by simpa [Matrix.sub_apply] using hRmod_r i i)
      · rw [Matrix.one_apply_ne hij, IsLocalRing.residue_eq_zero_iff]
        exact Ideal.pow_le_self (by omega : r ≠ 0)
          (by simpa [Matrix.sub_apply, Matrix.one_apply_ne hij] using hRmod_r i j)
    have hres_det : IsLocalRing.residue 𝒪[F] Rmat.det = 1 := by
      rw [RingHom.map_det]; change (Rmat.map (IsLocalRing.residue 𝒪[F])).det = 1
      rw [hres_mat, Matrix.det_one]
    rw [(IsLocalRing.residue_eq_zero_iff Rmat.det).mpr hdet] at hres_det; exact zero_ne_one hres_det
  have h0 : ∀ (M : Matrix (Fin m) (Fin m) 𝒪[F]) a b, M a b ∈ 𝓂[F] ^ 0 := fun _ _ _ ↦ by simp
  refine ⟨hRunit.unit, ?_, ?_, ?_, ?_⟩
  · rw [hRunit.unit_spec]; exact hRmod_r
  · rw [hRunit.unit_spec]; ext i j : 1
    refine (isAdicComplete_maximalIdeal (F := F)).toIsHausdorff.eq_iff_smodEq.mpr fun k ↦
      smodeq_ideal_pow_iff.mpr ?_
    have hid : Rmat ^ 2 - (1 + Z₀) = (Rmat - newtonSeq half Z₀ k) * Rmat +
        newtonSeq half Z₀ k * (Rmat - newtonSeq half Z₀ k) +
        (newtonSeq half Z₀ k ^ 2 - (1 + Z₀)) := by
      simp only [sq, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [← Matrix.sub_apply, hid, Matrix.add_apply, Matrix.add_apply]
    exact Ideal.add_mem _ (Ideal.add_mem _
        (by simpa using matrix_mul_mem_ideal_pow (hRdiff k) (h0 Rmat) i j)
        (by simpa using matrix_mul_mem_ideal_pow (h0 _) (hRdiff k) i j))
      (Ideal.pow_le_pow_right (Nat.le_add_right k r) ((newtonSeq_bounds hr hhalf hZ₀ k).2 i j))
  · rw [hRunit.unit_spec]; ext i j : 1
    refine (isAdicComplete_maximalIdeal (F := F)).toIsHausdorff.eq_iff_smodEq.mpr fun k ↦
      smodeq_ideal_pow_iff.mpr ?_
    have hid : Rmat * Z₀ - Z₀ * Rmat =
        (Rmat - newtonSeq half Z₀ k) * Z₀ + Z₀ * (newtonSeq half Z₀ k - Rmat) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, newtonSeq_comm half (rfl : Z₀ * Z₀ = Z₀ * Z₀) k]
      abel
    rw [← Matrix.sub_apply, hid, Matrix.add_apply]
    exact Ideal.add_mem _ (by simpa using matrix_mul_mem_ideal_pow (hRdiff k) (h0 Z₀) i j)
      (by simpa using matrix_mul_mem_ideal_pow (h0 Z₀) (hRapprox k) i j)
  · intro S₀ hZS; rw [hRunit.unit_spec]; ext i j : 1
    refine (isAdicComplete_maximalIdeal (F := F)).toIsHausdorff.eq_iff_smodEq.mpr fun k ↦
      smodeq_ideal_pow_iff.mpr ?_
    have hid : Rmat * S₀ - S₀ * Rmatᵀ =
        (Rmat - newtonSeq half Z₀ k) * S₀ + S₀ * (newtonSeq half Z₀ k - Rmat)ᵀ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub,
        newtonSeq_transpose_intertwine half hZS k]; abel
    rw [← Matrix.sub_apply, hid, Matrix.add_apply]
    have hT : ∀ a b, (newtonSeq half Z₀ k - Rmat)ᵀ a b ∈ 𝓂[F] ^ k := fun a b ↦ hRapprox k b a
    exact Ideal.add_mem _ (by simpa using matrix_mul_mem_ideal_pow (hRdiff k) (h0 S₀) i j)
      (by simpa using matrix_mul_mem_ideal_pow (h0 S₀) hT i j)

variable (F) in
/-- **Non-dyadic matrix Hensel square root.** Assume $2 \in \mathcal{O}_F^\times$, $r \ge 1$, and
$Z \in M_m(\mathfrak{m}_F^r)$. Then there exists $R \in \mathrm{GL}_m(\mathcal{O}_F)$ such that
$R - I_m \in M_m(\mathfrak{m}_F^r)$, $R^2 = I_m + Z$, $R Z = Z R$, and $R S = S R^{\mathrm{T}}$
for every $S \in M_m(F)$ satisfying $Z S = S Z^{\mathrm{T}}$. -/
theorem exists_matrix_sq_eq_one_add (h2u : IsUnit (2 : 𝒪[F])) {m r : ℕ} (hr : 1 ≤ r)
    {Z : Matrix (Fin m) (Fin m) F} (hZ : Z ∈ matrixLattice F m r) :
    ∃ R : GL (Fin m) 𝒪[F],
      (R.val.map (algebraMap 𝒪[F] F)) - 1 ∈ matrixLattice F m r ∧
      (R.val.map (algebraMap 𝒪[F] F)) ^ 2 = 1 + Z ∧
      (R.val.map (algebraMap 𝒪[F] F)) * Z = Z * (R.val.map (algebraMap 𝒪[F] F)) ∧
      ∀ S : Matrix (Fin m) (Fin m) F, Z * S = S * Zᵀ →
        (R.val.map (algebraMap 𝒪[F] F)) * S = S * (R.val.map (algebraMap 𝒪[F] F))ᵀ := by
  have hZentry : ∀ i j, ∃ z : 𝒪[F], z ∈ 𝓂[F] ^ r ∧ (z : F) = Z i j := fun i j ↦ by
    have hij := (mem_matrixLattice_iff.mp hZ) i j
    rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall r] at hij; exact hij
  choose Z₀f hZ₀mem hZ₀eq using hZentry
  let Z₀ : Matrix (Fin m) (Fin m) 𝒪[F] := Matrix.of Z₀f
  have hZ₀map : Z₀.map (algebraMap 𝒪[F] F) = Z := by ext i j; exact hZ₀eq i j
  obtain ⟨R, hRmod, hRsq, hRZ, hRS⟩ :=
    exists_integral_matrix_sq_eq_one_add F h2u hr (Z₀ := Z₀) hZ₀mem
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rw [mem_matrixLattice_iff]; intro i j
    rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall r]
    refine ⟨(R.val - 1) i j, hRmod i j, ?_⟩
    simp only [Matrix.sub_apply, Matrix.one_apply]; split_ifs <;> rfl
  · have h := congrArg (RingHom.mapMatrix (algebraMap 𝒪[F] F)) hRsq
    rwa [map_pow, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hZ₀map] at h
  · have h := congrArg (RingHom.mapMatrix (algebraMap 𝒪[F] F)) hRZ
    rwa [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hZ₀map] at h
  · intro S hZS
    have hdenom : ∀ i j, ∃ (a : 𝒪[F]) (d : nonZeroDivisors 𝒪[F]),
        (algebraMap 𝒪[F] F) (d : 𝒪[F]) * S i j = (algebraMap 𝒪[F] F) a := fun i j ↦ by
      obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.mk'_surjective (nonZeroDivisors 𝒪[F]) (S i j)
      exact ⟨a, d, by rw [← had]; exact IsLocalization.mk'_spec' F a d⟩
    choose anum dden hden using hdenom
    let c : 𝒪[F] := ∏ p : Fin m × Fin m, (dden p.1 p.2 : 𝒪[F])
    have hc_ne : (c : F) ≠ 0 := by
      change (algebraMap 𝒪[F] F) (∏ p : Fin m × Fin m, (dden p.1 p.2 : 𝒪[F])) ≠ 0
      rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun p _ ↦
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (dden p.1 p.2).2
    let S₀ : Matrix (Fin m) (Fin m) 𝒪[F] := Matrix.of fun i j ↦
      anum i j * ∏ p ∈ Finset.univ.erase (i, j), (dden p.1 p.2 : 𝒪[F])
    have hS₀map : S₀.map (algebraMap 𝒪[F] F) = (c : F) • S := by
      ext i j; simp only [Matrix.map_apply, S₀, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        map_mul, map_prod]
      change (algebraMap 𝒪[F] F) (anum i j) *
          ∏ x ∈ Finset.univ.erase (i, j), (algebraMap 𝒪[F] F) (dden x.1 x.2 : 𝒪[F]) =
        ((algebraMap 𝒪[F] F) (∏ x : Fin m × Fin m, (dden x.1 x.2 : 𝒪[F]))) * S i j
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i, j)), mul_assoc,
        mul_left_comm]; dsimp only; rw [hden i j, mul_comm]
    have hZS₀ : Z₀ * S₀ = S₀ * Z₀ᵀ := by
      ext i j : 1; apply Subtype.val_injective
      have hM : (Z₀.map (algebraMap 𝒪[F] F)) * (S₀.map (algebraMap 𝒪[F] F)) =
          (S₀.map (algebraMap 𝒪[F] F)) * (Z₀.map (algebraMap 𝒪[F] F))ᵀ := by
        rw [hZ₀map, hS₀map, Matrix.mul_smul, Matrix.smul_mul, hZS]
      have hLHS : (algebraMap 𝒪[F] F) ((Z₀ * S₀) i j) =
          ((Z₀.map (algebraMap 𝒪[F] F)) * (S₀.map (algebraMap 𝒪[F] F))) i j := by
        simp [Matrix.mul_apply]
      have hRHS : (algebraMap 𝒪[F] F) ((S₀ * Z₀ᵀ) i j) =
          ((S₀.map (algebraMap 𝒪[F] F)) * (Z₀.map (algebraMap 𝒪[F] F))ᵀ) i j := by
        simp [Matrix.mul_apply]
      exact hLHS.trans ((congrFun (congrFun hM i) j).trans hRHS.symm)
    have hRS₀ := congrArg (RingHom.mapMatrix (algebraMap 𝒪[F] F)) (hRS S₀ hZS₀)
    rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hRS₀
    have hTmap : (algebraMap 𝒪[F] F).mapMatrix R.valᵀ = (R.val.map (algebraMap 𝒪[F] F))ᵀ := rfl
    rw [hTmap, hS₀map, Matrix.mul_smul, Matrix.smul_mul] at hRS₀
    ext i j; have hij := congrFun (congrFun hRS₀ i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij; exact mul_left_cancel₀ hc_ne hij

end HenselSqrt


end IsNonarchimedeanLocalField
