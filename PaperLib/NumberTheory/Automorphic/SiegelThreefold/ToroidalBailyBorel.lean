/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SymplecticGroup
public import PaperLib.AlgebraicGeometry.ShimuraVarieties.SiegelModular

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Genus-$2$ Toroidal and Baily–Borel Compactifications, Parabolic Radicals, and $\Phi$-Operators

Formalizes parabolic subgroups, polyhedral cone fans, boundary strata, and Fourier–Jacobi / Siegel
$q$-expansion operators for genus-$2$ Siegel modular threefolds:

1. **Parabolic subgroups ($P_0, P_1$) of $\mathrm{GSp}_4(R)$**: `symplecticForm4`, `IsSp4`,
   `IsGSp4WithSimilitude`, `IsGSp4`, `IsSiegelParabolic4` (`IsSiegelLagrangianVec`), `siegelLevi4`,
   abelian `siegelUnipotent4` (`symBlock2`), `IsKlingenParabolic4` (`IsIsotropicLineE0`,
   `IsKlingenPerpVec`), and Heisenberg `klingenHeisenberg4` ($2$-step nilpotent, non-abelian over
   $\mathbb{Z}$, central slice in $U_{P_0} \cap U_{P_1}$).
2. **Igusa principal unimodular cone**: `BinarySymForm`, `evalBinarySymForm`,
   `discrimBinarySymForm`, `IsPsd`, `IsPosDef`, `igusaPrincipalCone` (`igusaPrincipalCone_q00`,
   `igusaPrincipalCone_q01`, `igusaPrincipalCone_q11`), `igusaConeLinearEquiv` ($\det = -1$ in
   `monomialBasis`), Selloni–Gauss reduction, `flipSignSecond`, and
   `no_single_psd_simplicial_cone_covers_posDef`.
3. **Baily–Borel poset and $\Phi$-operators**: `SiegelBailyBorelStratum` (`stratumRank`,
   `complexDim`, `complexCodim`, `toroidalPreimageDim`, `toroidalPreimageCodim`,
   `blowdownFiberDim`), `two_le_complexCodim_iff_ne_openThreefold`, `FormalSiegelQExpansion`,
   `IsHalfIntegralPsd`, `IsHolomorphicQExpansion`, `IsStrictlyPosDefInt`, `IsCuspidalQExpansion`,
   `siegelPhiZero`, `klingenPhiOne`, `ellipticCuspEvalZero` (`siegelPhiZero_apply`,
   `klingenPhiOne_apply`, `ellipticCuspEvalZero_apply`), and `siegelBoundarySeries`,
   `klingenBoundarySeries`, `minimalCuspSeries`.

## Main definitions

* `symplecticForm4`, `IsSiegelParabolic4`, `siegelLevi4`, `siegelUnipotent4`,
  `IsKlingenParabolic4`, `klingenHeisenberg4`.
* `BinarySymForm`, `igusaPrincipalCone`, `igusaConeLinearEquiv`, `monomialBasis`, `flipSignSecond`.
* `SiegelBailyBorelStratum`, `FormalSiegelQExpansion`, `siegelPhiZero`, `klingenPhiOne`.

## Main results

* `siegelUnipotent4_mul_comm`, `siegelLevi4_one_conj_siegelUnipotent4`, `isSp4_klingenHeisenberg4`,
  `klingenHeisenberg4_mul`, `klingenHeisenberg4_two_step_nilpotent`,
  `exists_klingenHeisenberg4_mul_ne_int`.
* `det_igusaConeLinearEquiv_int`, `isUnit_det_igusaConeLinearEquiv_int`,
  `selloni_reduction_mem_igusaPrincipalCone`, `no_single_psd_simplicial_cone_covers_posDef`.
* `two_le_complexCodim_iff_ne_openThreefold`, `siegelPhiZero_eq_klingenPhiOne_zero`,
  `IsCuspidalQExpansion.mem_ker_klingenPhiOne_inf_siegelPhiZero`,
  `boundary_phi_filtration_sharpness`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), vol. 22, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8, Ch. IV–V.
* J.-I. Igusa, *A desingularization problem in the theory of Siegel modular functions*, Math. Ann.
  **168** (1967), 228–260.
* Y. Namikawa, *Toroidal Compactification of Siegel Spaces*, LNM 812, Springer, Berlin, 1980.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  LNM 1968, Springer-Verlag, Berlin, 2009, Chapter 1.
-/

public section

open scoped Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.ToroidalBailyBorel

/-! ### 1. Symplectic Form $J_4$, $\mathrm{GSp}_4(R)$, and Siegel Maximal Parabolic $P_0$ -/

/-- Standard genus-$2$ alternating symplectic matrix $J_4 = \mathrm{fromBlocks}\,0\,1\,(-1)\,0$. -/
def symplecticForm4 (R : Type*) [CommRing R] : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Relation between `symplecticForm4` and Mathlib's opposite-sign `Matrix.J (Fin 2) R`. -/
@[simp] theorem symplecticForm4_eq_neg_J (R : Type*) [CommRing R] :
    symplecticForm4 R = -Matrix.J (Fin 2) R := by
  ext (_ | i) (_ | j)
  · simp [symplecticForm4, Matrix.J]
  · simp [symplecticForm4, Matrix.J]
  · simp [symplecticForm4, Matrix.J]
  · simp [symplecticForm4, Matrix.J]

/-- Skew-symmetry $J_4^{\mathsf{T}} = -J_4$ of `symplecticForm4`. -/
theorem transpose_symplecticForm4 (R : Type*) [CommRing R] :
    (symplecticForm4 R)ᵀ = -symplecticForm4 R := by
  rw [symplecticForm4_eq_neg_J, Matrix.transpose_neg, Matrix.J_transpose, neg_neg]
/-- Complex-structure identity $J_4^2 = -I_4$ of `symplecticForm4`. -/
theorem symplecticForm4_mul_self (R : Type*) [CommRing R] :
    symplecticForm4 R * symplecticForm4 R = -1 := by
  rw [symplecticForm4_eq_neg_J, neg_mul_neg, Matrix.J_squared]
/-- Membership predicate $M^{\mathsf{T}} J_4 M = J_4$ for $\mathrm{Sp}_4(R)$. -/
def IsSp4 {R : Type*} [CommRing R] (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) : Prop :=
  Mᵀ * symplecticForm4 R * M = symplecticForm4 R
/-- Equivalence between `IsSp4 M` and membership in `Matrix.symplecticGroup (Fin 2) R`. -/
theorem isSp4_iff_mem_symplecticGroup {R : Type*} [CommRing R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    IsSp4 M ↔ M ∈ Matrix.symplecticGroup (Fin 2) R := by
  rw [IsSp4, symplecticForm4_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj,
    ← SymplecticGroup.transpose_mem_iff, SymplecticGroup.mem_iff, Matrix.transpose_transpose]
/-- The $4 \times 4$ identity matrix lies in $\mathrm{Sp}_4(R)$. -/
theorem IsSp4.one (R : Type*) [CommRing R] :
    IsSp4 (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by simp [IsSp4]
/-- Multiplicative closure of $\mathrm{Sp}_4(R)$. -/
theorem IsSp4.mul {R : Type*} [CommRing R]
    {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} (hM : IsSp4 M) (hN : IsSp4 N) :
    IsSp4 (M * N) := by
  rw [IsSp4, Matrix.transpose_mul]
  calc Nᵀ * Mᵀ * symplecticForm4 R * (M * N)
      = Nᵀ * (Mᵀ * symplecticForm4 R * M) * N := by noncomm_ring
    _ = Nᵀ * symplecticForm4 R * N := by rw [hM]
    _ = symplecticForm4 R := hN
/-- General symplectic membership $M^{\mathsf{T}} J_4 M = \nu J_4$ with similitude $\nu$. -/
def IsGSp4WithSimilitude {R : Type*} [CommRing R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) (ν : Rˣ) : Prop :=
  Mᵀ * symplecticForm4 R * M = (ν : R) • symplecticForm4 R
/-- Membership predicate $\exists \nu \in R^\times,\, M^{\mathsf{T}} J_4 M = \nu J_4$ for
$\mathrm{GSp}_4(R)$. -/
def IsGSp4 {R : Type*} [CommRing R] (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) : Prop :=
  ∃ ν : Rˣ, IsGSp4WithSimilitude M ν
/-- Every element of $\mathrm{Sp}_4(R)$ lies in $\mathrm{GSp}_4(R)$ with similitude $1$. -/
theorem IsSp4.isGSp4 {R : Type*} [CommRing R]
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} (hM : IsSp4 M) : IsGSp4 M :=
  ⟨1, by rwa [IsGSp4WithSimilitude, Units.val_one, one_smul]⟩
/-- The identity matrix lies in $\mathrm{GSp}_4(R)$. -/
theorem IsGSp4.one (R : Type*) [CommRing R] :
    IsGSp4 (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := (IsSp4.one R).isGSp4
/-- Multiplicative closure of `IsGSp4WithSimilitude`. -/
theorem IsGSp4WithSimilitude.mul {R : Type*} [CommRing R]
    {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} {μ ν : Rˣ}
    (hM : IsGSp4WithSimilitude M μ) (hN : IsGSp4WithSimilitude N ν) :
    IsGSp4WithSimilitude (M * N) (μ * ν) := by
  rw [IsGSp4WithSimilitude, Matrix.transpose_mul]
  calc Nᵀ * Mᵀ * symplecticForm4 R * (M * N)
      = Nᵀ * (Mᵀ * symplecticForm4 R * M) * N := by noncomm_ring
    _ = Nᵀ * ((μ : R) • symplecticForm4 R) * N := by rw [hM]
    _ = (μ : R) • (Nᵀ * symplecticForm4 R * N) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ((μ * ν : Rˣ) : R) • symplecticForm4 R := by rw [hN, smul_smul, Units.val_mul]
/-- Multiplicative closure of `IsGSp4`. -/
theorem IsGSp4.mul {R : Type*} [CommRing R]
    {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} (hM : IsGSp4 M) (hN : IsGSp4 N) :
    IsGSp4 (M * N) := by
  rcases hM with ⟨μ, hμ⟩
  rcases hN with ⟨ν, hν⟩
  exact ⟨μ * ν, hμ.mul hν⟩

/-- Standard rank-$2$ Lagrangian subspace $L_0 = R e_0 \oplus R e_1$ (`v (inr i) = 0`). -/
def IsSiegelLagrangianVec {R : Type*} [Zero R] (v : Fin 2 ⊕ Fin 2 → R) : Prop :=
  ∀ i : Fin 2, v (Sum.inr i) = 0
/-- Isotropy of the standard Siegel subspace $R e_0 \oplus R e_1$ under `symplecticForm4`. -/
theorem symplecticForm4_pairing_eq_zero_of_siegelLagrangian {R : Type*} [CommRing R]
    {u v : Fin 2 ⊕ Fin 2 → R} (hu : IsSiegelLagrangianVec u) (hv : IsSiegelLagrangianVec v) :
    u ⬝ᵥ (symplecticForm4 R *ᵥ v) = 0 := by
  simp [symplecticForm4, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    hu 0, hu 1, hv 0, hv 1]
/-- Siegel maximal parabolic subgroup $P_0(R) \subset \mathrm{GSp}_4(R)$ cut out by $C = 0$. -/
def IsSiegelParabolic4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) : Prop :=
  IsGSp4 M ∧ M.toBlocks₂₁ = 0
/-- A $4 \times 4$ matrix satisfies `toBlocks₂₁ = 0` iff it stabilizes $R e_0 \oplus R e_1$. -/
theorem toBlocks21_eq_zero_iff_maps_siegelLagrangian {R : Type*} [CommRing R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    M.toBlocks₂₁ = 0 ↔
      ∀ v : Fin 2 ⊕ Fin 2 → R, IsSiegelLagrangianVec v → IsSiegelLagrangianVec (M *ᵥ v) := by
  constructor
  · intro hC v hv i
    have h0 : M (Sum.inr i) (Sum.inl 0) = 0 := congrFun (congrFun hC i) 0
    have h1 : M (Sum.inr i) (Sum.inl 1) = 0 := congrFun (congrFun hC i) 1
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, h0, h1, hv 0, hv 1]
  · intro hstab
    ext i j
    let e : Fin 2 ⊕ Fin 2 → R := Pi.single (Sum.inl j) 1
    simpa [e, Matrix.toBlocks₂₁, Matrix.mulVec_single_one] using
      hstab e (fun k ↦ by simp [e]) i
/-- Identity matrix membership in the Siegel maximal parabolic $P_0(R)$. -/
theorem IsSiegelParabolic4.one (R : Type*) [CommRing R] :
    IsSiegelParabolic4 (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :=
  ⟨IsGSp4.one R, Matrix.ext fun _ _ ↦ rfl⟩
/-- Multiplicative closure of the Siegel maximal parabolic $P_0(R)$. -/
theorem IsSiegelParabolic4.mul {R : Type*} [CommRing R]
    {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R}
    (hM : IsSiegelParabolic4 M) (hN : IsSiegelParabolic4 N) : IsSiegelParabolic4 (M * N) := by
  refine ⟨hM.1.mul hN.1, ?_⟩
  rw [← M.fromBlocks_toBlocks, ← N.fromBlocks_toBlocks, Matrix.fromBlocks_multiply]
  simp [hM.2, hN.2]
/-- Levi embedding $(A, \nu) \mapsto \mathrm{diag}(A, \nu (A^{-1})^{\mathsf{T}})$ into $P_0(R)$. -/
def siegelLevi4 {R : Type*} [CommRing R] (A : GL (Fin 2) R) (ν : Rˣ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks (A : Matrix (Fin 2) (Fin 2) R) 0 0
    ((ν : R) • ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ)
/-- Identity law for `siegelLevi4`. -/
@[simp] theorem siegelLevi4_one (R : Type*) [CommRing R] :
    siegelLevi4 (1 : GL (Fin 2) R) (1 : Rˣ) = 1 := by simp [siegelLevi4, Matrix.fromBlocks_one]
/-- Multiplicative homomorphism law for `siegelLevi4`. -/
@[simp] theorem siegelLevi4_mul {R : Type*} [CommRing R] (A₁ A₂ : GL (Fin 2) R) (ν₁ ν₂ : Rˣ) :
    siegelLevi4 A₁ ν₁ * siegelLevi4 A₂ ν₂ = siegelLevi4 (A₁ * A₂) (ν₁ * ν₂) := by
  simp only [siegelLevi4, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Units.val_mul]
  congr 1
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
/-- Nonsingular matrix inverse of `siegelLevi4 A ν`. -/
@[simp] theorem siegelLevi4_inv {R : Type*} [CommRing R] (A : GL (Fin 2) R) (ν : Rˣ) :
    (siegelLevi4 A ν)⁻¹ = siegelLevi4 A⁻¹ ν⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [siegelLevi4_mul, mul_inv_cancel, mul_inv_cancel, siegelLevi4_one]
/-- Every `siegelLevi4 A ν` belongs to $\mathrm{GSp}_4(R)$ with similitude $\nu$. -/
theorem isGSp4WithSimilitude_siegelLevi4 {R : Type*} [CommRing R]
    (A : GL (Fin 2) R) (ν : Rˣ) : IsGSp4WithSimilitude (siegelLevi4 A ν) ν := by
  have hAt : (A : Matrix (Fin 2) (Fin 2) R)ᵀ *
      ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  have hAi : ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (A : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [IsGSp4WithSimilitude, siegelLevi4, symplecticForm4, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.fromBlocks_smul,
    smul_zero, smul_neg, neg_zero]
  rw [hAt, hAi]
/-- Every `siegelLevi4 A 1` lies in $\mathrm{Sp}_4(R)$. -/
theorem isSp4_siegelLevi4_one {R : Type*} [CommRing R] (A : GL (Fin 2) R) :
    IsSp4 (siegelLevi4 A 1) := by
  have h := isGSp4WithSimilitude_siegelLevi4 A 1
  rwa [IsGSp4WithSimilitude, Units.val_one, one_smul] at h
/-- Every `siegelLevi4 A ν` lies in the Siegel maximal parabolic $P_0(R)$. -/
theorem isSiegelParabolic4_siegelLevi4 {R : Type*} [CommRing R]
    (A : GL (Fin 2) R) (ν : Rˣ) : IsSiegelParabolic4 (siegelLevi4 A ν) :=
  ⟨⟨ν, isGSp4WithSimilitude_siegelLevi4 A ν⟩, rfl⟩
/-- Explicit $2 \times 2$ symmetric matrix $\begin{pmatrix} a & b \\ b & c \end{pmatrix}$. -/
def symBlock2 {R : Type*} (a b c : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a, b], ![b, c]]

private lemma ext_fin2 {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma mul2_apply {R : Type*} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) : (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private lemma transpose_symBlock2 {R : Type*} (a b c : R) :
    (symBlock2 a b c)ᵀ = symBlock2 a b c := ext_fin2 rfl rfl rfl rfl
@[simp] private lemma symBlock2_zero (R : Type*) [Zero R] :
    symBlock2 (0 : R) 0 0 = 0 := ext_fin2 rfl rfl rfl rfl
@[simp] private lemma symBlock2_add {R : Type*} [Add R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    symBlock2 a₁ b₁ c₁ + symBlock2 a₂ b₂ c₂ = symBlock2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) :=
  ext_fin2 rfl rfl rfl rfl

/-- Three-parameter abelian unipotent radical
$u_0(a, b, c) = \mathrm{fromBlocks}\,1\,(S(a, b, c))\,0\,1$ of $P_0(R)$. -/
def siegelUnipotent4 {R : Type*} [CommRing R] (a b c : R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks 1 (symBlock2 a b c) 0 1

/-- Identity law `siegelUnipotent4 0 0 0 = 1`. -/
@[simp] theorem siegelUnipotent4_zero (R : Type*) [CommRing R] :
    siegelUnipotent4 (0 : R) 0 0 = 1 := by
  rw [siegelUnipotent4, symBlock2_zero, Matrix.fromBlocks_one]

/-- Additive group law on the $3$-parameter Siegel unipotent radical. -/
@[simp] theorem siegelUnipotent4_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    siegelUnipotent4 a₁ b₁ c₁ * siegelUnipotent4 a₂ b₂ c₂ =
      siegelUnipotent4 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  simp only [siegelUnipotent4, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  rw [add_comm (symBlock2 a₂ b₂ c₂), symBlock2_add]

/-- Commutativity of the Siegel unipotent radical $U_{P_0}(R)$. -/
theorem siegelUnipotent4_mul_comm {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    siegelUnipotent4 a₁ b₁ c₁ * siegelUnipotent4 a₂ b₂ c₂ =
      siegelUnipotent4 a₂ b₂ c₂ * siegelUnipotent4 a₁ b₁ c₁ := by
  rw [siegelUnipotent4_mul, siegelUnipotent4_mul, add_comm a₁ a₂, add_comm b₁ b₂, add_comm c₁ c₂]

/-- Nonsingular matrix inverse `(siegelUnipotent4 a b c)⁻¹ = siegelUnipotent4 (-a) (-b) (-c)`. -/
@[simp] theorem siegelUnipotent4_inv {R : Type*} [CommRing R] (a b c : R) :
    (siegelUnipotent4 a b c)⁻¹ = siegelUnipotent4 (-a) (-b) (-c) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [siegelUnipotent4_mul, add_neg_cancel, add_neg_cancel, add_neg_cancel, siegelUnipotent4_zero]

/-- Coordinate injectivity of `siegelUnipotent4`. -/
theorem siegelUnipotent4_inj_iff {R : Type*} [CommRing R] {a₁ b₁ c₁ a₂ b₂ c₂ : R} :
    siegelUnipotent4 a₁ b₁ c₁ = siegelUnipotent4 a₂ b₂ c₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨congrArg (fun M ↦ M (Sum.inl 0) (Sum.inr 0)) h,
    congrArg (fun M ↦ M (Sum.inl 0) (Sum.inr 1)) h,
    congrArg (fun M ↦ M (Sum.inl 1) (Sum.inr 1)) h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  rfl

/-- Every `siegelUnipotent4 a b c` lies in $\mathrm{Sp}_4(R)$. -/
theorem isSp4_siegelUnipotent4 {R : Type*} [CommRing R] (a b c : R) :
    IsSp4 (siegelUnipotent4 a b c) := by
  rw [IsSp4, siegelUnipotent4, symplecticForm4, Matrix.fromBlocks_transpose, transpose_symBlock2,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- Every `siegelUnipotent4 a b c` lies in the Siegel maximal parabolic $P_0(R)$. -/
theorem isSiegelParabolic4_siegelUnipotent4 {R : Type*} [CommRing R] (a b c : R) :
    IsSiegelParabolic4 (siegelUnipotent4 a b c) := ⟨(isSp4_siegelUnipotent4 a b c).isGSp4, rfl⟩

/-- Exact Levi conjugation formula on `siegelUnipotent4`: conjugating $u_0(a, b, c)$ by
`siegelLevi4 A 1` transforms $S(a, b, c)$ to $A S A^{\mathsf{T}}$. -/
theorem siegelLevi4_one_conj_siegelUnipotent4 {R : Type*} [CommRing R]
    (A : GL (Fin 2) R) (a b c : R) :
    let M : Matrix (Fin 2) (Fin 2) R := A
    siegelLevi4 A 1 * siegelUnipotent4 a b c * (siegelLevi4 A 1)⁻¹ =
      siegelUnipotent4
        (a * M 0 0 ^ 2 + 2 * b * M 0 0 * M 0 1 + c * M 0 1 ^ 2)
        (a * M 0 0 * M 1 0 + b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) + c * M 0 1 * M 1 1)
        (a * M 1 0 ^ 2 + 2 * b * M 1 0 * M 1 1 + c * M 1 1 ^ 2) := by
  intro M
  have hAAinv : (A : Matrix (Fin 2) (Fin 2) R) *
      ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hAinvt : ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ *
      (A : Matrix (Fin 2) (Fin 2) R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAAinv, Matrix.transpose_one]
  rw [siegelLevi4_inv, inv_one, siegelLevi4, siegelLevi4, inv_inv, siegelUnipotent4,
    siegelUnipotent4]
  simp only [Units.val_one, one_smul, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  rw [hAAinv, hAinvt]
  congr 1
  have hentry : ∀ i j : Fin 2, ((A : Matrix (Fin 2) (Fin 2) R) * symBlock2 a b c *
      (A : Matrix (Fin 2) (Fin 2) R)ᵀ) i j =
      (M i 0 * a + M i 1 * b) * M j 0 + (M i 0 * b + M i 1 * c) * M j 1 := fun i j ↦ by
    rw [mul2_apply, mul2_apply, mul2_apply]
    rfl
  refine ext_fin2 ?_ ?_ ?_ ?_
  · rw [hentry]
    dsimp [symBlock2]
    ring
  · rw [hentry]
    dsimp [symBlock2]
    ring
  · rw [hentry]
    dsimp [symBlock2]
    ring
  · rw [hentry]
    dsimp [symBlock2]
    ring

/-! ### 2. Klingen Maximal Parabolic $P_1$ and Heisenberg Unipotent Radical -/

/-- Isotropic line $R e_0$ (`v (inl 1) = v (inr 0) = v (inr 1) = 0`). -/
def IsIsotropicLineE0 {R : Type*} [Zero R] (v : Fin 2 ⊕ Fin 2 → R) : Prop :=
  v (Sum.inl 1) = 0 ∧ v (Sum.inr 0) = 0 ∧ v (Sum.inr 1) = 0

/-- Symplectic orthogonal complement $e_0^\perp = \{ v \mid v(\mathrm{inr}\,0) = 0 \}$. -/
def IsKlingenPerpVec {R : Type*} [Zero R] (v : Fin 2 ⊕ Fin 2 → R) : Prop := v (Sum.inr 0) = 0

/-- Klingen maximal parabolic subgroup $P_1(R) \subset \mathrm{GSp}_4(R)$, stabilizing $R e_0$. -/
def IsKlingenParabolic4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) : Prop :=
  IsGSp4 M ∧ M (Sum.inl 1) (Sum.inl 0) = 0 ∧
    M (Sum.inr 0) (Sum.inl 0) = 0 ∧ M (Sum.inr 1) (Sum.inl 0) = 0

/-- Geometric line-stabilizer characterization of the vanishing first-column conditions in $P_1$. -/
theorem klingen_col_zero_iff_maps_isotropicLineE0 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    (M (Sum.inl 1) (Sum.inl 0) = 0 ∧ M (Sum.inr 0) (Sum.inl 0) = 0 ∧
      M (Sum.inr 1) (Sum.inl 0) = 0) ↔
      ∀ v : Fin 2 ⊕ Fin 2 → R, IsIsotropicLineE0 v → IsIsotropicLineE0 (M *ᵥ v) := by
  constructor
  · rintro ⟨h1, h2, h3⟩ v ⟨hv1, hv2, hv3⟩
    exact ⟨by simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, h1, hv1,
        hv2, hv3],
      by simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, h2, hv1, hv2,
        hv3],
      by simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, h3, hv1, hv2,
        hv3]⟩
  · intro hstab
    let e0 : Fin 2 ⊕ Fin 2 → R := Pi.single (Sum.inl 0) 1
    simpa [IsIsotropicLineE0, e0, Matrix.mulVec_single_one] using
      hstab e0 (by simp [IsIsotropicLineE0, e0])

/-- Every $M \in P_1(R)$ has invertible $(0, 0)$ entry and preserves $e_0^\perp$. -/
theorem IsKlingenParabolic4.unit_entry_and_perp_vanishing {R : Type*} [CommRing R]
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} (hM : IsKlingenParabolic4 M) :
    IsUnit (M (Sum.inl 0) (Sum.inl 0)) ∧
      M (Sum.inr 0) (Sum.inl 1) = 0 ∧ M (Sum.inr 0) (Sum.inr 1) = 0 := by
  rcases hM with ⟨⟨ν, hν⟩, h10, h20, h30⟩
  have hrow : ∀ j, M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) j =
      ((ν : R) • symplecticForm4 R) (Sum.inl 0) j := fun j ↦ by
    rw [← hν]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, symplecticForm4, h10, h20, h30]
  have hunit : IsUnit (M (Sum.inl 0) (Sum.inl 0)) := by
    have hu := hrow (Sum.inr 0)
    simp only [Matrix.smul_apply, symplecticForm4, Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hu
    exact isUnit_of_mul_isUnit_left (hu.symm ▸ ν.isUnit)
  have h01 : M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inl 1) = 0 := by
    simpa [symplecticForm4] using hrow (Sum.inl 1)
  have h11 : M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 1) = 0 := by
    simpa [symplecticForm4] using hrow (Sum.inr 1)
  exact ⟨hunit, hunit.mul_right_eq_zero.mp h01, hunit.mul_right_eq_zero.mp h11⟩

/-- Multiplicative closure of the Klingen maximal parabolic $P_1(R)$. -/
theorem IsKlingenParabolic4.mul {R : Type*} [CommRing R]
    {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R}
    (hM : IsKlingenParabolic4 M) (hN : IsKlingenParabolic4 N) : IsKlingenParabolic4 (M * N) := by
  refine ⟨hM.1.mul hN.1, (klingen_col_zero_iff_maps_isotropicLineE0 (M * N)).mpr fun v hv ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec]
  exact (klingen_col_zero_iff_maps_isotropicLineE0 M).mp hM.2 _
    ((klingen_col_zero_iff_maps_isotropicLineE0 N).mp hN.2 v hv)

/-- Three-parameter Klingen Heisenberg unipotent radical element $h(x, y, z)$. -/
def klingenHeisenberg4 {R : Type*} [CommRing R] (x y z : R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks (Matrix.of ![![1, x], ![0, 1]]) (Matrix.of ![![z, y], ![y, 0]]) 0
    (Matrix.of ![![1, 0], ![-x, 1]])

private lemma ext_blocks4 {R : Type*} {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) R}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ = Matrix.fromBlocks A₂ B₂ C₂ D₂ := by rw [hA, hB, hC, hD]

/-- Every `klingenHeisenberg4 x y z` satisfies $M^{\mathsf{T}} J_4 M = J_4$ over any `CommRing`. -/
theorem isSp4_klingenHeisenberg4 {R : Type*} [CommRing R] (x y z : R) :
    IsSp4 (klingenHeisenberg4 x y z) := by
  rw [IsSp4, klingenHeisenberg4, symplecticForm4, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero]
  refine ext_blocks4 rfl ?_ ?_ ?_
  · exact ext_fin2 (by simp [mul2_apply]) (by simp [mul2_apply])
      (by simp [mul2_apply]) (by simp [mul2_apply])
  · exact ext_fin2 (by simp [mul2_apply]) (by simp [mul2_apply])
      (by simp [mul2_apply]) (by simp [mul2_apply])
  · refine ext_fin2 ?_ (by simp [mul2_apply]) (by simp [mul2_apply]) (by simp [mul2_apply])
    rw [Matrix.add_apply, Matrix.neg_apply, mul2_apply, mul2_apply]
    dsimp
    ring

/-- Every `klingenHeisenberg4 x y z` belongs to the Klingen maximal parabolic $P_1(R)$. -/
theorem isKlingenParabolic4_klingenHeisenberg4 {R : Type*} [CommRing R] (x y z : R) :
    IsKlingenParabolic4 (klingenHeisenberg4 x y z) :=
  ⟨(isSp4_klingenHeisenberg4 x y z).isGSp4, rfl, rfl, rfl⟩

private lemma ext_vec4 {R : Type*} {u v : Fin 2 ⊕ Fin 2 → R}
    (h0 : u (Sum.inl 0) = v (Sum.inl 0)) (h1 : u (Sum.inl 1) = v (Sum.inl 1))
    (h2 : u (Sum.inr 0) = v (Sum.inr 0)) (h3 : u (Sum.inr 1) = v (Sum.inr 1)) : u = v := by
  ext k
  rcases k with k | k
  · fin_cases k
    · exact h0
    · exact h1
  · fin_cases k
    · exact h2
    · exact h3

/-- Unipotent action of `klingenHeisenberg4 x y z` on $R e_0 \subset e_0^\perp$. -/
theorem klingenHeisenberg4_flag_action {R : Type*} [CommRing R] (x y z : R) :
    klingenHeisenberg4 x y z *ᵥ Pi.single (Sum.inl 0) 1 = Pi.single (Sum.inl 0) 1 ∧
      klingenHeisenberg4 x y z *ᵥ Pi.single (Sum.inl 1) 1 - Pi.single (Sum.inl 1) 1 =
        x • Pi.single (Sum.inl 0) 1 ∧
      klingenHeisenberg4 x y z *ᵥ Pi.single (Sum.inr 1) 1 - Pi.single (Sum.inr 1) 1 =
        y • Pi.single (Sum.inl 0) 1 :=
  ⟨ext_vec4 (by simp [klingenHeisenberg4]) (by simp [klingenHeisenberg4])
      (by simp [klingenHeisenberg4]) (by simp [klingenHeisenberg4]),
   ext_vec4 (by simp [klingenHeisenberg4]) (by simp [klingenHeisenberg4])
      (by simp [klingenHeisenberg4]) (by simp [klingenHeisenberg4]),
   ext_vec4 (by simp [klingenHeisenberg4]) (by simp [klingenHeisenberg4])
      (by simp [klingenHeisenberg4]) (by simp [klingenHeisenberg4])⟩

/-- Identity law `klingenHeisenberg4 0 0 0 = 1`. -/
@[simp] theorem klingenHeisenberg4_zero (R : Type*) [CommRing R] :
    klingenHeisenberg4 (0 : R) 0 0 = 1 := by
  rw [klingenHeisenberg4, ← Matrix.fromBlocks_one]
  exact ext_blocks4 (ext_fin2 rfl rfl rfl rfl) (ext_fin2 rfl rfl rfl rfl) rfl
    (ext_fin2 rfl rfl (by simp) rfl)

/-- Exact Heisenberg group multiplication law with symplectic cocycle $x_1 y_2 - y_1 x_2$. -/
@[simp] theorem klingenHeisenberg4_mul {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    klingenHeisenberg4 x₁ y₁ z₁ * klingenHeisenberg4 x₂ y₂ z₂ =
      klingenHeisenberg4 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ * y₂ - y₁ * x₂) := by
  rw [klingenHeisenberg4, klingenHeisenberg4, klingenHeisenberg4, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hb : ∀ (A B C D : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2),
      (A * B + C * D) i j = A i 0 * B 0 j + A i 1 * B 1 j + (C i 0 * D 0 j + C i 1 * D 1 j) :=
    fun _ _ _ _ i j ↦ by rw [Matrix.add_apply, mul2_apply, mul2_apply]
  refine ext_blocks4 ?_ ?_ rfl ?_
  · refine ext_fin2 (by simp [mul2_apply]) ?_ (by simp [mul2_apply]) (by simp [mul2_apply])
    rw [mul2_apply]
    dsimp
    ring
  · refine ext_fin2 ?_ ?_ ?_ (by simp)
    · rw [hb]
      dsimp
      ring
    · rw [hb]
      dsimp
      ring
    · rw [hb]
      dsimp
      ring
  · refine ext_fin2 (by simp [mul2_apply]) (by simp [mul2_apply]) ?_ (by simp [mul2_apply])
    rw [mul2_apply]
    dsimp
    ring
/-- Matrix inverse `(klingenHeisenberg4 x y z)⁻¹ = klingenHeisenberg4 (-x) (-y) (-z)`. -/
@[simp] theorem klingenHeisenberg4_inv {R : Type*} [CommRing R] (x y z : R) :
    (klingenHeisenberg4 x y z)⁻¹ = klingenHeisenberg4 (-x) (-y) (-z) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [klingenHeisenberg4_mul]
  have hz : z + -z + x * -y - y * -x = 0 := by ring
  rw [add_neg_cancel, add_neg_cancel, hz, klingenHeisenberg4_zero]
/-- Coordinate injectivity of the $3$-parameter Heisenberg chart. -/
theorem klingenHeisenberg4_inj_iff {R : Type*} [CommRing R] {x₁ y₁ z₁ x₂ y₂ z₂ : R} :
    klingenHeisenberg4 x₁ y₁ z₁ = klingenHeisenberg4 x₂ y₂ z₂ ↔
      x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ⟨congrArg (fun M ↦ M (Sum.inl 0) (Sum.inl 1)) h,
    congrArg (fun M ↦ M (Sum.inl 0) (Sum.inr 1)) h,
    congrArg (fun M ↦ M (Sum.inl 0) (Sum.inr 0)) h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  rfl
/-- Intersection identity: the $x = 0$ slice of `klingenHeisenberg4` lies in `siegelUnipotent4`. -/
theorem klingenHeisenberg4_zero_left {R : Type*} [CommRing R] (y z : R) :
    klingenHeisenberg4 0 y z = siegelUnipotent4 z y 0 := by
  rw [klingenHeisenberg4, siegelUnipotent4]
  exact ext_blocks4 (ext_fin2 rfl rfl rfl rfl) (ext_fin2 rfl rfl rfl rfl) rfl
    (ext_fin2 rfl rfl (by simp) rfl)
/-- Central subgroup `klingenHeisenberg4 0 0 z = siegelUnipotent4 z 0 0` in $U_{P_0} \cap U_{P_1}$.
-/
theorem klingenHeisenberg4_center_eq_siegelUnipotent4 {R : Type*} [CommRing R] (z : R) :
    klingenHeisenberg4 0 0 z = siegelUnipotent4 z 0 0 := klingenHeisenberg4_zero_left 0 z
/-- Elements of the $1$-dimensional center `klingenHeisenberg4 0 0 z` commute with $U_{P_1}(R)$. -/
theorem klingenHeisenberg4_center_comm {R : Type*} [CommRing R] (z x y w : R) :
    klingenHeisenberg4 0 0 z * klingenHeisenberg4 x y w =
      klingenHeisenberg4 x y w * klingenHeisenberg4 0 0 z := by
  rw [klingenHeisenberg4_mul, klingenHeisenberg4_mul]
  congr 1
  · ring
  · ring
  · ring
/-- Group commutator in $U_{P_1}(R)$ lands in the $1$-dimensional center $x = y = 0$. -/
theorem klingenHeisenberg4_commutator {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    klingenHeisenberg4 x₁ y₁ z₁ * klingenHeisenberg4 x₂ y₂ z₂ *
        (klingenHeisenberg4 x₁ y₁ z₁)⁻¹ * (klingenHeisenberg4 x₂ y₂ z₂)⁻¹ =
      klingenHeisenberg4 0 0 (2 * (x₁ * y₂ - y₁ * x₂)) := by
  simp only [klingenHeisenberg4_inv, klingenHeisenberg4_mul]
  congr 1
  · ring
  · ring
  · ring

/-- Two-step nilpotency of `klingenHeisenberg4`: every $3$-fold commutator equals $1$. -/
theorem klingenHeisenberg4_two_step_nilpotent {R : Type*} [CommRing R]
    (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : R) :
    let c := klingenHeisenberg4 x₁ y₁ z₁ * klingenHeisenberg4 x₂ y₂ z₂ *
      (klingenHeisenberg4 x₁ y₁ z₁)⁻¹ * (klingenHeisenberg4 x₂ y₂ z₂)⁻¹
    c * klingenHeisenberg4 x₃ y₃ z₃ * c⁻¹ * (klingenHeisenberg4 x₃ y₃ z₃)⁻¹ = 1 := by
  intro c
  have hc : c = klingenHeisenberg4 0 0 (2 * (x₁ * y₂ - y₁ * x₂)) :=
    klingenHeisenberg4_commutator x₁ y₁ z₁ x₂ y₂ z₂
  rw [hc, klingenHeisenberg4_inv, klingenHeisenberg4_inv, klingenHeisenberg4_mul,
    klingenHeisenberg4_mul, klingenHeisenberg4_mul]
  have hx : 0 + x₃ + -0 + -x₃ = (0 : R) := by ring
  have hy : 0 + y₃ + -0 + -y₃ = (0 : R) := by ring
  have hz : 2 * (x₁ * y₂ - y₁ * x₂) + z₃ + 0 * y₃ - 0 * x₃ + -(2 * (x₁ * y₂ - y₁ * x₂)) +
      (0 + x₃) * -0 - (0 + y₃) * -0 + -z₃ + (0 + x₃ + -0) * -y₃ - (0 + y₃ + -0) * -x₃ =
      (0 : R) := by ring
  rw [hx, hy, hz, klingenHeisenberg4_zero]

/-- Non-commutativity sharpness over $\mathbb{Z}$ contrasting with abelian `siegelUnipotent4`. -/
theorem exists_klingenHeisenberg4_mul_ne_int :
    ∃ u₁ u₂ : { M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ //
        ∃ x y z : ℤ, M = klingenHeisenberg4 x y z },
      u₁.1 * u₂.1 ≠ u₂.1 * u₁.1 := by
  refine ⟨⟨klingenHeisenberg4 1 0 0, 1, 0, 0, rfl⟩, ⟨klingenHeisenberg4 0 1 0, 0, 1, 0, rfl⟩, ?_⟩
  intro h
  change klingenHeisenberg4 (1 : ℤ) 0 0 * klingenHeisenberg4 0 1 0 =
    klingenHeisenberg4 0 1 0 * klingenHeisenberg4 1 0 0 at h
  rw [klingenHeisenberg4_mul, klingenHeisenberg4_mul, klingenHeisenberg4_inj_iff] at h
  omega

/-! ### 3. Igusa–Faltings–Chai Principal Unimodular Cone Decomposition -/

/-- Space of binary quadratic forms $Q(u, v) = q_{00} u^2 + 2 q_{01} u v + q_{11} v^2$ over $R$. -/
@[ext]
structure BinarySymForm (R : Type*) where
  /-- Coefficient $q_{00}$ of $u^2$. -/
  q00 : R
  /-- Off-diagonal coefficient $q_{01}$ of $2 u v$. -/
  q01 : R
  /-- Coefficient $q_{11}$ of $v^2$. -/
  q11 : R
  deriving DecidableEq

namespace BinarySymForm

/-- Zero binary quadratic form. -/
instance instZero (R : Type*) [Zero R] : Zero (BinarySymForm R) := ⟨⟨0, 0, 0⟩⟩
/-- Pointwise addition of binary quadratic forms. -/
instance instAdd (R : Type*) [Add R] : Add (BinarySymForm R) :=
  ⟨fun P Q ↦ ⟨P.q00 + Q.q00, P.q01 + Q.q01, P.q11 + Q.q11⟩⟩
/-- Pointwise negation of binary quadratic forms. -/
instance instNeg (R : Type*) [Neg R] : Neg (BinarySymForm R) :=
  ⟨fun Q ↦ ⟨-Q.q00, -Q.q01, -Q.q11⟩⟩
/-- Pointwise subtraction of binary quadratic forms. -/
instance instSub (R : Type*) [Sub R] : Sub (BinarySymForm R) :=
  ⟨fun P Q ↦ ⟨P.q00 - Q.q00, P.q01 - Q.q01, P.q11 - Q.q11⟩⟩
/-- Scalar multiplication on binary quadratic forms. -/
instance instSMul (R M : Type*) [SMul R M] : SMul R (BinarySymForm M) :=
  ⟨fun r Q ↦ ⟨r • Q.q00, r • Q.q01, r • Q.q11⟩⟩

@[simp] private theorem zero_q00 (R : Type*) [Zero R] : (0 : BinarySymForm R).q00 = 0 := rfl
@[simp] private theorem zero_q01 (R : Type*) [Zero R] : (0 : BinarySymForm R).q01 = 0 := rfl
@[simp] private theorem zero_q11 (R : Type*) [Zero R] : (0 : BinarySymForm R).q11 = 0 := rfl
@[simp] private theorem add_q00 {R : Type*} [Add R] (P Q : BinarySymForm R) :
    (P + Q).q00 = P.q00 + Q.q00 := rfl
@[simp] private theorem add_q01 {R : Type*} [Add R] (P Q : BinarySymForm R) :
    (P + Q).q01 = P.q01 + Q.q01 := rfl
@[simp] private theorem add_q11 {R : Type*} [Add R] (P Q : BinarySymForm R) :
    (P + Q).q11 = P.q11 + Q.q11 := rfl
@[simp] private theorem smul_q00 {R M : Type*} [SMul R M] (r : R) (Q : BinarySymForm M) :
    (r • Q).q00 = r • Q.q00 := rfl
@[simp] private theorem smul_q01 {R M : Type*} [SMul R M] (r : R) (Q : BinarySymForm M) :
    (r • Q).q01 = r • Q.q01 := rfl
@[simp] private theorem smul_q11 {R M : Type*} [SMul R M] (r : R) (Q : BinarySymForm M) :
    (r • Q).q11 = r • Q.q11 := rfl

/-- Abelian group structure on `BinarySymForm R` with diamond-free `ℕ`/`ℤ`-actions. -/
instance instAddCommGroup (R : Type*) [AddCommGroup R] : AddCommGroup (BinarySymForm R) where
  add_assoc _ _ _ := BinarySymForm.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := BinarySymForm.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := BinarySymForm.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := BinarySymForm.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n Q := BinarySymForm.ext (succ_nsmul Q.q00 n) (succ_nsmul Q.q01 n) (succ_nsmul Q.q11 n)
  zsmul := (· • ·)
  zsmul_zero' _ := BinarySymForm.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := BinarySymForm.ext (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := BinarySymForm.ext (SubNegMonoid.zsmul_neg' n _)
    (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := BinarySymForm.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := BinarySymForm.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _)
  add_comm _ _ := BinarySymForm.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)

/-- $R$-module structure on `BinarySymForm M`. -/
instance instModule (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] :
    Module R (BinarySymForm M) where
  one_smul _ := BinarySymForm.ext (one_smul R _) (one_smul R _) (one_smul R _)
  mul_smul r s _ := BinarySymForm.ext (mul_smul r s _) (mul_smul r s _) (mul_smul r s _)
  smul_zero r := BinarySymForm.ext (smul_zero r) (smul_zero r) (smul_zero r)
  smul_add r _ _ := BinarySymForm.ext (smul_add r _ _) (smul_add r _ _) (smul_add r _ _)
  add_smul r s _ := BinarySymForm.ext (add_smul r s _) (add_smul r s _) (add_smul r s _)
  zero_smul _ := BinarySymForm.ext (zero_smul R _) (zero_smul R _) (zero_smul R _)

end BinarySymForm

/-- Homogeneous evaluation $Q(u, v) = q_{00} u^2 + 2 q_{01} u v + q_{11} v^2$. -/
def evalBinarySymForm {R : Type*} [CommRing R] (Q : BinarySymForm R) (u v : R) : R :=
  Q.q00 * u ^ 2 + 2 * Q.q01 * u * v + Q.q11 * v ^ 2
/-- Vanishing of `evalBinarySymForm 0 u v`. -/
@[simp] theorem evalBinarySymForm_zero {R : Type*} [CommRing R] (u v : R) :
    evalBinarySymForm (0 : BinarySymForm R) u v = 0 := by simp [evalBinarySymForm]
/-- Additivity of `evalBinarySymForm` in the form argument. -/
@[simp] theorem evalBinarySymForm_add {R : Type*} [CommRing R] (P Q : BinarySymForm R) (u v : R) :
    evalBinarySymForm (P + Q) u v = evalBinarySymForm P u v + evalBinarySymForm Q u v := by
  simp only [evalBinarySymForm, BinarySymForm.add_q00, BinarySymForm.add_q01,
    BinarySymForm.add_q11]
  ring
/-- Scalar linearity of `evalBinarySymForm` in the form argument. -/
@[simp] theorem evalBinarySymForm_smul {R : Type*} [CommRing R] (r : R) (Q : BinarySymForm R)
    (u v : R) : evalBinarySymForm (r • Q) u v = r * evalBinarySymForm Q u v := by
  simp only [evalBinarySymForm, BinarySymForm.smul_q00, BinarySymForm.smul_q01,
    BinarySymForm.smul_q11, smul_eq_mul]
  ring
/-- Determinant-type discriminant $q_{00} q_{11} - q_{01}^2$ of a binary quadratic form. -/
def discrimBinarySymForm {R : Type*} [CommRing R] (Q : BinarySymForm R) : R :=
  Q.q00 * Q.q11 - Q.q01 ^ 2
/-- Positive-semidefinite predicate $Q(u, v) \ge 0$ ($\forall u, v \in \mathbb{R}$). -/
def IsPsd (Q : BinarySymForm ℝ) : Prop := ∀ u v : ℝ, 0 ≤ evalBinarySymForm Q u v
/-- Positive-definite predicate $Q(u, v) > 0$ for all $(u, v) \ne (0, 0)$ in $\mathbb{R}^2$. -/
def IsPosDef (Q : BinarySymForm ℝ) : Prop :=
  ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → 0 < evalBinarySymForm Q u v
/-- Every positive-definite binary quadratic form is positive-semidefinite. -/
theorem IsPosDef.isPsd {Q : BinarySymForm ℝ} (hQ : IsPosDef Q) : IsPsd Q := fun u v ↦ by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · simp [hu, hv, evalBinarySymForm]
    · exact le_of_lt (hQ u v (Or.inr hv))
  · exact le_of_lt (hQ u v (Or.inl hu))

/-- Sylvester criterion for `IsPosDef`: $q_{00} > 0$ and $q_{00} q_{11} - q_{01}^2 > 0$. -/
theorem isPosDef_iff (Q : BinarySymForm ℝ) :
    IsPosDef Q ↔ 0 < Q.q00 ∧ 0 < discrimBinarySymForm Q := by
  constructor
  · intro hQ
    have h00 : 0 < Q.q00 := by simpa [evalBinarySymForm] using hQ 1 0 (Or.inl one_ne_zero)
    have hvec := hQ (-Q.q01) Q.q00 (Or.inr (ne_of_gt h00))
    have hid : evalBinarySymForm Q (-Q.q01) Q.q00 = Q.q00 * discrimBinarySymForm Q := by
      simp only [evalBinarySymForm, discrimBinarySymForm]
      ring
    rw [hid] at hvec
    exact ⟨h00, (mul_pos_iff_of_pos_left h00).mp hvec⟩
  · rintro ⟨h00, hdisc⟩ u v huv
    have hid : Q.q00 * evalBinarySymForm Q u v =
        (Q.q00 * u + Q.q01 * v) ^ 2 + discrimBinarySymForm Q * v ^ 2 := by
      simp only [evalBinarySymForm, discrimBinarySymForm]
      ring
    have hpos : 0 < Q.q00 * evalBinarySymForm Q u v := by
      rw [hid]
      by_cases hv : v = 0
      · subst hv
        exact huv.elim (fun hu ↦ by simpa using sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt h00) hu))
          fun hv0 ↦ False.elim (hv0 rfl)
      · linarith [mul_pos hdisc (sq_pos_of_ne_zero hv), sq_nonneg (Q.q00 * u + Q.q01 * v)]
    exact (mul_pos_iff_of_pos_left h00).mp hpos

/-- Algebraic characterization of `IsPsd`: $q_{00} \ge 0$, $q_{11} \ge 0$, $q_{01}^2 \le q_{00}
q_{11}$. -/
theorem isPsd_iff (Q : BinarySymForm ℝ) :
    IsPsd Q ↔ 0 ≤ Q.q00 ∧ 0 ≤ Q.q11 ∧ Q.q01 ^ 2 ≤ Q.q00 * Q.q11 := by
  constructor
  · intro hQ
    have h00 : 0 ≤ Q.q00 := by simpa [evalBinarySymForm] using hQ 1 0
    have h11 : 0 ≤ Q.q11 := by simpa [evalBinarySymForm] using hQ 0 1
    refine ⟨h00, h11, ?_⟩
    rcases eq_or_lt_of_le h00 with h00_eq | h00_pos
    · have h01_zero : Q.q01 = 0 := by
        by_contra hne
        have ht := hQ (-(Q.q11 + 1) / (2 * Q.q01)) 1
        rw [evalBinarySymForm, ← h00_eq, zero_mul, zero_add, one_pow, mul_one] at ht
        have hmul : 2 * Q.q01 * (-(Q.q11 + 1) / (2 * Q.q01)) = -(Q.q11 + 1) := by field_simp [hne]
        linarith
      rw [h01_zero, ← h00_eq]
      norm_num
    · have hvec := hQ (-Q.q01) Q.q00
      have hid : evalBinarySymForm Q (-Q.q01) Q.q00 = Q.q00 * (Q.q00 * Q.q11 - Q.q01 ^ 2) := by
        simp only [evalBinarySymForm]
        ring
      rw [hid] at hvec
      linarith [nonneg_of_mul_nonneg_right hvec h00_pos]
  · rintro ⟨h00, h11, hdet⟩ u v
    rcases eq_or_lt_of_le h00 with h00_eq | h00_pos
    · have h01_zero : Q.q01 = 0 := by
        have hsq : Q.q01 ^ 2 ≤ 0 := by simpa [← h00_eq] using hdet
        nlinarith [sq_nonneg Q.q01]
      rw [evalBinarySymForm, ← h00_eq, h01_zero]
      nlinarith [sq_nonneg v]
    · have hid : Q.q00 * evalBinarySymForm Q u v =
          (Q.q00 * u + Q.q01 * v) ^ 2 + (Q.q00 * Q.q11 - Q.q01 ^ 2) * v ^ 2 := by
        simp only [evalBinarySymForm]
        ring
      have hprod : 0 ≤ Q.q00 * evalBinarySymForm Q u v := by
        rw [hid]
        linarith [mul_nonneg (by linarith : 0 ≤ Q.q00 * Q.q11 - Q.q01 ^ 2) (sq_nonneg v),
          sq_nonneg (Q.q00 * u + Q.q01 * v)]
      exact nonneg_of_mul_nonneg_right hprod h00_pos

/-- Igusa–Faltings–Chai principal unimodular simplicial cone
$(c_1, c_2, c_3) \mapsto c_1 u^2 + c_2 v^2 + c_3 (u - v)^2$. -/
@[expose]
def igusaPrincipalCone {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) : BinarySymForm R :=
  ⟨c₁ + c₃, -c₃, c₂ + c₃⟩

/-- First coordinate of `igusaPrincipalCone`. -/
@[simp] theorem igusaPrincipalCone_q00 {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) :
    (igusaPrincipalCone c₁ c₂ c₃).q00 = c₁ + c₃ := rfl
/-- Off-diagonal coordinate of `igusaPrincipalCone`. -/
@[simp] theorem igusaPrincipalCone_q01 {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) :
    (igusaPrincipalCone c₁ c₂ c₃).q01 = -c₃ := rfl
/-- Last coordinate of `igusaPrincipalCone`. -/
@[simp] theorem igusaPrincipalCone_q11 {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) :
    (igusaPrincipalCone c₁ c₂ c₃).q11 = c₂ + c₃ := rfl

/-- Rank-$1$ sum-of-squares identity $Q_{c_1, c_2, c_3}(u, v) = c_1 u^2 + c_2 v^2 + c_3(u - v)^2$.
-/
theorem evalBinarySymForm_igusaPrincipalCone {R : Type*} [CommRing R] (c₁ c₂ c₃ u v : R) :
    evalBinarySymForm (igusaPrincipalCone c₁ c₂ c₃) u v =
      c₁ * u ^ 2 + c₂ * v ^ 2 + c₃ * (u - v) ^ 2 := by
  simp only [evalBinarySymForm, igusaPrincipalCone_q00, igusaPrincipalCone_q01,
    igusaPrincipalCone_q11]
  ring

/-- Discriminant formula $c_1 c_2 + c_1 c_3 + c_2 c_3$ on `igusaPrincipalCone`. -/
@[simp] theorem discrimBinarySymForm_igusaPrincipalCone {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) :
    discrimBinarySymForm (igusaPrincipalCone c₁ c₂ c₃) = c₁ * c₂ + c₁ * c₃ + c₂ * c₃ := by
  simp only [discrimBinarySymForm, igusaPrincipalCone_q00, igusaPrincipalCone_q01,
    igusaPrincipalCone_q11]
  ring

/-- Unique coordinate recovery `igusaPrincipalCone (q00 + q01) (q11 + q01) (-q01) = Q`. -/
@[simp] theorem igusaPrincipalCone_recover {R : Type*} [CommRing R] (Q : BinarySymForm R) :
    igusaPrincipalCone (Q.q00 + Q.q01) (Q.q11 + Q.q01) (-Q.q01) = Q :=
  BinarySymForm.ext (by simp [igusaPrincipalCone]) (by simp [igusaPrincipalCone])
    (by simp [igusaPrincipalCone])

/-- Exact coordinate uniqueness for `igusaPrincipalCone`. -/
theorem igusaPrincipalCone_eq_iff {R : Type*} [CommRing R]
    {c₁ c₂ c₃ : R} {Q : BinarySymForm R} :
    igusaPrincipalCone c₁ c₂ c₃ = Q ↔
      c₁ = Q.q00 + Q.q01 ∧ c₂ = Q.q11 + Q.q01 ∧ c₃ = -Q.q01 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · subst h
    exact ⟨by simp, by simp, by simp⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact igusaPrincipalCone_recover Q

private lemma ext_vec3 {R : Type*} {u v : Fin 3 → R}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Linear isomorphism `(Fin 3 → R) ≃ₗ[R] BinarySymForm R` induced by `igusaPrincipalCone`. -/
def igusaConeLinearEquiv (R : Type*) [CommRing R] : (Fin 3 → R) ≃ₗ[R] BinarySymForm R where
  toFun c := igusaPrincipalCone (c 0) (c 1) (c 2)
  map_add' c d := by
    refine BinarySymForm.ext ?_ ?_ ?_
    · simp only [Pi.add_apply, igusaPrincipalCone_q00, BinarySymForm.add_q00]
      ring
    · simp only [Pi.add_apply, igusaPrincipalCone_q01, BinarySymForm.add_q01]
      ring
    · simp only [Pi.add_apply, igusaPrincipalCone_q11, BinarySymForm.add_q11]
      ring
  map_smul' r c := by
    refine BinarySymForm.ext ?_ ?_ ?_
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, igusaPrincipalCone_q00,
        BinarySymForm.smul_q00]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, igusaPrincipalCone_q01,
        BinarySymForm.smul_q01]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, igusaPrincipalCone_q11,
        BinarySymForm.smul_q11]
      ring
  invFun Q := ![Q.q00 + Q.q01, Q.q11 + Q.q01, -Q.q01]
  left_inv c := ext_vec3 (by simp [igusaPrincipalCone]) (by simp [igusaPrincipalCone])
    (by simp [igusaPrincipalCone])
  right_inv Q := igusaPrincipalCone_recover Q

/-- Monomial basis $(u^2, v^2, 2 u v)$ of `BinarySymForm R`. -/
noncomputable def monomialBasis (R : Type*) [CommRing R] :
    Module.Basis (Fin 3) R (BinarySymForm R) :=
  Module.Basis.ofEquivFun
    { toFun := fun Q ↦ ![Q.q00, Q.q11, Q.q01]
      map_add' := fun _ _ ↦ ext_vec3 rfl rfl rfl
      map_smul' := fun _ _ ↦ ext_vec3 rfl rfl rfl
      invFun := fun v ↦ ⟨v 0, v 2, v 1⟩
      left_inv := fun _ ↦ BinarySymForm.ext rfl rfl rfl
      right_inv := fun _ ↦ ext_vec3 rfl rfl rfl }

/-- Explicit upper-triangular $3 \times 3$ matrix of `igusaConeLinearEquiv` in `monomialBasis`. -/
theorem toMatrix_igusaConeLinearEquiv (R : Type*) [CommRing R] :
    LinearMap.toMatrix (Pi.basisFun R (Fin 3)) (monomialBasis R)
        (igusaConeLinearEquiv R).toLinearMap =
      Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, -1]] :=
  ext_vec3
    (ext_vec3 (by simp [LinearMap.toMatrix_apply, monomialBasis, igusaConeLinearEquiv])
      (by simp [LinearMap.toMatrix_apply, monomialBasis, igusaConeLinearEquiv])
      (by simp [LinearMap.toMatrix_apply, monomialBasis, igusaConeLinearEquiv]))
    (ext_vec3 (by simp [LinearMap.toMatrix_apply, monomialBasis, igusaConeLinearEquiv])
      (by simp [LinearMap.toMatrix_apply, monomialBasis, igusaConeLinearEquiv])
      (by simp [LinearMap.toMatrix_apply, monomialBasis, igusaConeLinearEquiv]))
    (ext_vec3 (by simp [LinearMap.toMatrix_apply, monomialBasis, igusaConeLinearEquiv])
      (by simp [LinearMap.toMatrix_apply, monomialBasis, igusaConeLinearEquiv])
      (by simp [LinearMap.toMatrix_apply, monomialBasis, igusaConeLinearEquiv]))

/-- Unimodularity over $\mathbb{Z}$: `igusaConeLinearEquiv ℤ` has determinant $-1$. -/
theorem det_igusaConeLinearEquiv_int :
    Matrix.det (LinearMap.toMatrix (Pi.basisFun ℤ (Fin 3)) (monomialBasis ℤ)
      (igusaConeLinearEquiv ℤ).toLinearMap) = -1 := by
  rw [toMatrix_igusaConeLinearEquiv, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_three, Matrix.submatrix, Matrix.det_fin_two]

/-- The determinant of `igusaConeLinearEquiv ℤ` is a unit in $\mathbb{Z}$. -/
theorem isUnit_det_igusaConeLinearEquiv_int :
    IsUnit (Matrix.det (LinearMap.toMatrix (Pi.basisFun ℤ (Fin 3)) (monomialBasis ℤ)
      (igusaConeLinearEquiv ℤ).toLinearMap)) :=
  det_igusaConeLinearEquiv_int.symm ▸ isUnit_neg_one

/-- Every point of the closed Igusa principal cone ($c_1, c_2, c_3 \ge 0$) is `IsPsd`. -/
theorem isPsd_igusaPrincipalCone {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) : IsPsd (igusaPrincipalCone c₁ c₂ c₃) :=
  fun u v ↦ by
    rw [evalBinarySymForm_igusaPrincipalCone]
    linarith [mul_nonneg hc₁ (sq_nonneg u), mul_nonneg hc₂ (sq_nonneg v),
      mul_nonneg hc₃ (sq_nonneg (u - v))]

/-- Positive-definiteness criterion on the closed Igusa principal cone ($c_1, c_2, c_3 \ge 0$):
`IsPosDef` holds iff at least two of $c_1, c_2, c_3$ are strictly positive. -/
theorem isPosDef_igusaPrincipalCone_iff {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    IsPosDef (igusaPrincipalCone c₁ c₂ c₃) ↔
      (0 < c₁ ∧ 0 < c₂) ∨ (0 < c₁ ∧ 0 < c₃) ∨ (0 < c₂ ∧ 0 < c₃) := by
  rw [isPosDef_iff, igusaPrincipalCone_q00, discrimBinarySymForm_igusaPrincipalCone]
  constructor
  · rintro ⟨_, hdisc⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h12, h13, h23⟩
    have hmul : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (0 < a → b ≤ 0) → a * b = 0 := fun ha hb himp ↦ by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · ring
      · rw [le_antisymm (himp hapos) hb, mul_zero]
    linarith [hmul hc₁ hc₂ h12, hmul hc₁ hc₃ h13, hmul hc₂ hc₃ h23]
  · intro hpair
    have h12 : 0 ≤ c₁ * c₂ := mul_nonneg hc₁ hc₂
    have h13 : 0 ≤ c₁ * c₃ := mul_nonneg hc₁ hc₃
    have h23 : 0 ≤ c₂ * c₃ := mul_nonneg hc₂ hc₃
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact ⟨by linarith, by linarith [mul_pos h1 h2]⟩
    · exact ⟨by linarith, by linarith [mul_pos h1 h3]⟩
    · exact ⟨by linarith, by linarith [mul_pos h2 h3]⟩

/-- Selloni–Voronoi–Gauss reduction ($q_{01} \le 0$ chamber): $-q_{01} \le q_{00}, q_{11}$ implies
membership in `igusaPrincipalCone` with $c_1, c_2, c_3 \ge 0$. -/
theorem selloni_reduction_mem_igusaPrincipalCone {Q : BinarySymForm ℝ}
    (hq01 : Q.q01 ≤ 0) (hq00 : -Q.q01 ≤ Q.q00) (hq11 : -Q.q01 ≤ Q.q11) :
    ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ Q = igusaPrincipalCone c₁ c₂ c₃ :=
  ⟨Q.q00 + Q.q01, Q.q11 + Q.q01, -Q.q01, by linarith, by linarith, by linarith,
    (igusaPrincipalCone_recover Q).symm⟩

/-- Sign-flip $\mathrm{GL}_2(\mathbb{Z})$ involution $(u, v) \mapsto (u, -v)$ on `BinarySymForm R`.
-/
def flipSignSecond {R : Type*} [Neg R] (Q : BinarySymForm R) : BinarySymForm R :=
  ⟨Q.q00, -Q.q01, Q.q11⟩

/-- Involution law `flipSignSecond (flipSignSecond Q) = Q`. -/
@[simp] theorem flipSignSecond_flipSignSecond {R : Type*} [CommRing R] (Q : BinarySymForm R) :
    flipSignSecond (flipSignSecond Q) = Q := BinarySymForm.ext rfl (neg_neg Q.q01) rfl

/-- Evaluation of `flipSignSecond Q` equals $Q(u, -v)$. -/
@[simp] theorem evalBinarySymForm_flipSignSecond {R : Type*} [CommRing R]
    (Q : BinarySymForm R) (u v : R) :
    evalBinarySymForm (flipSignSecond Q) u v = evalBinarySymForm Q u (-v) := by
  simp only [evalBinarySymForm, flipSignSecond]
  ring

/-- Invariance of `IsPsd` under `flipSignSecond`. -/
@[simp] theorem isPsd_flipSignSecond_iff (Q : BinarySymForm ℝ) :
    IsPsd (flipSignSecond Q) ↔ IsPsd Q := by
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · simpa [evalBinarySymForm_flipSignSecond] using h u (-v)
  · rw [evalBinarySymForm_flipSignSecond]
    exact h u (-v)

/-- Invariance of `IsPosDef` under `flipSignSecond`. -/
@[simp] theorem isPosDef_flipSignSecond_iff (Q : BinarySymForm ℝ) :
    IsPosDef (flipSignSecond Q) ↔ IsPosDef Q := by
  simp [isPosDef_iff, discrimBinarySymForm, flipSignSecond]

/-- Opposite Minkowskian chamber ($0 \le q_{01} \le \min(q_{00}, q_{11})$) via `flipSignSecond`. -/
theorem selloni_reduction_pos_offdiag {Q : BinarySymForm ℝ}
    (hq01 : 0 ≤ Q.q01) (hmin : Q.q01 ≤ min Q.q00 Q.q11) :
    ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
      flipSignSecond Q = igusaPrincipalCone c₁ c₂ c₃ :=
  selloni_reduction_mem_igusaPrincipalCone (Q := flipSignSecond Q)
    (by simp [flipSignSecond, hq01])
    (by simp [flipSignSecond, le_trans hmin (min_le_left _ _)])
    (by simp [flipSignSecond, le_trans hmin (min_le_right _ _)])

/-- Sharpness for `igusaPrincipalCone`: $Q(u, v) = u^2 + 2 u v + 2 v^2$ is `IsPosDef` yet lies
outside the single non-negative cone `igusaPrincipalCone`. -/
theorem exists_posDef_not_mem_igusaPrincipalCone :
    ∃ Q : BinarySymForm ℝ, IsPosDef Q ∧
      ¬ ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ Q = igusaPrincipalCone c₁ c₂ c₃ := by
  refine ⟨⟨1, 1, 2⟩, ?_, ?_⟩
  · rw [isPosDef_iff, discrimBinarySymForm]
    norm_num
  · rintro ⟨_, _, c₃, _, _, hc₃, hQ⟩
    have h01 := congrArg BinarySymForm.q01 hQ
    simp only [igusaPrincipalCone_q01] at h01
    linarith

private noncomputable def q00Ratio (R₀ : BinarySymForm ℝ) (t : ℝ) : ℝ :=
  if evalBinarySymForm R₀ t 1 = 0 then 0 else R₀.q00 / evalBinarySymForm R₀ t 1

private lemma q00_le_mul_eval_of_abs_div_lt {R₀ : BinarySymForm ℝ} (hR : IsPsd R₀)
    {t K : ℝ} (ht : |R₀.q01 / R₀.q00| < t) (hK0 : 0 ≤ K) (hK : q00Ratio R₀ t ≤ K) :
    R₀.q00 ≤ K * evalBinarySymForm R₀ t 1 := by
  obtain ⟨h00, _, hdet⟩ := (isPsd_iff R₀).mp hR
  have hev_nonneg : 0 ≤ evalBinarySymForm R₀ t 1 := hR t 1
  rcases eq_or_lt_of_le h00 with h00_eq | h00_pos
  · rw [← h00_eq]
    exact mul_nonneg hK0 hev_nonneg
  · have hev_ne : evalBinarySymForm R₀ t 1 ≠ 0 := by
      intro hzero
      have hid : R₀.q00 * evalBinarySymForm R₀ t 1 =
          (R₀.q00 * t + R₀.q01) ^ 2 + (R₀.q00 * R₀.q11 - R₀.q01 ^ 2) := by
        simp only [evalBinarySymForm]
        ring
      rw [hzero, mul_zero] at hid
      have hlin : R₀.q00 * t + R₀.q01 = 0 := by nlinarith [sq_nonneg (R₀.q00 * t + R₀.q01)]
      have hteq : t = -(R₀.q01 / R₀.q00) := by
        field_simp [ne_of_gt h00_pos]
        linarith
      have habs : t ≤ |R₀.q01 / R₀.q00| := by simpa [hteq, abs_neg] using le_abs_self t
      linarith
    have hev_pos : 0 < evalBinarySymForm R₀ t 1 := lt_of_le_of_ne hev_nonneg (Ne.symm hev_ne)
    have hK' : R₀.q00 / evalBinarySymForm R₀ t 1 ≤ K := by simpa [q00Ratio, hev_ne] using hK
    have hmul := mul_le_mul_of_nonneg_right hK' (le_of_lt hev_pos)
    have hdiv : R₀.q00 / evalBinarySymForm R₀ t 1 * evalBinarySymForm R₀ t 1 = R₀.q00 :=
      div_mul_cancel₀ _ hev_ne
    linarith

/-- Universal simplicial-cone obstruction on $\mathcal{C}_2^+$: no single $3$-ray simplicial cone
generated by `IsPsd` forms $R_1, R_2, R_3$ covers all `IsPosDef` forms without
$\mathrm{GL}_2(\mathbb{Z})$-action. -/
theorem no_single_psd_simplicial_cone_covers_posDef
    {R₁ R₂ R₃ : BinarySymForm ℝ} (h₁ : IsPsd R₁) (h₂ : IsPsd R₂) (h₃ : IsPsd R₃) :
    ∃ Q : BinarySymForm ℝ, IsPosDef Q ∧
      ¬ ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ Q = c₁ • R₁ + c₂ • R₂ + c₃ • R₃ := by
  let m := max |R₁.q01 / R₁.q00| (max |R₂.q01 / R₂.q00| |R₃.q01 / R₃.q00|)
  let t : ℝ := m + 1
  have hmt : m < t := lt_add_one m
  let K : ℝ := max 0 (max (q00Ratio R₁ t) (max (q00Ratio R₂ t) (q00Ratio R₃ t))) + 1
  have hK0 : 0 ≤ K := by linarith [le_max_left 0 (max (q00Ratio R₁ t)
    (max (q00Ratio R₂ t) (q00Ratio R₃ t)))]
  have hm_lt : max (q00Ratio R₁ t) (max (q00Ratio R₂ t) (q00Ratio R₃ t)) ≤ K := by
    linarith [le_max_right 0 (max (q00Ratio R₁ t) (max (q00Ratio R₂ t) (q00Ratio R₃ t)))]
  have hb1 := q00_le_mul_eval_of_abs_div_lt h₁ (lt_of_le_of_lt (le_max_left _ _) hmt) hK0
    (le_trans (le_max_left _ _) hm_lt)
  have hb2 := q00_le_mul_eval_of_abs_div_lt h₂
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hmt) hK0
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_lt)
  have hb3 := q00_le_mul_eval_of_abs_div_lt h₃
    (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hmt) hK0
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_lt)
  let Q : BinarySymForm ℝ := ⟨K + 1, -(K + 1) * t, (K + 1) * t ^ 2 + 1⟩
  refine ⟨Q, ?_, ?_⟩
  · rw [isPosDef_iff, discrimBinarySymForm]
    have hq00_pos : 0 < Q.q00 := by linarith [show Q.q00 = K + 1 from rfl]
    have hdisc : Q.q00 * Q.q11 - Q.q01 ^ 2 = K + 1 := by
      dsimp [Q]
      ring
    rw [hdisc]
    exact ⟨hq00_pos, by linarith⟩
  · rintro ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hQeq⟩
    have hq00 : K + 1 = c₁ * R₁.q00 + c₂ * R₂.q00 + c₃ * R₃.q00 := by
      simpa [Q] using congrArg BinarySymForm.q00 hQeq
    have hev : (1 : ℝ) = c₁ * evalBinarySymForm R₁ t 1 + c₂ * evalBinarySymForm R₂ t 1 +
        c₃ * evalBinarySymForm R₃ t 1 := by
      have he := congrArg (fun P ↦ evalBinarySymForm P t 1) hQeq
      simp only [evalBinarySymForm_add, evalBinarySymForm_smul] at he
      have hQ1 : evalBinarySymForm Q t 1 = 1 := by
        dsimp [Q, evalBinarySymForm]
        ring
      rwa [hQ1] at he
    have hc1 := mul_le_mul_of_nonneg_left hb1 hc₁
    have hc2 := mul_le_mul_of_nonneg_left hb2 hc₂
    have hc3 := mul_le_mul_of_nonneg_left hb3 hc₃
    nlinarith

/-! ### 4. Minimal Baily–Borel Boundary Poset, Codimension Gap, and $\Phi_0, \Phi_1$ Operators -/

/-- Strata of the minimal Baily–Borel Satake compactification
$\mathcal{A}_{2, N}^* = \mathcal{A}_{2, N} \sqcup \mathcal{A}_{1, N} \sqcup \mathcal{A}_{0, N}$. -/
inductive SiegelBailyBorelStratum where
  /-- Open genus-$2$ Siegel modular threefold $\mathcal{A}_{2, N}$ (corank $0$). -/
  | openThreefold
  /-- One-dimensional Klingen modular-curve cusp stratum $\mathcal{A}_{1, N}$ (corank $1$). -/
  | klingenModularCurve
  /-- Zero-dimensional Siegel cusp stratum $\mathcal{A}_{0, N}$ (corank $2$). -/
  | siegelZeroCusp
  deriving DecidableEq, Repr

/-- Numerical closure-incidence rank (`siegelZeroCusp ↦ 0`, `klingenModularCurve ↦ 1`,
`openThreefold ↦ 2`). -/
@[expose]
def stratumRank : SiegelBailyBorelStratum → Fin 3
  | .siegelZeroCusp => 0
  | .klingenModularCurve => 1
  | .openThreefold => 2

/-- Injectivity of `stratumRank`. -/
theorem stratumRank_injective : Function.Injective stratumRank := by
  refine Function.LeftInverse.injective (g := fun i : Fin 3 ↦ match i.1 with
    | 0 => .siegelZeroCusp | 1 => .klingenModularCurve | _ => .openThreefold) fun s ↦ ?_
  cases s
  · rfl
  · rfl
  · rfl

/-- Linear (hence partial) order on `SiegelBailyBorelStratum` given by Zariski closure incidence
$\mathcal{A}_{0, N} \le \mathcal{A}_{1, N} \le \mathcal{A}_{2, N}$. -/
instance instLinearOrderSiegelBailyBorelStratum : LinearOrder SiegelBailyBorelStratum :=
  LinearOrder.lift' stratumRank stratumRank_injective

/-- Complex dimension ($3, 1, 0$) of each Baily–Borel stratum of $\mathcal{A}_{2, N}^*$. -/
@[expose]
def complexDim : SiegelBailyBorelStratum → ℕ
  | .openThreefold => 3
  | .klingenModularCurve => 1
  | .siegelZeroCusp => 0

/-- Complex codimension ($0, 2, 3$) of each Baily–Borel stratum inside $\mathcal{A}_{2, N}^*$. -/
@[expose]
def complexCodim : SiegelBailyBorelStratum → ℕ
  | .openThreefold => 0
  | .klingenModularCurve => 2
  | .siegelZeroCusp => 3

/-- Dimension of the open Siegel threefold is $3$. -/
@[simp] theorem complexDim_openThreefold : complexDim .openThreefold = 3 := rfl
/-- Dimension of the Klingen modular-curve boundary stratum is $1$. -/
@[simp] theorem complexDim_klingenModularCurve : complexDim .klingenModularCurve = 1 := rfl
/-- Dimension of the $0$-dimensional Siegel cusp stratum is $0$. -/
@[simp] theorem complexDim_siegelZeroCusp : complexDim .siegelZeroCusp = 0 := rfl
/-- Codimension of the open Siegel threefold is $0$. -/
@[simp] theorem complexCodim_openThreefold : complexCodim .openThreefold = 0 := rfl
/-- Codimension of the Klingen modular-curve boundary stratum is $2$. -/
@[simp] theorem complexCodim_klingenModularCurve : complexCodim .klingenModularCurve = 2 := rfl
/-- Codimension of the $0$-dimensional Siegel cusp stratum is $3$. -/
@[simp] theorem complexCodim_siegelZeroCusp : complexCodim .siegelZeroCusp = 3 := rfl

/-- Dimension-codimension complementarity `complexDim s + complexCodim s = 3`. -/
@[simp] theorem complexDim_add_complexCodim (s : SiegelBailyBorelStratum) :
    complexDim s + complexCodim s = 3 := by
  cases s
  · rfl
  · rfl
  · rfl

/-- Strict monotonicity of `complexDim` along Zariski closure incidence. -/
theorem complexDim_strictMono : StrictMono complexDim := by
  intro s₁ s₂ hlt
  change stratumRank s₁ < stratumRank s₂ at hlt
  rcases s₁ with _ | _ | _
  · rcases s₂ with _ | _ | _
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (by norm_num [stratumRank] at hlt)
    · exact False.elim (by norm_num [stratumRank] at hlt)
  · rcases s₂ with _ | _ | _
    · norm_num
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (by norm_num [stratumRank] at hlt)
  · rcases s₂ with _ | _ | _
    · norm_num
    · norm_num
    · exact False.elim (lt_irrefl _ hlt)

/-- Complex dimension ($3, 2, 2$) of the preimage in $\mathcal{A}_{2, N}^{\mathrm{tor}}$. -/
@[expose] def toroidalPreimageDim : SiegelBailyBorelStratum → ℕ
  | .openThreefold => 3
  | .klingenModularCurve => 2
  | .siegelZeroCusp => 2
/-- Complex codimension ($0, 1, 1$) of the toroidal normal-crossing boundary preimage. -/
@[expose] def toroidalPreimageCodim (s : SiegelBailyBorelStratum) : ℕ := 3 - toroidalPreimageDim s
/-- Blow-down fiber dimension ($0, 1, 2$) of $\pi : \mathcal{A}_{2, N}^{\mathrm{tor}} \to
\mathcal{A}_{2, N}^*$. -/
@[expose] def blowdownFiberDim (s : SiegelBailyBorelStratum) : ℕ :=
  toroidalPreimageDim s - complexDim s
/-- Toroidal divisor codimension over the Klingen cusp is $1$. -/
@[simp] theorem toroidalPreimageCodim_klingenModularCurve :
    toroidalPreimageCodim .klingenModularCurve = 1 := rfl
/-- Toroidal divisor codimension over the Siegel $0$-cusp is $1$. -/
@[simp] theorem toroidalPreimageCodim_siegelZeroCusp :
    toroidalPreimageCodim .siegelZeroCusp = 1 := rfl
/-- Hartogs / Koecher codimension-$\ge 2$ gap theorem: a stratum of $\mathcal{A}_{2, N}^*$ is a
boundary component (`s ≠ .openThreefold`) iff its complex codimension is at least $2$. -/
theorem two_le_complexCodim_iff_ne_openThreefold (s : SiegelBailyBorelStratum) :
    2 ≤ complexCodim s ↔ s ≠ .openThreefold := by
  cases s
  · simp
  · simp
  · simp
/-- Contrast between the codimension-$1$ toroidal normal-crossing boundary and the
codimension-$\ge 2$ minimal Baily–Borel boundary, witnessed by positive blow-down fiber dimension.
-/
theorem toroidal_divisor_vs_bailyBorel_codim_gap {s : SiegelBailyBorelStratum}
    (hs : s ≠ .openThreefold) :
    toroidalPreimageCodim s = 1 ∧ 2 ≤ complexCodim s ∧ 1 ≤ blowdownFiberDim s := by
  cases s
  · exact False.elim (hs rfl)
  · exact ⟨rfl, le_rfl, le_rfl⟩
  · exact ⟨rfl, Nat.le_succ 2, Nat.le_succ 1⟩
/-- Half-integral symmetric $2 \times 2$ Fourier dual lattice index
$T = \begin{psmallmatrix} n & r/2 \\ r/2 & m \end{psmallmatrix} \in \mathrm{Sym}_2^*(\mathbb{Z})$
corresponding to the integral binary quadratic form $n u^2 + r u v + m v^2$. -/
@[ext]
structure HalfIntegralSymForm where
  /-- Upper-left diagonal integer entry $n \in \mathbb{Z}$. -/
  diag0 : ℤ
  /-- Doubled off-diagonal integer entry $r = 2 T_{0, 1} \in \mathbb{Z}$. -/
  twoOffDiag : ℤ
  /-- Lower-right diagonal integer entry $m \in \mathbb{Z}$. -/
  diag1 : ℤ
  deriving DecidableEq, Repr

/-- Zero half-integral symmetric form $\begin{psmallmatrix} 0 & 0 \\ 0 & 0 \end{psmallmatrix}$. -/
instance instZeroHalfIntegralSymForm : Zero HalfIntegralSymForm := ⟨⟨0, 0, 0⟩⟩

/-- Canonical real symmetric form $\langle n, r / 2, m \rangle \in
\mathrm{BinarySymForm}(\mathbb{R})$ attached to $T \in \mathrm{Sym}_2^*(\mathbb{Z})$. -/
@[expose]
noncomputable def toRealBinarySymForm (T : HalfIntegralSymForm) : BinarySymForm ℝ :=
  ⟨(T.diag0 : ℝ), (T.twoOffDiag : ℝ) / 2, (T.diag1 : ℝ)⟩

/-- Formal genus-$2$ Siegel $q$-expansion series $T \mapsto a(T)$ indexed by the half-integral dual
lattice `HalfIntegralSymForm` ($\mathrm{Sym}_2^*(\mathbb{Z})$). -/
abbrev FormalSiegelQExpansion (R : Type*) := HalfIntegralSymForm → R
/-- Half-integral positive-semidefinite index predicate
$0 \le n$, $0 \le m$, and $r^2 \le 4 n m$ on $\mathrm{Sym}_2^*(\mathbb{Z})$ governing Koecher's
principle. -/
def IsHalfIntegralPsd (T : HalfIntegralSymForm) : Prop :=
  0 ≤ T.diag0 ∧ 0 ≤ T.diag1 ∧ T.twoOffDiag ^ 2 ≤ 4 * T.diag0 * T.diag1
/-- Equivalence between `IsHalfIntegralPsd T` on $\mathrm{Sym}_2^*(\mathbb{Z})$ and real
positive-semidefiniteness `IsPsd (toRealBinarySymForm T)`. -/
theorem isHalfIntegralPsd_iff_real_isPsd (T : HalfIntegralSymForm) :
    IsHalfIntegralPsd T ↔ IsPsd (toRealBinarySymForm T) := by
  rw [IsHalfIntegralPsd, isPsd_iff, toRealBinarySymForm]
  dsimp only
  constructor
  · rintro ⟨h0, h1, hdisc⟩
    have h0r : (0 : ℝ) ≤ (T.diag0 : ℝ) := by exact_mod_cast h0
    have h1r : (0 : ℝ) ≤ (T.diag1 : ℝ) := by exact_mod_cast h1
    have hdr : ((T.twoOffDiag : ℝ)) ^ 2 ≤ 4 * (T.diag0 : ℝ) * (T.diag1 : ℝ) := by
      exact_mod_cast hdisc
    exact ⟨h0r, h1r, by linarith⟩
  · rintro ⟨h0r, h1r, hdr⟩
    have h4 : ((T.twoOffDiag : ℝ)) ^ 2 ≤ 4 * (T.diag0 : ℝ) * (T.diag1 : ℝ) := by linarith
    exact ⟨by exact_mod_cast h0r, by exact_mod_cast h1r, by exact_mod_cast h4⟩
/-- Holomorphic formal $q$-expansion predicate (Koecher's principle support on
$\mathrm{Sym}_2^*(\mathbb{Z})$). -/
def IsHolomorphicQExpansion {R : Type*} [Zero R] (f : FormalSiegelQExpansion R) : Prop :=
  ∀ T : HalfIntegralSymForm, ¬ IsHalfIntegralPsd T → f T = 0
/-- Strictly positive-definite half-integral index predicate $0 < n$ and $0 < 4 n m - r^2$ on
$\mathrm{Sym}_2^*(\mathbb{Z})$. -/
def IsStrictlyPosDefInt (T : HalfIntegralSymForm) : Prop :=
  0 < T.diag0 ∧ 0 < 4 * T.diag0 * T.diag1 - T.twoOffDiag ^ 2
/-- Every strictly positive-definite half-integral index is positive-semidefinite. -/
theorem IsStrictlyPosDefInt.isHalfIntegralPsd {T : HalfIntegralSymForm}
    (hT : IsStrictlyPosDefInt T) : IsHalfIntegralPsd T := by
  rcases hT with ⟨h00, hdisc⟩
  have hprod : 0 < 4 * T.diag0 * T.diag1 := by nlinarith [sq_nonneg T.twoOffDiag]
  have h4pos : 0 < 4 * T.diag0 := by omega
  exact ⟨le_of_lt h00, le_of_lt ((mul_pos_iff_of_pos_left h4pos).mp hprod), by linarith⟩
/-- Equivalence between `IsStrictlyPosDefInt T` on $\mathrm{Sym}_2^*(\mathbb{Z})$ and real
`IsPosDef (toRealBinarySymForm T)`. -/
theorem isStrictlyPosDefInt_iff_real_isPosDef (T : HalfIntegralSymForm) :
    IsStrictlyPosDefInt T ↔ IsPosDef (toRealBinarySymForm T) := by
  rw [IsStrictlyPosDefInt, isPosDef_iff, discrimBinarySymForm, toRealBinarySymForm]
  dsimp only
  constructor
  · rintro ⟨h0, hdisc⟩
    have h0r : (0 : ℝ) < (T.diag0 : ℝ) := by exact_mod_cast h0
    have hdr : (0 : ℝ) < 4 * (T.diag0 : ℝ) * (T.diag1 : ℝ) - ((T.twoOffDiag : ℝ)) ^ 2 := by
      exact_mod_cast hdisc
    exact ⟨h0r, by linarith⟩
  · rintro ⟨h0r, hdr⟩
    have h4 : (0 : ℝ) < 4 * (T.diag0 : ℝ) * (T.diag1 : ℝ) - ((T.twoOffDiag : ℝ)) ^ 2 := by
      linarith
    exact ⟨by exact_mod_cast h0r, by exact_mod_cast h4⟩
/-- Cuspidal formal $q$-expansion predicate: $f$ is supported strictly on `IsStrictlyPosDefInt`. -/
def IsCuspidalQExpansion {R : Type*} [Zero R] (f : FormalSiegelQExpansion R) : Prop :=
  ∀ T : HalfIntegralSymForm, ¬ IsStrictlyPosDefInt T → f T = 0
/-- Every cuspidal $q$-expansion satisfies Koecher's holomorphic support condition. -/
theorem IsCuspidalQExpansion.isHolomorphicQExpansion {R : Type*} [Zero R]
    {f : FormalSiegelQExpansion R} (hf : IsCuspidalQExpansion f) : IsHolomorphicQExpansion f :=
  fun T hnot ↦ hf T fun hpos ↦ hnot hpos.isHalfIntegralPsd
/-- Siegel $\Phi_0$-operator (`f ↦ f 0`) restricting to the $0$-dimensional Siegel cusp. -/
@[expose] def siegelPhiZero (R : Type*) [CommRing R] : FormalSiegelQExpansion R →ₗ[R] R where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Evaluation rule `siegelPhiZero R f = f 0`. -/
@[simp] theorem siegelPhiZero_apply {R : Type*} [CommRing R] (f : FormalSiegelQExpansion R) :
    siegelPhiZero R f = f 0 := rfl
/-- Klingen $\Phi_1$-operator (`f ↦ fun n ↦ f ⟨n, 0, 0⟩`) along the Klingen modular curve. -/
@[expose] def klingenPhiOne (R : Type*) [CommRing R] : FormalSiegelQExpansion R →ₗ[R] (ℕ → R) where
  toFun f n := f ⟨(n : ℤ), 0, 0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Evaluation rule `klingenPhiOne R f n = f ⟨n, 0, 0⟩`. -/
@[simp] theorem klingenPhiOne_apply {R : Type*} [CommRing R] (f : FormalSiegelQExpansion R)
    (n : ℕ) : klingenPhiOne R f n = f ⟨(n : ℤ), 0, 0⟩ := rfl
/-- Constant-term evaluation $\mathrm{ev}_0 : (\mathbb{N} \to R) \to_R R$ at the elliptic cusp. -/
@[expose] def ellipticCuspEvalZero (R : Type*) [CommRing R] : (ℕ → R) →ₗ[R] R where
  toFun g := g 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Evaluation rule `ellipticCuspEvalZero R g = g 0`. -/
@[simp] theorem ellipticCuspEvalZero_apply {R : Type*} [CommRing R] (g : ℕ → R) :
    ellipticCuspEvalZero R g = g 0 := rfl
/-- Pointwise incident flag compatibility $\Phi_0(f) = \Phi_1(f)(0)$. -/
theorem siegelPhiZero_eq_klingenPhiOne_zero {R : Type*} [CommRing R]
    (f : FormalSiegelQExpansion R) : siegelPhiZero R f = klingenPhiOne R f 0 := rfl
/-- Linear-operator factorization $\Phi_0 = \mathrm{ev}_0 \circ \Phi_1$. -/
@[simp] theorem ellipticCuspEvalZero_comp_klingenPhiOne (R : Type*) [CommRing R] :
    (ellipticCuspEvalZero R).comp (klingenPhiOne R) = siegelPhiZero R :=
  LinearMap.ext fun _ ↦ rfl
/-- Inclusion of kernels $\ker \Phi_1 \le \ker \Phi_0$. -/
theorem ker_klingenPhiOne_le_ker_siegelPhiZero (R : Type*) [CommRing R] :
    LinearMap.ker (klingenPhiOne R) ≤ LinearMap.ker (siegelPhiZero R) := by
  intro f hf
  rw [LinearMap.mem_ker] at hf ⊢
  rw [siegelPhiZero_eq_klingenPhiOne_zero, hf, Pi.zero_apply]
/-- Every cuspidal $q$-expansion lies in $\ker \Phi_1 \sqcap \ker \Phi_0$. -/
theorem IsCuspidalQExpansion.mem_ker_klingenPhiOne_inf_siegelPhiZero {R : Type*} [CommRing R]
    {f : FormalSiegelQExpansion R} (hf : IsCuspidalQExpansion f) :
    f ∈ LinearMap.ker (klingenPhiOne R) ⊓ LinearMap.ker (siegelPhiZero R) := by
  have h1 : f ∈ LinearMap.ker (klingenPhiOne R) := by
    rw [LinearMap.mem_ker]
    ext n
    rw [klingenPhiOne_apply, Pi.zero_apply]
    refine hf ⟨(n : ℤ), 0, 0⟩ ?_
    rintro ⟨_, hdisc⟩
    simp at hdisc
  exact ⟨h1, ker_klingenPhiOne_le_ker_siegelPhiZero R h1⟩
/-- Siegel–Eisenstein-type formal series supported at the zero index $T = 0$. -/
def siegelBoundarySeries (R : Type*) [CommRing R] : FormalSiegelQExpansion R :=
  fun T ↦ if T = 0 then 1 else 0
/-- Klingen–Eisenstein-type formal series supported at $T = \langle 1, 0, 0 \rangle$. -/
def klingenBoundarySeries (R : Type*) [CommRing R] : FormalSiegelQExpansion R :=
  fun T ↦ if T = ⟨1, 0, 0⟩ then 1 else 0
/-- Minimal half-integral cuspidal formal series supported at
$T = \begin{psmallmatrix} 1 & 1/2 \\ 1/2 & 1 \end{psmallmatrix}$ (`⟨1, 1, 1⟩`, discriminant $3$). -/
def minimalCuspSeries (R : Type*) [CommRing R] : FormalSiegelQExpansion R :=
  fun T ↦ if T = ⟨1, 1, 1⟩ then 1 else 0

/-- Sharpness of the boundary filtration
$\text{cuspidal} \subsetneq \ker \Phi_0 \subsetneq \text{holomorphic}$:
(1) `siegelBoundarySeries R` is holomorphic with $\Phi_0 \ne 0$,
(2) `klingenBoundarySeries R` is holomorphic with $\Phi_0 = 0$ and $\Phi_1 \ne 0$ (non-cuspidal),
(3) `minimalCuspSeries R` (at genuine half-integral index $\langle 1, 1, 1 \rangle$) is nonzero and
cuspidal (lying in $\ker \Phi_1 \sqcap \ker \Phi_0$). -/
theorem boundary_phi_filtration_sharpness (R : Type*) [CommRing R] [Nontrivial R] :
    (IsHolomorphicQExpansion (siegelBoundarySeries R) ∧
      siegelPhiZero R (siegelBoundarySeries R) ≠ 0) ∧
    (IsHolomorphicQExpansion (klingenBoundarySeries R) ∧
      siegelPhiZero R (klingenBoundarySeries R) = 0 ∧
      klingenPhiOne R (klingenBoundarySeries R) ≠ 0 ∧
      ¬ IsCuspidalQExpansion (klingenBoundarySeries R)) ∧
    (IsCuspidalQExpansion (minimalCuspSeries R) ∧ minimalCuspSeries R ≠ 0) := by
  refine ⟨⟨fun T hnot ↦ ?_, by simp [siegelBoundarySeries]⟩,
    ⟨fun T hnot ↦ ?_, ?_, ?_, ?_⟩, ⟨fun T hnot ↦ ?_, ?_⟩⟩
  · dsimp [siegelBoundarySeries]
    split_ifs with hT
    · exact False.elim (hnot (hT ▸ ⟨by change (0 : ℤ) ≤ 0; norm_num,
        by change (0 : ℤ) ≤ 0; norm_num,
        by change (0 : ℤ) ^ 2 ≤ 4 * 0 * 0; norm_num⟩))
    · rfl
  · dsimp [klingenBoundarySeries]
    split_ifs with hT
    · exact False.elim (hnot (hT ▸ ⟨by norm_num, le_rfl, by norm_num⟩))
    · rfl
  · have hne : (0 : HalfIntegralSymForm) ≠ ⟨1, 0, 0⟩ := fun h ↦
      zero_ne_one (congrArg HalfIntegralSymForm.diag0 h)
    simp [klingenBoundarySeries, hne]
  · intro hzero
    simpa [klingenBoundarySeries] using congrFun hzero 1
  · intro hcusp
    have hmem : klingenBoundarySeries R ∈ LinearMap.ker (klingenPhiOne R) :=
      hcusp.mem_ker_klingenPhiOne_inf_siegelPhiZero.1
    rw [LinearMap.mem_ker] at hmem
    simpa [klingenBoundarySeries] using congrFun hmem 1
  · dsimp [minimalCuspSeries]
    split_ifs with hT
    · exact False.elim (hnot (hT ▸ ⟨by norm_num, by norm_num⟩))
    · rfl
  · intro hzero
    simpa [minimalCuspSeries] using congrFun hzero ⟨1, 1, 1⟩

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.ToroidalBailyBorel
