/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
public import PaperLib.Analysis.SeveralComplexVariables.ToroidalCompactification.TubeUniformization
public import PaperLib.NumberTheory.ShimuraVarieties.SemiabelianRaynaudExtension
public import TauCeti.Geometry.Toric.Algebraic.Regular

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Toric.Algebraic.Examples.AffineRay

/-!
# Genus-2 Principal Voronoi Cone, Congruence Action, and Level-N Dual Monoids

Constructs the principal genus-$2$ first Voronoi cone
$\sigma_0 = \mathbb{R}_{\ge 0}\langle e_{11}, e_{22}, (e_1 - e_2)(e_1 - e_2)^{\mathsf{T}}\rangle$
in $\mathrm{Sym}_2(\mathbb{R})$, its $\mathrm{GL}_2(\mathbb{Z})$-congruence orbit, and the
level-$N$ unipotent dual semigroups, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Symmetric Matrices and $\mathrm{GL}_2(\mathbb{Z})$-Congruence Action**: defines the coordinate
   representation `vorSym2Mat` of $\mathrm{Sym}_2(R) \simeq R^3$ and the congruence matrix
   `vorSym2CongrMat` satisfying $\det(\mathrm{Sym}^2 g) = (\det g)^3$, inducing unimodular
   automorphisms on $\mathrm{Sym}_2(\mathbb{Z})$ and $\mathrm{Sym}_2(\mathbb{R})$.
2. **Principal Voronoi Cone, Regularity, and $A_2$-Norm Pairwise Face Intersection**: constructs
   `vorPrincipalMaxCone` ($\det = +1$), its translates `vorOrbitMaxCone γ`, and faces
   `vorFaceRealCone γ I`, proving strict convexity (salience), `TauCeti.Toric.IsRegularCone`,
   exact pairwise face intersection via the Eisenstein $A_2$ norm form $p^2 + p q + q^2 \ge 1$,
   and positive-semidefinite support.
3. **Level-$N$ Cocharacter Lattice and Dual Monoid Isomorphism**: defines the level-$N$ lattice
   embedding $N \cdot \mathrm{Sym}_2(\mathbb{Z}) \hookrightarrow \mathrm{Sym}_2(\mathbb{R})$ for
   $N \ge 3$ and constructs the explicit additive monoid isomorphism
   `vorMaxConeDualEquiv : σ^∨ ∩ Sym_2(ℤ)^* ≃+ (Fin 3 →₀ ℕ)`.

## Main definitions

* `vorSym2Mat`, `matToVorSym2`, `vorSym2CongrMat`, `vorSym2CongrAddEquiv`, `vorSym2CongrLin`.
* `vorPrincipalVec`, `vorPrincipalMaxCone`, `vorPrincipalDualMat`, `vorOrbitMaxCone`,
  `vorIntCast`, `vorFaceRealCone`, `vorPrincipalCone`, `vorPrincipalWall`.
* `siegelLevelLatticeMap`, `vorMaxConeDualEquiv`, `vorPrincipalConeDualEquiv`.

## Main results

* `vorSym2CongrMat_hom_and_det`, `vorPrincipalMaxCone_unimodular_and_dual`,
  `isUnimodular_vorOrbitMaxCone`.
* `mem_vorFaceRealCone_iff`, `salient_vorFaceRealCone`, `map_vorSym2CongrLin_vorFaceRealCone`,
  `vorFaceRealCone_isFaceOf_of_subset`, `exists_subset_eq_of_isFaceOf_vorFaceRealCone`,
  `isRegularCone_vorFaceRealCone`.
* `vorFaceRealCone_inf_eq`, `vorFaceRealCone_inf_isFaceOf_left`,
  `vorSym2Mat_mem_psd_of_mem_vorFaceRealCone`.
* `isIntegralLattice_siegelLevel`, `realCharacter_siegelLevel_eq`, `dualSemigroup_siegelLevel_eq`,
  `mem_dualSemigroup_vorFaceRealCone_iff`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031, Ch. IV--V.
* Y. Namikawa, *Toroidal Compactification of Siegel Spaces*, Lecture Notes in Math. **812**,
  Springer, Berlin, 1980, ISBN 978-3-540-10021-8, MR0584625, Zbl 0466.14011.
* A. Ash, D. Mumford, M. Rapoport, and Y.-S. Tai, *Smooth Compactifications of Locally Symmetric
  Varieties*, 2nd ed., Cambridge Univ. Press, 2010, ISBN 978-0-521-73955-9,
  MR2590897, Zbl 1209.14001.

## Tags

Siegel threefold, Voronoi cone, unimodular cone, Eisenstein norm, regular toric cone, dual monoid
-/

public section

open Matrix Finset
open AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
open TauCeti.Toric
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Symmetric $2 \times 2$ Matrices and $\mathrm{GL}_2(\mathbb{Z})$ Congruence -/

section CongruenceAction

/-- Symmetric $2 \times 2$ matrix corresponding to coordinates $(a, b, c) \in R^3$. -/
@[expose]
def vorSym2Mat {R : Type*} (v : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![v 0, v 1], ![v 1, v 2]]

/-- Coordinate vector $(M_{00}, M_{01}, M_{11})$ of a $2 \times 2$ matrix $M$. -/
@[expose]
def matToVorSym2 {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) : Fin 3 → R :=
  ![M 0 0, M 0 1, M 1 1]

/-- Every matrix `vorSym2Mat v` is symmetric. -/
theorem isSymm_vorSym2Mat {R : Type*} (v : Fin 3 → R) : (vorSym2Mat v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Coordinate projection `matToVorSym2 (vorSym2Mat v) = v`. -/
@[simp]
theorem matToVorSym2_vorSym2Mat {R : Type*} (v : Fin 3 → R) :
    matToVorSym2 (vorSym2Mat v) = v := by
  ext i; fin_cases i <;> rfl

/-- Entry formulas for `vorSym2Mat v`. -/
@[simp]
theorem vorSym2Mat_entries {R : Type*} (v : Fin 3 → R) :
    vorSym2Mat v 0 0 = v 0 ∧ vorSym2Mat v 0 1 = v 1 ∧
      vorSym2Mat v 1 0 = v 1 ∧ vorSym2Mat v 1 1 = v 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The $3 \times 3$ matrix of the congruence action $X \mapsto g X g^{\mathsf{T}}$ on
$\mathrm{Sym}_2(R) \simeq R^3$. -/
@[expose]
def vorSym2CongrMat {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![
    ![g 0 0 * g 0 0, 2 * g 0 0 * g 0 1, g 0 1 * g 0 1],
    ![g 0 0 * g 1 0, g 0 0 * g 1 1 + g 0 1 * g 1 0, g 0 1 * g 1 1],
    ![g 1 0 * g 1 0, 2 * g 1 0 * g 1 1, g 1 1 * g 1 1]]

/-- `vorSym2CongrMat g` acts on coordinates identically to $X \mapsto g X g^{\mathsf{T}}$. -/
theorem vorSym2Mat_mulVec_congrMat {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 3 → R) :
    vorSym2Mat (vorSym2CongrMat g *ᵥ v) = g * vorSym2Mat v * g.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vorSym2Mat, vorSym2CongrMat, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- `vorSym2CongrMat` is multiplicative with determinant $\det(\mathrm{Sym}^2 g) = (\det g)^3$. -/
theorem vorSym2CongrMat_hom_and_det {R : Type*} [CommRing R] (g₁ g₂ : Matrix (Fin 2) (Fin 2) R) :
    vorSym2CongrMat (1 : Matrix (Fin 2) (Fin 2) R) = 1 ∧
      vorSym2CongrMat (g₁ * g₂) = vorSym2CongrMat g₁ * vorSym2CongrMat g₂ ∧
      (vorSym2CongrMat g₁).det = g₁.det ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [vorSym2CongrMat]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [vorSym2CongrMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  · simp [vorSym2CongrMat, Matrix.det_fin_three, Matrix.det_fin_two]; ring

/-- Real-cast compatibility `coneRealMatrix (vorSym2CongrMat g) = vorSym2CongrMat (g.map _)`. -/
theorem coneRealMatrix_vorSym2CongrMat (g : Matrix (Fin 2) (Fin 2) ℤ) :
    coneRealMatrix (vorSym2CongrMat g) = vorSym2CongrMat (g.map Int.cast) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coneRealMatrix_apply, vorSym2CongrMat]

/-- Every $\gamma \in \mathrm{GL}_2(\mathbb{Z})$ acts unimodularly on $\mathrm{Sym}_2(\mathbb{Z})$.
-/
theorem isUnimodularCone_vorSym2CongrMat (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    IsUnimodularCone (vorSym2CongrMat γ.1) := by
  rw [isUnimodularCone_iff_isUnit_det, (vorSym2CongrMat_hom_and_det γ.1 γ.1).2.2]
  exact ((Matrix.isUnit_iff_isUnit_det γ.1).mp γ.isUnit).pow 3

/-- Additive automorphism of $\mathrm{Sym}_2(\mathbb{Z}) \simeq \mathbb{Z}^3$ from $\gamma$. -/
@[expose]
def vorSym2CongrAddEquiv (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) where
  toFun v := vorSym2CongrMat γ.1 *ᵥ v
  invFun v := vorSym2CongrMat γ⁻¹.1 *ᵥ v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← (vorSym2CongrMat_hom_and_det γ⁻¹.1 γ.1).2.1,
      show γ⁻¹.1 * γ.1 = 1 from γ.inv_val, (vorSym2CongrMat_hom_and_det (1 : _) 1).1,
      Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← (vorSym2CongrMat_hom_and_det γ.1 γ⁻¹.1).2.1,
      show γ.1 * γ⁻¹.1 = 1 from γ.val_inv, (vorSym2CongrMat_hom_and_det (1 : _) 1).1,
      Matrix.one_mulVec]
  map_add' _ _ := Matrix.mulVec_add _ _ _

/-- Real-linear automorphism of $\mathrm{Sym}_2(\mathbb{R}) \simeq \mathbb{R}^3$ from $\gamma$. -/
@[expose]
def vorSym2CongrLin (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := coneRealMatrix (vorSym2CongrMat γ.1) *ᵥ x
  invFun x := coneRealMatrix (vorSym2CongrMat γ⁻¹.1) *ᵥ x
  left_inv x := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← coneRealMatrix_mul,
      ← (vorSym2CongrMat_hom_and_det γ⁻¹.1 γ.1).2.1, show γ⁻¹.1 * γ.1 = 1 from γ.inv_val,
      (vorSym2CongrMat_hom_and_det (1 : _) 1).1, coneRealMatrix_one, Matrix.one_mulVec]
  right_inv x := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← coneRealMatrix_mul,
      ← (vorSym2CongrMat_hom_and_det γ.1 γ⁻¹.1).2.1, show γ.1 * γ⁻¹.1 = 1 from γ.val_inv,
      (vorSym2CongrMat_hom_and_det (1 : _) 1).1, coneRealMatrix_one, Matrix.one_mulVec]
  map_add' _ _ := Matrix.mulVec_add _ _ _
  map_smul' c x := by simp [Matrix.mulVec_smul]

/-- Evaluation lemma for `vorSym2CongrAddEquiv`. -/
@[simp]
theorem vorSym2CongrAddEquiv_apply (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (v : Fin 3 → ℤ) :
    vorSym2CongrAddEquiv γ v = vorSym2CongrMat γ.1 *ᵥ v := rfl

/-- Evaluation lemma for `vorSym2CongrLin`. -/
@[simp]
theorem vorSym2CongrLin_apply (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (x : Fin 3 → ℝ) :
    vorSym2CongrLin γ x = coneRealMatrix (vorSym2CongrMat γ.1) *ᵥ x := rfl

end CongruenceAction

/-! ### 2. Principal Genus-$2$ Voronoi Cone, Regularity, and $A_2$-Norm Intersection -/

section PrincipalVoronoiCone

/-- The three primitive rank-$1$ generating vectors $e_1, e_2, e_1 - e_2 \in \mathbb{Z}^2$ of the
principal genus-$2$ Voronoi cone. -/
@[expose]
def vorPrincipalVec : Fin 3 → (Fin 2 → ℤ)
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![1, -1]

/-- Principal maximal Voronoi cone $\sigma_0$ with rays $e_{11}, e_{22},
(e_1 - e_2)(e_1 - e_2)^{\mathsf{T}}$ in $\mathrm{Sym}_2(\mathbb{Z}) \simeq \mathbb{Z}^3$. -/
@[expose]
def vorPrincipalMaxCone : ToroidalMaximalCone 3 where
  rayMatrix := Matrix.of ![![1, 0, 1], ![0, 0, -1], ![0, 1, 1]]

/-- Explicit inverse (dual basis) matrix of `vorPrincipalMaxCone.rayMatrix`. -/
@[expose]
def vorPrincipalDualMat : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, -1, 0]]

/-- `vorPrincipalMaxCone` has ray determinant $+1$, is unimodular, and has exact dual matrix
`vorPrincipalDualMat`. -/
theorem vorPrincipalMaxCone_unimodular_and_dual :
    vorPrincipalMaxCone.rayMatrix.det = 1 ∧ vorPrincipalMaxCone.IsUnimodular ∧
      toroidalDualMatrix vorPrincipalMaxCone.rayMatrix = vorPrincipalDualMat ∧
      vorPrincipalDualMat * vorPrincipalMaxCone.rayMatrix = 1 ∧
      vorPrincipalMaxCone.rayMatrix * vorPrincipalDualMat = 1 := by
  have hdet : vorPrincipalMaxCone.rayMatrix.det = 1 := by
    simp [vorPrincipalMaxCone, Matrix.det_fin_three]
  have huni : vorPrincipalMaxCone.IsUnimodular :=
    (isUnimodularCone_iff_det_eq_one_or_neg_one _).mpr (Or.inl hdet)
  have hLR : vorPrincipalDualMat * vorPrincipalMaxCone.rayMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [vorPrincipalDualMat, vorPrincipalMaxCone, Matrix.mul_apply, Fin.sum_univ_three]
  have hRL : vorPrincipalMaxCone.rayMatrix * vorPrincipalDualMat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [vorPrincipalDualMat, vorPrincipalMaxCone, Matrix.mul_apply, Fin.sum_univ_three]
  have hdual : toroidalDualMatrix vorPrincipalMaxCone.rayMatrix = vorPrincipalDualMat := by
    calc toroidalDualMatrix vorPrincipalMaxCone.rayMatrix
        = toroidalDualMatrix vorPrincipalMaxCone.rayMatrix *
            (vorPrincipalMaxCone.rayMatrix * vorPrincipalDualMat) := by rw [hRL, Matrix.mul_one]
      _ = (toroidalDualMatrix vorPrincipalMaxCone.rayMatrix * vorPrincipalMaxCone.rayMatrix) *
            vorPrincipalDualMat := (Matrix.mul_assoc _ _ _).symm
      _ = vorPrincipalDualMat := by rw [toroidalDualMatrix_mul huni, Matrix.one_mul]
  exact ⟨hdet, huni, hdual, hLR, hRL⟩

/-- Dual coordinates of the barycenter $(2, -1, 2)$ of `vorPrincipalCone` equal $(1, 1, 1)$. -/
theorem vorPrincipalDualMat_mulVec_barycenter :
    coneRealMatrix vorPrincipalDualMat *ᵥ (![2, -1, 2] : Fin 3 → ℝ) = ![1, 1, 1] := by
  ext k; fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, coneRealMatrix_apply, vorPrincipalDualMat, Fin.sum_univ_three]
    <;> norm_num

/-- Maximal Voronoi cone $\gamma \cdot \sigma_0$ for $\gamma \in \mathrm{GL}_2(\mathbb{Z})$. -/
@[expose]
def vorOrbitMaxCone (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : ToroidalMaximalCone 3 where
  rayMatrix := vorSym2CongrMat γ.1 * vorPrincipalMaxCone.rayMatrix

/-- Every $\mathrm{GL}_2(\mathbb{Z})$-translate $\gamma \cdot \sigma_0$ is unimodular with
$\det U_{\gamma \cdot \sigma_0} = (\det \gamma)^3 \in \{1, -1\}$. -/
theorem isUnimodular_vorOrbitMaxCone (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (vorOrbitMaxCone γ).IsUnimodular ∧ (vorOrbitMaxCone γ).rayMatrix.det = γ.1.det ^ 3 := by
  have hdet : (vorOrbitMaxCone γ).rayMatrix.det = γ.1.det ^ 3 := by
    simp [vorOrbitMaxCone, Matrix.det_mul, (vorSym2CongrMat_hom_and_det γ.1 γ.1).2.2,
      vorPrincipalMaxCone_unimodular_and_dual.1]
  exact ⟨isUnimodularCone_mul (isUnimodularCone_vorSym2CongrMat γ)
    vorPrincipalMaxCone_unimodular_and_dual.2.1, hdet⟩

/-- Standard lattice embedding $\mathbb{Z}^3 \hookrightarrow \mathbb{R}^3$. -/
@[expose]
def vorIntCast : (Fin 3 → ℤ) →+ (Fin 3 → ℝ) := (Int.castAddHom ℝ).compLeft (Fin 3)

/-- Coordinate evaluation of `vorIntCast`. -/
@[simp]
theorem vorIntCast_apply (v : Fin 3 → ℤ) (i : Fin 3) : vorIntCast v i = (v i : ℝ) := rfl

/-- Compatibility of `vorSym2CongrLin` and `vorSym2CongrAddEquiv` along `vorIntCast`. -/
theorem vorSym2CongrLin_vorIntCast (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (v : Fin 3 → ℤ) :
    vorSym2CongrLin γ (vorIntCast v) = vorIntCast (vorSym2CongrAddEquiv γ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, coneRealMatrix_apply]

/-- Identity orbit maximal cone equals `vorPrincipalMaxCone`. -/
theorem vorOrbitMaxCone_one_rayMatrix :
    (vorOrbitMaxCone 1).rayMatrix = vorPrincipalMaxCone.rayMatrix := by
  simp [vorOrbitMaxCone, (vorSym2CongrMat_hom_and_det (1 : Matrix (Fin 2) (Fin 2) ℤ) 1).1]

/-- Identity orbit rays equal `vorPrincipalMaxCone.ray`. -/
theorem vorOrbitMaxCone_one_ray (j : Fin 3) :
    (vorOrbitMaxCone 1).ray j = vorPrincipalMaxCone.ray j := by
  ext i; simp [ToroidalMaximalCone.ray_apply, vorOrbitMaxCone_one_rayMatrix]

/-- Explicit rays of `vorPrincipalMaxCone`. -/
theorem vorPrincipalMaxCone_rays :
    vorPrincipalMaxCone.ray 0 = ![1, 0, 0] ∧
      vorPrincipalMaxCone.ray 1 = ![0, 0, 1] ∧
      vorPrincipalMaxCone.ray 2 = ![1, -1, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [vorPrincipalMaxCone, ToroidalMaximalCone.ray_apply])

/-- Real pointed cone spanned by the subset $I \subseteq \{0, 1, 2\}$ of rays of
$\gamma \cdot \sigma_0$. -/
@[expose]
noncomputable def vorFaceRealCone (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (I : Finset (Fin 3)) : PointedCone ℝ (Fin 3 → ℝ) :=
  PointedCone.hull ℝ (vorIntCast '' ((vorOrbitMaxCone γ).ray '' (I : Set (Fin 3))))

/-- Principal genus-$2$ Voronoi maximal cone $\sigma_0$ as a real `PointedCone`. -/
@[expose]
noncomputable def vorPrincipalCone : PointedCone ℝ (Fin 3 → ℝ) :=
  vorFaceRealCone 1 Finset.univ

/-- Principal corank-$1$ Levi wall $\tau_{01} = \mathbb{R}_{\ge 0}\langle e_{11}, e_{22}\rangle$. -/
@[expose]
noncomputable def vorPrincipalWall : PointedCone ℝ (Fin 3 → ℝ) :=
  vorFaceRealCone 1 {0, 1}

/-- Equation lemma `vorPrincipalCone = vorFaceRealCone 1 Finset.univ`. -/
theorem vorPrincipalCone_eq_face : vorPrincipalCone = vorFaceRealCone 1 Finset.univ := rfl

/-- Equation lemma `vorPrincipalWall = vorFaceRealCone 1 {0, 1}`. -/
theorem vorPrincipalWall_eq_face : vorPrincipalWall = vorFaceRealCone 1 {0, 1} := rfl

private lemma vorIntCast_ray_eq (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (j : Fin 3) :
    vorIntCast ((vorOrbitMaxCone γ).ray j) =
      coneRealMatrix (vorOrbitMaxCone γ).rayMatrix *ᵥ (Pi.single j (1 : ℝ)) := by
  ext i
  simp [ToroidalMaximalCone.ray_apply, Matrix.mulVec, dotProduct, coneRealMatrix_apply,
    Pi.single_apply]

private lemma vorDual_mulVec_ray (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (j : Fin 3) :
    coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ
      vorIntCast ((vorOrbitMaxCone γ).ray j) = Pi.single j (1 : ℝ) := by
  rw [vorIntCast_ray_eq, Matrix.mulVec_mulVec, ← coneRealMatrix_mul,
    toroidalDualMatrix_mul (isUnimodular_vorOrbitMaxCone γ).1, coneRealMatrix_one,
    Matrix.one_mulVec]

/-- Exact dual-coordinate characterization of `vorFaceRealCone γ I`. -/
theorem mem_vorFaceRealCone_iff (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (I : Finset (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ vorFaceRealCone γ I ↔
      (∀ j : Fin 3,
        0 ≤ (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ x) j) ∧
      ∀ j ∉ I,
        (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ x) j = 0 := by
  set U := (vorOrbitMaxCone γ).rayMatrix
  set Uinv := toroidalDualMatrix U
  have huni := (isUnimodular_vorOrbitMaxCone γ).1
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦
      (∀ j, 0 ≤ (coneRealMatrix Uinv *ᵥ y) j) ∧ ∀ j ∉ I, (coneRealMatrix Uinv *ᵥ y) j = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [vorDual_mulVec_ray]
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hkj : k = j <;> simp [hkj]
      · have hne : k ≠ j := fun h ↦ hk (h ▸ hj)
        simp [hne]
    · simp
    · rintro y z _ _ ⟨hy1, hy2⟩ ⟨hz1, hz2⟩
      simp only [Matrix.mulVec_add, Pi.add_apply]
      exact ⟨fun j ↦ add_nonneg (hy1 j) (hz1 j), fun j hj ↦ by rw [hy2 j hj, hz2 j hj, add_zero]⟩
    · rintro c y _ ⟨hy1, hy2⟩
      have hsm : coneRealMatrix Uinv *ᵥ (c • y) = (c : ℝ) • (coneRealMatrix Uinv *ᵥ y) := by
        change coneRealMatrix Uinv *ᵥ ((c : ℝ) • y) = _
        exact Matrix.mulVec_smul _ _ _
      rw [hsm]
      exact ⟨fun j ↦ mul_nonneg c.2 (hy1 j), fun j hj ↦ by simp [hy2 j hj]⟩
  · rintro ⟨hnn, hzero⟩
    set c : Fin 3 → ℝ := coneRealMatrix Uinv *ᵥ x
    have hx_eq : x = ∑ j ∈ I, (⟨c j, hnn j⟩ : Nonneg ℝ) •
        vorIntCast ((vorOrbitMaxCone γ).ray j) := by
      have hU : coneRealMatrix U *ᵥ c = x := by
        rw [Matrix.mulVec_mulVec, ← coneRealMatrix_mul, mul_toroidalDualMatrix huni,
          coneRealMatrix_one, Matrix.one_mulVec]
      rw [← hU]
      ext i
      have hterm (j : Fin 3) :
          ((⟨c j, hnn j⟩ : Nonneg ℝ) • vorIntCast ((vorOrbitMaxCone γ).ray j)) i =
            (U i j : ℝ) * c j := by
        change c j * (vorIntCast ((vorOrbitMaxCone γ).ray j) i) = _
        simp [vorIntCast, ToroidalMaximalCone.ray_apply, mul_comm, U]
      rw [Finset.sum_apply]
      simp_rw [hterm]
      change ∑ j : Fin 3, (U i j : ℝ) * c j = ∑ j ∈ I, (U i j : ℝ) * c j
      exact (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by
        rw [hzero j hj, mul_zero]).symm
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (PointedCone.subset_hull ⟨_, ⟨j, hj, rfl⟩, rfl⟩)

/-- Every Voronoi cone `vorFaceRealCone γ I` is strictly convex (salient). -/
theorem salient_vorFaceRealCone (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (I : Finset (Fin 3)) :
    (vorFaceRealCone γ I : ConvexCone ℝ (Fin 3 → ℝ)).Salient := by
  intro x hx hx0 hnx
  have h1 := ((mem_vorFaceRealCone_iff γ I x).mp hx).1
  have h2 := ((mem_vorFaceRealCone_iff γ I (-x)).mp hnx).1
  have hzero : coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ x = 0 := by
    ext j
    have hj1 := h1 j
    have hj2 : 0 ≤ -(coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ x) j := by
      simpa [Matrix.mulVec_neg, Pi.neg_apply] using h2 j
    simp only [Pi.zero_apply]
    linarith
  have hLR : coneRealMatrix (vorOrbitMaxCone γ).rayMatrix *
      coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) = 1 := by
    rw [← coneRealMatrix_mul, mul_toroidalDualMatrix (isUnimodular_vorOrbitMaxCone γ).1,
      coneRealMatrix_one]
  exact hx0 (by
    calc x = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = coneRealMatrix (vorOrbitMaxCone γ).rayMatrix *ᵥ
            (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ x) := by
          rw [← hLR, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero])

/-- $\mathrm{GL}_2(\mathbb{Z})$-equivariance of the Voronoi cones. -/
theorem map_vorSym2CongrLin_vorFaceRealCone (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (I : Finset (Fin 3)) :
    PointedCone.map (vorSym2CongrLin γ₁).toLinearMap (vorFaceRealCone γ₂ I) =
      vorFaceRealCone (γ₁ * γ₂) I := by
  change Submodule.map ((vorSym2CongrLin γ₁).toLinearMap.restrictScalars (Nonneg ℝ))
      (Submodule.span (Nonneg ℝ) _) = Submodule.span (Nonneg ℝ) _
  rw [Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  have hray : (vorSym2CongrLin γ₁).toLinearMap (vorIntCast ((vorOrbitMaxCone γ₂).ray j)) =
      vorIntCast ((vorOrbitMaxCone (γ₁ * γ₂)).ray j) := by
    change coneRealMatrix (vorSym2CongrMat γ₁.1) *ᵥ vorIntCast ((vorOrbitMaxCone γ₂).ray j) = _
    rw [vorIntCast_ray_eq, vorIntCast_ray_eq, Matrix.mulVec_mulVec, ← coneRealMatrix_mul]
    congr 2
    simp only [vorOrbitMaxCone, Units.val_mul,
      (vorSym2CongrMat_hom_and_det γ₁.1 γ₂.1).2.1, Matrix.mul_assoc]
  exact Iff.of_eq (congrArg (· = y) hray)

/-- Every subset $J \subseteq I$ cuts out a face of `vorFaceRealCone γ I`. -/
theorem vorFaceRealCone_isFaceOf_of_subset (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    {I J : Finset (Fin 3)} (hJI : J ⊆ I) :
    (vorFaceRealCone γ J).IsFaceOf (vorFaceRealCone γ I) := by
  refine ⟨Submodule.span_mono (Set.image_mono (Set.image_mono hJI)),
    fun {x y a} hx hy ha hxy ↦ ?_⟩
  have hx' := (mem_vorFaceRealCone_iff γ I x).mp hx
  have hy' := (mem_vorFaceRealCone_iff γ I y).mp hy
  have hxy' := (mem_vorFaceRealCone_iff γ J (a • x + y)).mp hxy
  refine (mem_vorFaceRealCone_iff γ J x).mpr ⟨hx'.1, fun j hj ↦ ?_⟩
  have hsum := hxy'.2 j hj
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hsum
  have hax : a * (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ x) j = 0 :=
    by nlinarith [hx'.1 j, hy'.1 j]
  exact (mul_eq_zero.mp hax).resolve_left ha.ne'

/-- Conversely, every face of `vorFaceRealCone γ I` equals `vorFaceRealCone γ J` for some
$J \subseteq I$. -/
theorem exists_subset_eq_of_isFaceOf_vorFaceRealCone (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (I : Finset (Fin 3)) {F : PointedCone ℝ (Fin 3 → ℝ)}
    (hF : F.IsFaceOf (vorFaceRealCone γ I)) :
    ∃ J ⊆ I, F = vorFaceRealCone γ J := by
  classical
  let J : Finset (Fin 3) := I.filter (fun j ↦ vorIntCast ((vorOrbitMaxCone γ).ray j) ∈ F)
  refine ⟨J, Finset.filter_subset _ I, le_antisymm ?_ ?_⟩
  · intro x hx
    have hxI := (mem_vorFaceRealCone_iff γ I x).mp (hF.le hx)
    refine (mem_vorFaceRealCone_iff γ J x).mpr ⟨hxI.1, fun j hjJ ↦ ?_⟩
    by_cases hjI : j ∈ I
    · have hnotF : vorIntCast ((vorOrbitMaxCone γ).ray j) ∉ F := by
        intro hmem; exact hjJ (Finset.mem_filter.mpr ⟨hjI, hmem⟩)
      by_contra hc0
      have hcpos : 0 < (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ x) j :=
        lt_of_le_of_ne (hxI.1 j) (Ne.symm hc0)
      set c := (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ x) j
      have hr : vorIntCast ((vorOrbitMaxCone γ).ray j) ∈ vorFaceRealCone γ I :=
        PointedCone.subset_hull ⟨_, ⟨j, hjI, rfl⟩, rfl⟩
      have hb : x - c • vorIntCast ((vorOrbitMaxCone γ).ray j) ∈ vorFaceRealCone γ I := by
        refine (mem_vorFaceRealCone_iff γ I _).mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
        · simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, vorDual_mulVec_ray,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hkj : k = j
          · subst hkj; simp [c]
          · simp [hkj, hxI.1 k]
        · have hkj : k ≠ j := fun h ↦ hk (h ▸ hjI)
          simp [Matrix.mulVec_sub, Matrix.mulVec_smul, vorDual_mulVec_ray, hkj, hxI.2 k hk]
      have hsum : c • vorIntCast ((vorOrbitMaxCone γ).ray j) +
          (x - c • vorIntCast ((vorOrbitMaxCone γ).ray j)) = x := by abel
      exact hnotF (hF.mem_of_smul_add_mem hr hb hcpos (hsum.symm ▸ hx))
    · exact hxI.2 j hjI
  · exact Submodule.span_le.mpr (by
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact (Finset.mem_filter.mp hj).2)

/-- Every cone `vorFaceRealCone γ I` is regular (`TauCeti.Toric.IsRegularCone`) for `vorIntCast`. -/
theorem isRegularCone_vorFaceRealCone (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (I : Finset (Fin 3)) : IsRegularCone vorIntCast (vorFaceRealCone γ I) := by
  have hprod := isRegularCone_affineRayCone.prod
    (isRegularCone_affineRayCone.prod isRegularCone_affineRayCone)
  let splitZ : ((Fin 1 → ℤ) × ((Fin 1 → ℤ) × (Fin 1 → ℤ))) ≃+ (Fin 3 → ℤ) :=
    { toFun := fun p ↦ ![p.1 0, p.2.1 0, p.2.2 0]
      invFun := fun v ↦ (fun _ ↦ v 0, (fun _ ↦ v 1, fun _ ↦ v 2))
      left_inv := fun ⟨a, b, c⟩ ↦ by ext i <;> simp [Subsingleton.elim i 0]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let splitR : ((Fin 1 → ℝ) × ((Fin 1 → ℝ) × (Fin 1 → ℝ))) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p ↦ ![p.1 0, p.2.1 0, p.2.2 0]
      invFun := fun v ↦ (fun _ ↦ v 0, (fun _ ↦ v 1, fun _ ↦ v 2))
      left_inv := fun ⟨a, b, c⟩ ↦ by ext i <;> simp [Subsingleton.elim i 0]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  set U := (vorOrbitMaxCone γ).rayMatrix
  have huni := (isUnimodular_vorOrbitMaxCone γ).1
  let eZ : ((Fin 1 → ℤ) × ((Fin 1 → ℤ) × (Fin 1 → ℤ))) ≃+ (Fin 3 → ℤ) :=
    splitZ.trans
      { toFun := U.mulVec
        invFun := (toroidalDualMatrix U).mulVec
        left_inv := fun v ↦ by
          rw [Matrix.mulVec_mulVec, toroidalDualMatrix_mul huni, Matrix.one_mulVec]
        right_inv := fun v ↦ by
          rw [Matrix.mulVec_mulVec, mul_toroidalDualMatrix huni, Matrix.one_mulVec]
        map_add' := Matrix.mulVec_add U }
  let eR : ((Fin 1 → ℝ) × ((Fin 1 → ℝ) × (Fin 1 → ℝ))) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    splitR.trans
      { toFun := (coneRealMatrix U).mulVec
        invFun := (coneRealMatrix (toroidalDualMatrix U)).mulVec
        left_inv := fun x ↦ by
          rw [Matrix.mulVec_mulVec, ← coneRealMatrix_mul, toroidalDualMatrix_mul huni,
            coneRealMatrix_one, Matrix.one_mulVec]
        right_inv := fun x ↦ by
          rw [Matrix.mulVec_mulVec, ← coneRealMatrix_mul, mul_toroidalDualMatrix huni,
            coneRealMatrix_one, Matrix.one_mulVec]
        map_add' := Matrix.mulVec_add _
        map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
  have hfe : ∀ p, eR ((((Int.castAddHom ℝ).compLeft (Fin 1)).prodMap
      (((Int.castAddHom ℝ).compLeft (Fin 1)).prodMap ((Int.castAddHom ℝ).compLeft (Fin 1)))) p) =
      vorIntCast (eZ p) := by
    rintro ⟨a, b, c⟩
    ext i
    simp [eR, eZ, splitR, splitZ, vorIntCast, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, coneRealMatrix_apply]
  have hmap : PointedCone.map eR.toLinearMap
      (affineRayCone.prod (affineRayCone.prod affineRayCone)) =
      vorFaceRealCone γ Finset.univ := by
    ext x
    rw [PointedCone.mem_map, mem_vorFaceRealCone_iff]
    constructor
    · rintro ⟨⟨a, b, c⟩, hmem, rfl⟩
      rcases Submodule.mem_prod.mp hmem with ⟨ha, hbc⟩
      rcases Submodule.mem_prod.mp hbc with ⟨hb, hc⟩
      have hback : coneRealMatrix (toroidalDualMatrix U) *ᵥ eR (a, b, c) =
          ![a 0, b 0, c 0] := by
        change coneRealMatrix (toroidalDualMatrix U) *ᵥ (coneRealMatrix U *ᵥ ![a 0, b 0, c 0]) = _
        rw [Matrix.mulVec_mulVec, ← coneRealMatrix_mul, toroidalDualMatrix_mul huni,
          coneRealMatrix_one, Matrix.one_mulVec]
      change (∀ j, 0 ≤ (coneRealMatrix (toroidalDualMatrix U) *ᵥ eR (a, b, c)) j) ∧
        ∀ j ∉ Finset.univ, (coneRealMatrix (toroidalDualMatrix U) *ᵥ eR (a, b, c)) j = 0
      rw [hback]
      refine ⟨fun j ↦ ?_, fun j hj ↦ False.elim (hj (Finset.mem_univ j))⟩
      fin_cases j
      · simpa [mem_affineRayCone_iff] using ha
      · simpa [mem_affineRayCone_iff] using hb
      · simpa [mem_affineRayCone_iff] using hc
    · rintro ⟨hnn, -⟩
      refine ⟨eR.symm x, ?_, eR.apply_symm_apply x⟩
      refine Submodule.mem_prod.mpr ⟨?_, Submodule.mem_prod.mpr ⟨?_, ?_⟩⟩ <;>
        simpa [eR, splitR, mem_affineRayCone_iff] using hnn _
  have hregMax : IsRegularCone vorIntCast (vorFaceRealCone γ Finset.univ) :=
    hmap ▸ hprod.map_equiv hfe
  exact hregMax.of_isFaceOf (vorFaceRealCone_isFaceOf_of_subset γ (Finset.subset_univ I))

private lemma a2Norm_ge_one_and_eq_iff (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    1 ≤ v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 ∧
      (v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 = 1 ↔
        ∃ j : Fin 3, v = vorPrincipalVec j ∨ v = -vorPrincipalVec j) := by
  have h4 : 4 * (v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2) = (2 * v 0 + v 1) ^ 2 + 3 * v 1 ^ 2 := by ring
  refine ⟨?_, ⟨fun heq ↦ ?_, ?_⟩⟩
  · by_contra hlt
    have hv1 : v 1 = 0 := by nlinarith
    have hv0 : v 0 = 0 := by nlinarith
    exact hv (by ext i; fin_cases i <;> assumption)
  · have hv1_le : v 1 ≤ 1 := by nlinarith
    have hv1_ge : -1 ≤ v 1 := by nlinarith
    have hcases : v 1 = -1 ∨ v 1 = 0 ∨ v 1 = 1 := by omega
    rcases hcases with h1 | h1 | h1
    · have hv0_le : v 0 ≤ 1 := by nlinarith
      have hv0_ge : 0 ≤ v 0 := by nlinarith
      have h0 : v 0 = 0 ∨ v 0 = 1 := by omega
      rcases h0 with h0 | h0
      · exact ⟨1, Or.inr (by ext i; fin_cases i <;> simp [vorPrincipalVec, h0, h1])⟩
      · exact ⟨2, Or.inl (by ext i; fin_cases i <;> simp [vorPrincipalVec, h0, h1])⟩
    · have hv0_sq : v 0 * v 0 = 1 := by nlinarith
      have h0 : v 0 = -1 ∨ v 0 = 1 := by
        have hfac : (v 0 - 1) * (v 0 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      rcases h0 with h0 | h0
      · exact ⟨0, Or.inr (by ext i; fin_cases i <;> simp [vorPrincipalVec, h0, h1])⟩
      · exact ⟨0, Or.inl (by ext i; fin_cases i <;> simp [vorPrincipalVec, h0, h1])⟩
    · have hv0_le : v 0 ≤ 0 := by nlinarith
      have hv0_ge : -1 ≤ v 0 := by nlinarith
      have h0 : v 0 = -1 ∨ v 0 = 0 := by omega
      rcases h0 with h0 | h0
      · exact ⟨2, Or.inr (by ext i; fin_cases i <;> simp [vorPrincipalVec, h0, h1])⟩
      · exact ⟨1, Or.inl (by ext i; fin_cases i <;> simp [vorPrincipalVec, h0, h1])⟩
  · rintro ⟨j, rfl | rfl⟩ <;> fin_cases j <;> simp [vorPrincipalVec]

private def vorA2Func : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

private lemma vorA2Func_orbitRay (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (j : Fin 3) :
    let w := γ.1 *ᵥ vorPrincipalVec j
    vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray j)) =
        ((w 0 ^ 2 + w 0 * w 1 + w 1 ^ 2 : ℤ) : ℝ) ∧
      1 ≤ vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray j)) ∧
      (vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray j)) = 1 ↔
        ∃ i : Fin 3, (vorOrbitMaxCone γ).ray j = vorPrincipalMaxCone.ray i) := by
  intro w
  have hray_mat : ∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (k : Fin 3),
      (vorSym2CongrMat g * vorPrincipalMaxCone.rayMatrix) 0 k = (g *ᵥ vorPrincipalVec k) 0 ^ 2 ∧
      (vorSym2CongrMat g * vorPrincipalMaxCone.rayMatrix) 1 k =
        (g *ᵥ vorPrincipalVec k) 0 * (g *ᵥ vorPrincipalVec k) 1 ∧
      (vorSym2CongrMat g * vorPrincipalMaxCone.rayMatrix) 2 k = (g *ᵥ vorPrincipalVec k) 1 ^ 2 := by
    intro g k
    fin_cases k <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      simp [vorSym2CongrMat, vorPrincipalMaxCone, vorPrincipalVec, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  have hval : vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray j)) =
      ((w 0 ^ 2 + w 0 * w 1 + w 1 ^ 2 : ℤ) : ℝ) := by
    obtain ⟨h0, h1, h2⟩ := hray_mat γ.1 j
    change ((vorOrbitMaxCone γ).ray j 0 : ℝ) + ((vorOrbitMaxCone γ).ray j 1 : ℝ) +
      ((vorOrbitMaxCone γ).ray j 2 : ℝ) = _
    simp only [ToroidalMaximalCone.ray_apply, vorOrbitMaxCone, h0, h1, h2]
    push_cast; rfl
  have hwne : w ≠ 0 := by
    intro h0
    have hvp : vorPrincipalVec j = 0 := by
      calc vorPrincipalVec j = (γ⁻¹.1 * γ.1) *ᵥ vorPrincipalVec j := by
            rw [show γ⁻¹.1 * γ.1 = 1 from γ.inv_val, Matrix.one_mulVec]
        _ = γ⁻¹.1 *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    fin_cases j <;> simp [vorPrincipalVec] at hvp
  have ha2 := a2Norm_ge_one_and_eq_iff w hwne
  refine ⟨hval, by rw [hval]; exact_mod_cast ha2.1, ?_⟩
  rw [hval, show (1 : ℝ) = ((1 : ℤ) : ℝ) from by norm_num, Int.cast_inj, ha2.2]
  constructor
  · rintro ⟨i, hi | hi⟩ <;>
      (refine ⟨i, ?_⟩; ext k
       obtain ⟨h0, h1, h2⟩ := hray_mat γ.1 j
       obtain ⟨p0, p1, p2⟩ := hray_mat 1 i
       have h1m : vorSym2CongrMat (1 : Matrix (Fin 2) (Fin 2) ℤ) * vorPrincipalMaxCone.rayMatrix =
           vorPrincipalMaxCone.rayMatrix := by
         rw [(vorSym2CongrMat_hom_and_det (1 : _) 1).1, Matrix.one_mul]
       rw [h1m] at p0 p1 p2
       simp only [Matrix.one_mulVec] at p0 p1 p2
       fin_cases k <;>
         simp [ToroidalMaximalCone.ray_apply, vorOrbitMaxCone, h0, h1, h2, p0, p1, p2, w, hi])
  · rintro ⟨i, hi⟩
    have heq : vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray j)) = 1 := by
      rw [hi]
      fin_cases i <;>
        simp [vorA2Func, vorIntCast, vorPrincipalMaxCone, ToroidalMaximalCone.ray_apply]
    exact ha2.2.mp (by exact_mod_cast (hval.symm.trans heq))

/-- Exact pairwise face intersection formula for any two Voronoi cones. -/
theorem vorFaceRealCone_inf_eq (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (I₁ I₂ : Finset (Fin 3)) :
    vorFaceRealCone γ₁ I₁ ⊓ vorFaceRealCone γ₂ I₂ =
      vorFaceRealCone γ₁ (I₁.filter (fun j ↦
        ∃ k ∈ I₂, (vorOrbitMaxCone γ₁).ray j = (vorOrbitMaxCone γ₂).ray k)) := by
  classical
  have hred : ∀ (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (A B : Finset (Fin 3)),
      vorFaceRealCone 1 A ⊓ vorFaceRealCone γ B =
        vorFaceRealCone 1 (A.filter (fun j ↦
          ∃ k ∈ B, (vorOrbitMaxCone 1).ray j = (vorOrbitMaxCone γ).ray k)) := by
    intro γ A B
    have hU1 : (vorOrbitMaxCone 1).rayMatrix = vorPrincipalMaxCone.rayMatrix := by
      simp [vorOrbitMaxCone, (vorSym2CongrMat_hom_and_det (1 : Matrix (Fin 2) (Fin 2) ℤ) 1).1]
    have hray1 (j : Fin 3) : (vorOrbitMaxCone 1).ray j = vorPrincipalMaxCone.ray j := by
      ext i; simp [ToroidalMaximalCone.ray_apply, hU1]
    have hA2_1 (j : Fin 3) : vorA2Func (vorIntCast ((vorOrbitMaxCone 1).ray j)) = 1 := by
      rw [hray1]; fin_cases j <;>
        simp [vorA2Func, vorIntCast, vorPrincipalMaxCone, ToroidalMaximalCone.ray_apply]
    refine le_antisymm ?_ (le_inf
      (Submodule.span_mono (Set.image_mono (Set.image_mono (Finset.filter_subset _ A))))
      (Submodule.span_le.mpr (by
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨k, hk, hjk⟩
        exact PointedCone.subset_hull ⟨_, ⟨k, hk, hjk.symm⟩, rfl⟩)))
    intro x ⟨hxA, hxB⟩
    have hxA' := (mem_vorFaceRealCone_iff 1 A x).mp hxA
    have hxB' := (mem_vorFaceRealCone_iff γ B x).mp hxB
    set c := coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone 1).rayMatrix) *ᵥ x
    set d := coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix) *ᵥ x
    have hdecomp (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (S : Finset (Fin 3))
        (hS : ∀ j ∉ S,
          (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone g).rayMatrix) *ᵥ x) j = 0) :
        x = ∑ j ∈ S,
          (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone g).rayMatrix) *ᵥ x) j •
            vorIntCast ((vorOrbitMaxCone g).ray j) := by
      have hU : coneRealMatrix (vorOrbitMaxCone g).rayMatrix *ᵥ
          (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone g).rayMatrix) *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec, ← coneRealMatrix_mul,
          mul_toroidalDualMatrix (isUnimodular_vorOrbitMaxCone g).1, coneRealMatrix_one,
          Matrix.one_mulVec]
      conv_lhs => rw [← hU]
      ext i
      rw [Finset.sum_apply]
      have hterm (j : Fin 3) :
          ((coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone g).rayMatrix) *ᵥ x) j •
            vorIntCast ((vorOrbitMaxCone g).ray j)) i =
            ((vorOrbitMaxCone g).rayMatrix i j : ℝ) *
              (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone g).rayMatrix) *ᵥ x) j := by
        simp [vorIntCast, ToroidalMaximalCone.ray_apply, mul_comm]
      simp_rw [hterm]
      change ∑ j : Fin 3, ((vorOrbitMaxCone g).rayMatrix i j : ℝ) *
          (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone g).rayMatrix) *ᵥ x) j = _
      exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
        rw [hS j hj, mul_zero]).symm
    have hx_c : x = ∑ j ∈ A, c j • vorIntCast ((vorOrbitMaxCone 1).ray j) := hdecomp 1 A hxA'.2
    have hx_d : x = ∑ k ∈ B, d k • vorIntCast ((vorOrbitMaxCone γ).ray k) := hdecomp γ B hxB'.2
    have hAx : vorA2Func x = ∑ j ∈ A, c j := by
      conv_lhs => rw [hx_c]
      simp [map_sum, hA2_1]
    have hBx : ∑ k ∈ B, d k ≤ vorA2Func x := by
      conv_rhs => rw [hx_d]
      rw [map_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      nlinarith [hxB'.1 k, (vorA2Func_orbitRay γ k).2.1]
    have hlin_ray : ∀ (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (j : Fin 3),
        vorSym2CongrLin g₁ (vorIntCast ((vorOrbitMaxCone g₂).ray j)) =
          vorIntCast ((vorOrbitMaxCone (g₁ * g₂)).ray j) := fun g₁ g₂ j ↦ by
      change coneRealMatrix (vorSym2CongrMat g₁.1) *ᵥ vorIntCast ((vorOrbitMaxCone g₂).ray j) = _
      rw [vorIntCast_ray_eq, vorIntCast_ray_eq, Matrix.mulVec_mulVec, ← coneRealMatrix_mul]
      congr 2
      simp only [vorOrbitMaxCone, Units.val_mul,
        (vorSym2CongrMat_hom_and_det g₁.1 g₂.1).2.1, Matrix.mul_assoc]
    have hAy : vorA2Func (vorSym2CongrLin γ⁻¹ x) = ∑ k ∈ B, d k := by
      conv_lhs => rw [hx_d]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, hlin_ray, inv_mul_cancel, hA2_1, mul_one]
    have hBy : ∑ j ∈ A, c j ≤ vorA2Func (vorSym2CongrLin γ⁻¹ x) := by
      conv_rhs => rw [hx_c]
      rw [map_sum, map_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, hlin_ray, mul_one]
      nlinarith [hxA'.1 j, (vorA2Func_orbitRay γ⁻¹ j).2.1]
    have hsum_eq : ∑ k ∈ B, d k * (vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray k)) - 1) = 0 := by
      have h1 : vorA2Func x =
          ∑ k ∈ B, d k * vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray k)) := by
        conv_lhs => rw [hx_d]; simp [map_sum]
      have h2 : ∑ k ∈ B, d k = vorA2Func x := by linarith
      have h3 : ∑ k ∈ B, d k * (vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray k)) - 1) =
          (∑ k ∈ B, d k * vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray k))) - ∑ k ∈ B, d k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have hterm_zero : ∀ k ∈ B,
        d k * (vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray k)) - 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hxB'.1 k) (sub_nonneg.mpr (vorA2Func_orbitRay γ k).2.1)).mp hsum_eq
    refine (mem_vorFaceRealCone_iff 1 _ x).mpr ⟨hxA'.1, fun j hj ↦ ?_⟩
    by_cases hjA : j ∈ A
    · by_contra hcj
      have hcj_sum : c j = ∑ k ∈ B, d k *
          (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone 1).rayMatrix) *ᵥ
            vorIntCast ((vorOrbitMaxCone γ).ray k)) j := by
        change (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone 1).rayMatrix) *ᵥ x) j = _
        conv_lhs => rw [hx_d]
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mulVec_smul]
      have hex : ∃ k ∈ B, d k ≠ 0 ∧
          (coneRealMatrix (toroidalDualMatrix (vorOrbitMaxCone 1).rayMatrix) *ᵥ
            vorIntCast ((vorOrbitMaxCone γ).ray k)) j ≠ 0 := by
        by_contra hall
        push Not at hall
        have hz : c j = 0 := by
          rw [hcj_sum]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          by_cases hdk : d k = 0
          · simp [hdk]
          · simp [hall k hk hdk]
        exact hcj hz
      rcases hex with ⟨k, hkB, hdk_ne, hcoord_ne⟩
      have ha2_eq : vorA2Func (vorIntCast ((vorOrbitMaxCone γ).ray k)) = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (hterm_zero k hkB)).resolve_left hdk_ne)
      obtain ⟨i, hi⟩ := (vorA2Func_orbitRay γ k).2.2.mp ha2_eq
      rw [hi, ← hray1 i, vorDual_mulVec_ray, Pi.single_apply] at hcoord_ne
      have hij : j = i := by
        by_contra hne; exact hcoord_ne (by simp [hne])
      exact hj (Finset.mem_filter.mpr ⟨hjA, k, hkB, hij ▸ (hray1 i).trans hi.symm⟩)
    · exact hxA'.2 j hjA
  have hmap_inf := congrArg (PointedCone.map (vorSym2CongrLin γ₁).toLinearMap)
    (hred (γ₁⁻¹ * γ₂) I₁ I₂)
  have hinj : Function.Injective (vorSym2CongrLin γ₁).toLinearMap := (vorSym2CongrLin γ₁).injective
  have hmap_cap : PointedCone.map (vorSym2CongrLin γ₁).toLinearMap
      (vorFaceRealCone 1 I₁ ⊓ vorFaceRealCone (γ₁⁻¹ * γ₂) I₂) =
      PointedCone.map (vorSym2CongrLin γ₁).toLinearMap (vorFaceRealCone 1 I₁) ⊓
      PointedCone.map (vorSym2CongrLin γ₁).toLinearMap (vorFaceRealCone (γ₁⁻¹ * γ₂) I₂) :=
    Submodule.map_inf _ hinj
  rw [hmap_cap, map_vorSym2CongrLin_vorFaceRealCone, map_vorSym2CongrLin_vorFaceRealCone,
    map_vorSym2CongrLin_vorFaceRealCone, mul_one, mul_inv_cancel_left] at hmap_inf
  rw [hmap_inf]
  congr 1; ext j; simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  have heq : ∀ g, (vorOrbitMaxCone (γ₁ * g)).ray =
      fun m ↦ vorSym2CongrAddEquiv γ₁ ((vorOrbitMaxCone g).ray m) := fun g ↦ by
    ext m i
    simp [vorSym2CongrAddEquiv, ToroidalMaximalCone.ray_apply, vorOrbitMaxCone,
      (vorSym2CongrMat_hom_and_det γ₁.1 g.1).2.1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_assoc]
  have hL : (vorOrbitMaxCone γ₁).ray j = vorSym2CongrAddEquiv γ₁ ((vorOrbitMaxCone 1).ray j) := by
    simpa [mul_one] using congrFun (heq 1) j
  have hR : (vorOrbitMaxCone γ₂).ray k =
      vorSym2CongrAddEquiv γ₁ ((vorOrbitMaxCone (γ₁⁻¹ * γ₂)).ray k) := by
    simpa [mul_inv_cancel_left] using congrFun (heq (γ₁⁻¹ * γ₂)) k
  rw [hL, hR]
  exact (vorSym2CongrAddEquiv γ₁).injective.eq_iff.symm

/-- Pairwise intersection of any two Voronoi cones is a face of the first. -/
theorem vorFaceRealCone_inf_isFaceOf_left (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (I₁ I₂ : Finset (Fin 3)) :
    (vorFaceRealCone γ₁ I₁ ⊓ vorFaceRealCone γ₂ I₂).IsFaceOf (vorFaceRealCone γ₁ I₁) := by
  rw [vorFaceRealCone_inf_eq]
  exact vorFaceRealCone_isFaceOf_of_subset γ₁ (Finset.filter_subset _ I₁)

/-- Every point in every Voronoi cone represents a positive-semidefinite $2 \times 2$ matrix. -/
theorem vorSym2Mat_mem_psd_of_mem_vorFaceRealCone (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (I : Finset (Fin 3)) {x : Fin 3 → ℝ} (hx : x ∈ vorFaceRealCone γ I) :
    vorSym2Mat x ∈ ShimuraVarieties.positiveSemidefiniteCone 2 := by
  have hpsd_gen : ∀ j : Fin 3,
      vorSym2Mat (vorIntCast ((vorOrbitMaxCone γ).ray j)) ∈
        ShimuraVarieties.positiveSemidefiniteCone 2 := fun j ↦ by
    have hM : vorSym2Mat (vorIntCast ((vorOrbitMaxCone γ).ray j)) =
        (γ.1.map Int.cast) * vorSym2Mat (vorIntCast (vorPrincipalMaxCone.ray j)) *
          (γ.1.map Int.cast).transpose := by
      rw [← vorSym2Mat_mulVec_congrMat, ← coneRealMatrix_vorSym2CongrMat]
      congr 1; ext i
      simp [vorIntCast, ToroidalMaximalCone.ray_apply, vorOrbitMaxCone, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, coneRealMatrix_apply, Fin.sum_univ_three]
    rw [hM]
    change Matrix.PosSemidef _
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ (γ.1.map Int.cast)
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isSymm_vorSym2Mat _, fun u ↦ ?_⟩
    fin_cases j
    · have h0 : star u ⬝ᵥ vorSym2Mat (vorIntCast (vorPrincipalMaxCone.ray 0)) *ᵥ u = u 0 ^ 2 := by
        simp [vorSym2Mat, vorIntCast, vorPrincipalMaxCone, ToroidalMaximalCone.ray_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      change 0 ≤ star u ⬝ᵥ vorSym2Mat (vorIntCast (vorPrincipalMaxCone.ray 0)) *ᵥ u
      rw [h0]; positivity
    · have h1 : star u ⬝ᵥ vorSym2Mat (vorIntCast (vorPrincipalMaxCone.ray 1)) *ᵥ u = u 1 ^ 2 := by
        simp [vorSym2Mat, vorIntCast, vorPrincipalMaxCone, ToroidalMaximalCone.ray_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      change 0 ≤ star u ⬝ᵥ vorSym2Mat (vorIntCast (vorPrincipalMaxCone.ray 1)) *ᵥ u
      rw [h1]; positivity
    · have h2 : star u ⬝ᵥ vorSym2Mat (vorIntCast (vorPrincipalMaxCone.ray 2)) *ᵥ u =
          (u 0 - u 1) ^ 2 := by
        simp [vorSym2Mat, vorIntCast, vorPrincipalMaxCone, ToroidalMaximalCone.ray_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      change 0 ≤ star u ⬝ᵥ vorSym2Mat (vorIntCast (vorPrincipalMaxCone.ray 2)) *ᵥ u
      rw [h2]; positivity
  refine Submodule.span_induction (p := fun y _ ↦
      vorSym2Mat y ∈ ShimuraVarieties.positiveSemidefiniteCone 2)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨_, ⟨j, _, rfl⟩, rfl⟩; exact hpsd_gen j
  · have hz : vorSym2Mat (0 : Fin 3 → ℝ) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hz]; exact Matrix.PosSemidef.zero
  · rintro y z _ _ hy hz
    have hadd : vorSym2Mat (y + z) = vorSym2Mat y + vorSym2Mat z := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hadd]; exact hy.add hz
  · rintro c y _ hy
    have hsmul : vorSym2Mat (c • y) = (c : ℝ) • vorSym2Mat y := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsmul]; exact hy.smul c.2

end PrincipalVoronoiCone

/-! ### 3. Level-$N$ Unipotent Cocharacter Lattice and Dual Monoid Isomorphism -/

section LevelDualMonoid

/-- Level-$N$ Siegel unipotent cocharacter lattice embedding $N \cdot \mathrm{Sym}_2(\mathbb{Z})
\hookrightarrow \mathrm{Sym}_2(\mathbb{R})$. -/
@[expose]
def siegelLevelLatticeMap (N : ℕ) : (Fin 3 → ℤ) →+ (Fin 3 → ℝ) where
  toFun v i := (N : ℝ) * (v i : ℝ)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp only [Pi.add_apply, Int.cast_add]; ring

/-- For every neat level $N \ge 3$, `siegelLevelLatticeMap N` is an integral lattice. -/
theorem isIntegralLattice_siegelLevel (N : ℕ) (hN : 3 ≤ N) :
    IsIntegralLattice (siegelLevelLatticeMap N) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
    (Pi.basisFun ℝ (Fin 3)).unitsSMul (fun _ ↦ Units.mk0 (N : ℝ) hNpos)
  refine isIntegralLattice_of_basis (Pi.basisFun ℤ (Fin 3)) c fun j ↦ ?_
  ext i
  simp [siegelLevelLatticeMap, c, Pi.basisFun_apply, Pi.single_apply,
    Module.Basis.unitsSMul_apply]

/-- Scaling relation between level-$N$ and level-$1$ real characters. -/
theorem realCharacter_siegelLevel_eq (N : ℕ) (hN : 3 ≤ N) (m : IntegralCharacter (Fin 3 → ℤ))
    (x : Fin 3 → ℝ) :
    (isIntegralLattice_siegelLevel N hN).realCharacter m x =
      (N : ℝ)⁻¹ * (isIntegralLattice_intCast 3).realCharacter m x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : ((N : ℝ)⁻¹ : ℝ) • (isIntegralLattice_intCast 3).realCharacter m =
      (isIntegralLattice_siegelLevel N hN).realCharacter m := by
    refine (isIntegralLattice_siegelLevel N hN).eq_realCharacter fun v ↦ ?_
    have hsv : siegelLevelLatticeMap N v = (N : ℝ) • vorIntCast v := by
      ext i; simp [siegelLevelLatticeMap, vorIntCast]
    rw [LinearMap.smul_apply, smul_eq_mul, hsv, map_smul, smul_eq_mul,
      show vorIntCast v = ((Int.castAddHom ℝ).compLeft (Fin 3)) v from rfl,
      (isIntegralLattice_intCast 3).realCharacter_apply]
    field_simp [hN0]
  exact (LinearMap.congr_fun heq x).symm

/-- The level-$N$ dual semigroup of any cone coincides with its level-$1$ dual semigroup. -/
theorem dualSemigroup_siegelLevel_eq (N : ℕ) (hN : 3 ≤ N) (σ : PointedCone ℝ (Fin 3 → ℝ)) :
    dualSemigroup (isIntegralLattice_siegelLevel N hN) σ =
      dualSemigroup (isIntegralLattice_intCast 3) σ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  ext m
  simp only [mem_dualSemigroup, realCharacter_siegelLevel_eq N hN]
  exact forall_congr' fun x ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ by nlinarith [inv_pos.mpr hNpos], fun h ↦ mul_nonneg (inv_nonneg.mpr hNpos.le) h⟩

/-- Dual semigroup membership for `vorFaceRealCone γ I` is nonnegativity on the rays in $I$. -/
theorem mem_dualSemigroup_vorFaceRealCone_iff (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (I : Finset (Fin 3))
    (m : IntegralCharacter (Fin 3 → ℤ)) :
    m ∈ dualSemigroup (isIntegralLattice_siegelLevel N hN) (vorFaceRealCone γ I) ↔
      ∀ j ∈ I, 0 ≤ m ((vorOrbitMaxCone γ).ray j) := by
  rw [dualSemigroup_siegelLevel_eq N hN, mem_dualSemigroup]
  constructor
  · intro h j hj
    have hmem : vorIntCast ((vorOrbitMaxCone γ).ray j) ∈ vorFaceRealCone γ I :=
      PointedCone.subset_hull ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have h0 := h hmem
    rw [show vorIntCast _ = ((Int.castAddHom ℝ).compLeft (Fin 3)) _ from rfl,
      (isIntegralLattice_intCast 3).realCharacter_apply] at h0
    exact_mod_cast h0
  · intro h x hx
    refine Submodule.span_induction (p := fun y _ ↦
      0 ≤ (isIntegralLattice_intCast 3).realCharacter m y) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [show vorIntCast _ = ((Int.castAddHom ℝ).compLeft (Fin 3)) _ from rfl,
        (isIntegralLattice_intCast 3).realCharacter_apply]
      exact_mod_cast h j hj
    · simp
    · intro y z _ _ hy hz; rw [map_add]; exact add_nonneg hy hz
    · intro c y _ hy
      change 0 ≤ (isIntegralLattice_intCast 3).realCharacter m ((c : ℝ) • y)
      rw [map_smul, smul_eq_mul]; exact mul_nonneg c.2 hy

/-- Explicit additive monoid isomorphism $\sigma^\vee \cap \mathrm{Sym}_2(\mathbb{Z})^* \simeq_+
\mathbb{N}^3$ for every maximal Voronoi cone $\sigma = \gamma \cdot \sigma_0$. -/
@[expose]
noncomputable def vorMaxConeDualEquiv (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    dualSemigroup (isIntegralLattice_siegelLevel N hN) (vorFaceRealCone γ Finset.univ) ≃+
      (Fin 3 →₀ ℕ) where
  toFun m := Finsupp.equivFunOnFinite.symm fun j ↦ (m.1 ((vorOrbitMaxCone γ).ray j)).toNat
  invFun e :=
    ⟨{ toFun := fun v ↦ ∑ j : Fin 3,
          (e j : ℤ) * (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix *ᵥ v) j
       map_zero' := by simp
       map_add' := fun u v ↦ by
         simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib] },
      (mem_dualSemigroup_vorFaceRealCone_iff N hN γ Finset.univ _).mpr fun j _ ↦ by
        have hcol : toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix *ᵥ
            (vorOrbitMaxCone γ).ray j = Pi.single j 1 := by
          ext k
          have hmul := congrFun (congrFun
            (toroidalDualMatrix_mul (isUnimodular_vorOrbitMaxCone γ).1) k) j
          simpa [ToroidalMaximalCone.ray_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
            Matrix.one_apply, Pi.single_apply, eq_comm] using hmul
        simp [hcol, Pi.single_apply]⟩
  left_inv m := by
    apply Subtype.ext; apply AddMonoidHom.ext; intro v
    have huni := (isUnimodular_vorOrbitMaxCone γ).1
    have hnn := (mem_dualSemigroup_vorFaceRealCone_iff N hN γ Finset.univ m.1).mp m.2
    have hv : v = ∑ j : Fin 3,
        (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix *ᵥ v) j •
          (vorOrbitMaxCone γ).ray j := by
      have h1 : (vorOrbitMaxCone γ).rayMatrix *ᵥ
          (toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, mul_toroidalDualMatrix huni, Matrix.one_mulVec]
      conv_lhs => rw [← h1]
      ext i
      simp [ToroidalMaximalCone.ray_apply, Matrix.mulVec, dotProduct, mul_comm]
    conv_rhs => rw [hv]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul, smul_eq_mul,
      Finsupp.equivFunOnFinite_symm_apply_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.toNat_of_nonneg (hnn j (Finset.mem_univ j)), mul_comm]
  right_inv e := by
    ext j
    have hcol : toroidalDualMatrix (vorOrbitMaxCone γ).rayMatrix *ᵥ
        (vorOrbitMaxCone γ).ray j = Pi.single j 1 := by
      ext k
      have hmul := congrFun (congrFun
        (toroidalDualMatrix_mul (isUnimodular_vorOrbitMaxCone γ).1) k) j
      simpa [ToroidalMaximalCone.ray_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hmul
    simp [hcol, Pi.single_apply]
  map_add' m₁ m₂ := by
    ext j
    have h1 := (mem_dualSemigroup_vorFaceRealCone_iff N hN γ Finset.univ m₁.1).mp m₁.2 j
      (Finset.mem_univ j)
    have h2 := (mem_dualSemigroup_vorFaceRealCone_iff N hN γ Finset.univ m₂.1).mp m₂.2 j
      (Finset.mem_univ j)
    simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
      AddSubmonoid.coe_add, AddMonoidHom.add_apply]
    omega

/-- Evaluation lemma for `vorMaxConeDualEquiv`. -/
@[simp]
theorem vorMaxConeDualEquiv_apply_apply (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (m : dualSemigroup (isIntegralLattice_siegelLevel N hN) (vorFaceRealCone γ Finset.univ))
    (j : Fin 3) :
    vorMaxConeDualEquiv N hN γ m j = (m.1 ((vorOrbitMaxCone γ).ray j)).toNat := rfl

/-- Evaluation of the inverse `vorMaxConeDualEquiv.symm e` on rays. -/
theorem vorMaxConeDualEquiv_symm_ray (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (e : Fin 3 →₀ ℕ) (j : Fin 3) :
    ((vorMaxConeDualEquiv N hN γ).symm e).1 ((vorOrbitMaxCone γ).ray j) = (e j : ℤ) := by
  have hinv := congrArg (fun f : Fin 3 →₀ ℕ ↦ f j)
    ((vorMaxConeDualEquiv N hN γ).apply_symm_apply e)
  have hnn := (mem_dualSemigroup_vorFaceRealCone_iff N hN γ Finset.univ
    ((vorMaxConeDualEquiv N hN γ).symm e).1).mp
    ((vorMaxConeDualEquiv N hN γ).symm e).2 j (Finset.mem_univ j)
  rw [vorMaxConeDualEquiv_apply_apply] at hinv
  omega

/-- Principal cone specialization $\sigma_0^\vee \cap \mathrm{Sym}_2(\mathbb{Z})^* \simeq_+
\mathbb{N}^3$. -/
@[expose]
noncomputable def vorPrincipalConeDualEquiv (N : ℕ) (hN : 3 ≤ N) :
    dualSemigroup (isIntegralLattice_siegelLevel N hN) vorPrincipalCone ≃+ (Fin 3 →₀ ℕ) :=
  vorMaxConeDualEquiv N hN 1

end LevelDualMonoid

/-! ### 4. Sharpness Counterexample Cones and Dual-Semigroup Obstructions -/

section SharpnessCones

/-- Explicit $\mathrm{GL}_2(\mathbb{Z})$ shear $\begin{pmatrix} 1 & 1 \\ 0 & 1\end{pmatrix}$
crossing the corank-$1$ Levi wall $\tau_{01} = \mathbb{R}_{\ge 0}\langle e_{11}, e_{22}\rangle$. -/
@[expose]
def vorShearGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of ![![1, 1], ![0, 1]]
  inv := Matrix.of ![![1, -1], ![0, 1]]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The shear translate `vorShearGL2 · σ₀` meets `σ₀` exactly in the corank-$1$ wall `τ₀₁`. -/
theorem vorPrincipalCone_inf_shear_eq_wall :
    vorPrincipalCone ⊓
      PointedCone.map (vorSym2CongrLin vorShearGL2).toLinearMap vorPrincipalCone =
      vorPrincipalWall := by
  rw [vorPrincipalCone_eq_face, map_vorSym2CongrLin_vorFaceRealCone, mul_one,
    vorFaceRealCone_inf_eq, vorPrincipalWall_eq_face]
  refine congrArg (vorFaceRealCone 1) ?_
  have hs0 : (vorOrbitMaxCone vorShearGL2).ray 0 = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [vorOrbitMaxCone, ToroidalMaximalCone.ray_apply, vorSym2CongrMat,
      vorPrincipalMaxCone, vorShearGL2]
  have hs1 : (vorOrbitMaxCone vorShearGL2).ray 1 = ![1, 1, 1] := by
    ext i; fin_cases i <;> simp [vorOrbitMaxCone, ToroidalMaximalCone.ray_apply, vorSym2CongrMat,
      vorPrincipalMaxCone, vorShearGL2]
  have hs2 : (vorOrbitMaxCone vorShearGL2).ray 2 = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [vorOrbitMaxCone, ToroidalMaximalCone.ray_apply, vorSym2CongrMat,
      vorPrincipalMaxCone, vorShearGL2]
  rcases vorPrincipalMaxCone_rays with ⟨hr0, hr1, hr2⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, vorOrbitMaxCone_one_ray]
  fin_cases j
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, hr0.trans hs0.symm⟩⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨2, hr1.trans hs2.symm⟩⟩
  · refine ⟨fun ⟨k, hk⟩ ↦ False.elim ?_, by simp⟩
    have hk1 := congrFun (hr2.symm.trans hk) 1
    fin_cases k
    · simp [hs0] at hk1
    · simp [hs1] at hk1
    · simp [hs2] at hk1

/-- Non-unimodular index-$2$ simplicial cone matrix with $\det = 2$. -/
@[expose]
def vorSingularRayMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 1, 0], ![0, 2, 0], ![0, 0, 1]]

/-- Non-unimodular index-$2$ cone $\mathbb{R}_{\ge 0}\langle (1,0,0), (1,2,0), (0,0,1)\rangle$. -/
@[expose]
noncomputable def vorSingularCone : PointedCone ℝ (Fin 3 → ℝ) :=
  PointedCone.hull ℝ {![1, 0, 0], ![1, 2, 0], ![0, 0, 1]}

/-- Non-salient cone $\mathbb{R}_{\ge 0}\langle \pm e_0, e_1, e_2\rangle$ containing the line
$\mathbb{R} e_0$. -/
@[expose]
noncomputable def vorLineCone : PointedCone ℝ (Fin 3 → ℝ) :=
  PointedCone.hull ℝ {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]}

/-- Irreducible nonzero element (atom) of an additive commutative monoid. -/
@[expose]
def IsAddAtom {M : Type*} [AddCommMonoid M] (a : M) : Prop :=
  a ≠ 0 ∧ ∀ x y : M, x + y = a → x = 0 ∨ y = 0

/-- The atoms of `Fin n →₀ ℕ` are precisely the standard unit vectors `Finsupp.single j 1`. -/
theorem isAddAtom_finsupp_iff {n : ℕ} (a : Fin n →₀ ℕ) :
    IsAddAtom a ↔ ∃ j : Fin n, a = Finsupp.single j 1 := by
  classical
  constructor
  · rintro ⟨ha0, hatom⟩
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr ha0
    have hpos : 0 < a j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hsplit : Finsupp.single j 1 + (a - Finsupp.single j 1) = a := by
      ext k
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp; omega
      · simp [hjk]
    rcases hatom _ _ hsplit with h1 | h2
    · exact False.elim ((Finsupp.single_ne_zero.mpr one_ne_zero) h1)
    · rw [h2, add_zero] at hsplit
      exact ⟨j, hsplit.symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨Finsupp.single_ne_zero.mpr one_ne_zero, fun x y hxy ↦ ?_⟩
    have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j) hxy
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hj
    have hother (k : Fin n) (hk : k ≠ j) : x k = 0 ∧ y k = 0 := by
      have h := congrArg (fun f : Fin n →₀ ℕ ↦ f k) hxy
      simp only [Finsupp.add_apply, Finsupp.single_apply] at h
      have h0 : x k + y k = 0 := by simpa [hk.symm] using h
      omega
    have hx_or : x j = 0 ∨ y j = 0 := by omega
    rcases hx_or with hx0 | hy0
    · left; ext k; by_cases hk : k = j
      · subst hk; exact hx0
      · exact (hother k hk).1
    · right; ext k; by_cases hk : k = j
      · subst hk; exact hy0
      · exact (hother k hk).2

/-- Linear integral character $(a, b, c) \mapsto a v_0 + b v_1 + c v_2$ on $\mathbb{Z}^3$. -/
@[expose]
def mkIntChar (a b c : ℤ) : IntegralCharacter (Fin 3 → ℤ) where
  toFun v := a * v 0 + b * v 1 + c * v 2
  map_zero' := by simp
  map_add' _ _ := by simp; ring

/-- Coordinate evaluation of `mkIntChar`. -/
@[simp]
theorem mkIntChar_apply (a b c : ℤ) (v : Fin 3 → ℤ) :
    mkIntChar a b c v = a * v 0 + b * v 1 + c * v 2 := rfl

/-- Exact dual-semigroup characterization of the index-$2$ singular cone `vorSingularCone`. -/
theorem mem_dualSemigroup_vorSingularCone_iff (m : IntegralCharacter (Fin 3 → ℤ)) :
    m ∈ dualSemigroup (isIntegralLattice_intCast 3) vorSingularCone ↔
      0 ≤ m ![1, 0, 0] ∧ 0 ≤ m ![1, 0, 0] + 2 * m ![0, 1, 0] ∧ 0 ≤ m ![0, 0, 1] := by
  have hreal (v : Fin 3 → ℤ) :
      (isIntegralLattice_intCast 3).realCharacter m (vorIntCast v) = (m v : ℝ) :=
    (isIntegralLattice_intCast 3).realCharacter_apply m v
  have h120 : (![1, 2, 0] : Fin 3 → ℝ) = vorIntCast ![1, 2, 0] := by
    ext i; fin_cases i <;> simp
  have h100 : (![1, 0, 0] : Fin 3 → ℝ) = vorIntCast ![1, 0, 0] := by
    ext i; fin_cases i <;> simp
  have h001 : (![0, 0, 1] : Fin 3 → ℝ) = vorIntCast ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  have hm120 : m ![1, 2, 0] = m ![1, 0, 0] + 2 * m ![0, 1, 0] := by
    have hv : (![1, 2, 0] : Fin 3 → ℤ) = ![1, 0, 0] + (2 : ℤ) • ![0, 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [hv, map_add, map_zsmul, smul_eq_mul]
  rw [mem_dualSemigroup]
  constructor
  · intro h
    have g0 := h (PointedCone.subset_hull (by simp : (![1, 0, 0] : Fin 3 → ℝ) ∈ _))
    have g1 := h (PointedCone.subset_hull (by simp : (![1, 2, 0] : Fin 3 → ℝ) ∈ _))
    have g2 := h (PointedCone.subset_hull (by simp : (![0, 0, 1] : Fin 3 → ℝ) ∈ _))
    rw [h100, hreal] at g0
    rw [h120, hreal, hm120] at g1
    rw [h001, hreal] at g2
    exact ⟨by exact_mod_cast g0, by exact_mod_cast g1, by exact_mod_cast g2⟩
  · rintro ⟨h0, h1, h2⟩ x hx
    refine Submodule.span_induction (p := fun y _ ↦
      0 ≤ (isIntegralLattice_intCast 3).realCharacter m y) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl)
      · rw [h100, hreal]; exact_mod_cast h0
      · rw [h120, hreal, hm120]; exact_mod_cast h1
      · rw [h001, hreal]; exact_mod_cast h2
    · simp
    · intro y z _ _ hy hz; rw [map_add]; exact add_nonneg hy hz
    · intro c y _ hy
      change 0 ≤ (isIntegralLattice_intCast 3).realCharacter m ((c : ℝ) • y)
      rw [map_smul, smul_eq_mul]; exact mul_nonneg c.2 hy

/-- Exact dual-semigroup and non-salience obstructions for `vorLineCone`. -/
theorem vorLineCone_not_salient_and_not_free :
    ¬ (vorLineCone : ConvexCone ℝ (Fin 3 → ℝ)).Salient ∧
      IsEmpty (dualSemigroup (isIntegralLattice_intCast 3) vorLineCone ≃+ (Fin 3 →₀ ℕ)) := by
  refine ⟨fun hsal ↦
    hsal (![1, 0, 0] : Fin 3 → ℝ)
      (PointedCone.subset_hull (by simp : (![1, 0, 0] : Fin 3 → ℝ) ∈ _))
      (fun h ↦ by simpa using congrFun h 0)
      (by
        have hneg : - (![1, 0, 0] : Fin 3 → ℝ) = ![-1, 0, 0] := by ext i; fin_cases i <;> simp
        rw [hneg]; exact PointedCone.subset_hull (by simp)), ⟨fun e ↦ ?_⟩⟩
  have hmem_line (m : IntegralCharacter (Fin 3 → ℤ)) :
      m ∈ dualSemigroup (isIntegralLattice_intCast 3) vorLineCone ↔
        m ![1, 0, 0] = 0 ∧ 0 ≤ m ![0, 1, 0] ∧ 0 ≤ m ![0, 0, 1] := by
    have hreal (v : Fin 3 → ℤ) :
        (isIntegralLattice_intCast 3).realCharacter m (vorIntCast v) = (m v : ℝ) :=
      (isIntegralLattice_intCast 3).realCharacter_apply m v
    have hv0 : (![1, 0, 0] : Fin 3 → ℝ) = vorIntCast ![1, 0, 0] := by ext i; fin_cases i <;> simp
    have hvn : (![-1, 0, 0] : Fin 3 → ℝ) = vorIntCast ![-1, 0, 0] := by
      ext i; fin_cases i <;> simp
    have hv1 : (![0, 1, 0] : Fin 3 → ℝ) = vorIntCast ![0, 1, 0] := by ext i; fin_cases i <;> simp
    have hv2 : (![0, 0, 1] : Fin 3 → ℝ) = vorIntCast ![0, 0, 1] := by ext i; fin_cases i <;> simp
    have hmn : m ![-1, 0, 0] = -m ![1, 0, 0] := by
      rw [show (![-1, 0, 0] : Fin 3 → ℤ) = -![1, 0, 0] from by ext i; fin_cases i <;> simp, map_neg]
    rw [mem_dualSemigroup]
    constructor
    · intro h
      have g0 := h (PointedCone.subset_hull (by simp : (![1, 0, 0] : Fin 3 → ℝ) ∈ _))
      have gn := h (PointedCone.subset_hull (by simp : (![-1, 0, 0] : Fin 3 → ℝ) ∈ _))
      have g1 := h (PointedCone.subset_hull (by simp : (![0, 1, 0] : Fin 3 → ℝ) ∈ _))
      have g2 := h (PointedCone.subset_hull (by simp : (![0, 0, 1] : Fin 3 → ℝ) ∈ _))
      rw [hv0, hreal] at g0; rw [hvn, hreal, hmn] at gn
      rw [hv1, hreal] at g1; rw [hv2, hreal] at g2
      have g0' : 0 ≤ m ![1, 0, 0] := by exact_mod_cast g0
      have gn' : 0 ≤ -m ![1, 0, 0] := by exact_mod_cast gn
      exact ⟨by omega, by exact_mod_cast g1, by exact_mod_cast g2⟩
    · rintro ⟨h0, h1, h2⟩ x hx
      refine Submodule.span_induction (p := fun y _ ↦
        0 ≤ (isIntegralLattice_intCast 3).realCharacter m y) ?_ ?_ ?_ ?_ hx
      · rintro y (rfl | rfl | rfl | rfl)
        · rw [hv0, hreal, h0]; simp
        · rw [hvn, hreal, hmn, h0]; simp
        · rw [hv1, hreal]; exact_mod_cast h1
        · rw [hv2, hreal]; exact_mod_cast h2
      · simp
      · intro y z _ _ hy hz; rw [map_add]; exact add_nonneg hy hz
      · intro c y _ hy
        change 0 ≤ (isIntegralLattice_intCast 3).realCharacter m ((c : ℝ) • y)
        rw [map_smul, smul_eq_mul]; exact mul_nonneg c.2 hy
  let toF2 : dualSemigroup (isIntegralLattice_intCast 3) vorLineCone ≃+ (Fin 2 →₀ ℕ) :=
    { toFun := fun m ↦ Finsupp.equivFunOnFinite.symm
        ![(m.1 ![0, 1, 0]).toNat, (m.1 ![0, 0, 1]).toNat]
      invFun := fun f ↦ ⟨mkIntChar 0 (f 0) (f 1), (hmem_line _).mpr (by simp)⟩
      left_inv := fun m ↦ by
        have hm := (hmem_line m.1).mp m.2
        apply Subtype.ext; apply AddMonoidHom.ext; intro v
        have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
          ext i; fin_cases i <;> simp
        conv_rhs => rw [hv]
        simp only [map_add, map_zsmul, smul_eq_mul, mkIntChar_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hm.1, Int.toNat_of_nonneg hm.2.1, Int.toNat_of_nonneg hm.2.2, zero_mul, zero_add]
        ring
      right_inv := fun f ↦ by ext i; fin_cases i <;> simp
      map_add' := fun m₁ m₂ ↦ by
        have h1 := (hmem_line m₁.1).mp m₁.2; have h2 := (hmem_line m₂.1).mp m₂.2
        ext i; fin_cases i <;> simp <;> omega }
  let e32 : (Fin 3 →₀ ℕ) ≃+ (Fin 2 →₀ ℕ) := e.symm.trans toF2
  have hmap (k : Fin 3) : ∃ j : Fin 2, e32 (Finsupp.single k 1) = Finsupp.single j 1 := by
    have ha : IsAddAtom (Finsupp.single k 1) := (isAddAtom_finsupp_iff _).mpr ⟨k, rfl⟩
    refine (isAddAtom_finsupp_iff _).mp
      ⟨fun h0 ↦ ha.1 (e32.injective (h0.trans (map_zero e32).symm)), fun x y hxy ↦ ?_⟩
    rcases ha.2 (e32.symm x) (e32.symm y) (e32.injective (by simp [map_add, hxy])) with h1 | h2
    · left; simpa using congrArg e32 h1
    · right; simpa using congrArg e32 h2
  choose idx hidx using hmap
  have hle := Fintype.card_le_of_injective idx fun i j hij ↦
    Finsupp.single_left_injective one_ne_zero (e32.injective (by rw [hidx i, hidx j, hij]))
  simp at hle

end SharpnessCones

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
