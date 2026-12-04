module

public import PaperLib.NumberTheory.Automorphic.MatrixPoisson.MatrixTraceDuality
public import PaperLib.NumberTheory.Automorphic.MatrixPoisson.SchwartzLatticeSum
public import PaperLib.NumberTheory.Automorphic.MatrixPoisson.CuspidalConstantTerm
public import PaperLib.NumberTheory.Automorphic.MatrixPoisson.ArchimedeanGammaFactor
public import PaperLib.NumberTheory.Automorphic.MatrixPoisson.SplitZetaIntegral

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Adelic Matrix Poisson Summation, Cuspidal Boundary Cancellation, and Standard Zeta Continuation

Headline synthesis of the standard matrix zeta integral method of R. Godement and H. Jacquet,
*Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics, Vol. 260, Springer, 1972,
Chapter I, §§1–2 and §§12–13 (Theorem 12.2 and Theorem 13.8):

1. **Adelic matrix self-duality, determinant product formula, and contragredient Fourier pairing**:
   `contragredientMatrixAction` and `dualContragredientAction` intertwine `diagonalMatrixAdele`,
   `tracePairingDualEquiv`, global determinant product formulas, and finite-congruence
   `modMatrixFourier` Plancherel, dual-subgroup equivariance, and subgroup Poisson summation.
2. **Cuspidal-weighted matrix theta series and singular-boundary annihilation ($n \ge 2$)**:
   Parabolic cuspidality (`IsParabolicCuspidal`) annihilates all singular matrices ($\det X = 0$)
   in `modCuspidalZetaSum`, collapsing $M_n(\mathbb{F}_p)$ onto `modGaussKernel`, while Schwartz
   theta regularizers `symmetricGaussianTheta` and `detScaledSymGaussianTwo` give residue-free
   `IsMatrixThetaPair` instances.
3. **Completed Godement--Jacquet standard zeta continuation and archimedean gamma extraction**:
   Unifies `unitaryCuspidalZeta` with `archLocalL`, `archGammaRatio`, and `hermiteShiftedZeta`
   via `extractedStandardL` and local-to-global pole cancellation `hermiteCancelledRatio`.
4. **Higher-rank ($n = 2, 3$) witnesses and $n = 1$ / non-cuspidal boundary sharpness**:
   Instantiates non-abelian $\mathrm{GL}_2(\mathbb{F}_3)$, simple $\mathrm{GL}_3(\mathbb{F}_2)$
   with Weyl non-self-dual `rankThreeTemperedParams`, and sharpness counterexamples at $n = 1$,
   non-cuspidal $n = 2$ poles, nilpotent adelic orbits, and spherical $s = 0$ poles.

## Main declarations

- `Automorphic.AdelicMatrixZeta.contragredientMatrixAction`,
  `Automorphic.AdelicMatrixZeta.dualContragredientAction`,
  `Automorphic.AdelicMatrixZeta.adelic_contragredient_det_dichotomy_and_product_formula`,
  `Automorphic.AdelicMatrixZeta.modMatrixDualSubgroup_contragredientAddSubgroup`,
  `Automorphic.AdelicMatrixZeta.modMatrixFourier_poisson_contragredient`
- `Automorphic.AdelicMatrixZeta.modCuspidalZetaSum`, `Automorphic.AdelicMatrixZeta.modGaussKernel`,
  `Automorphic.AdelicMatrixZeta.modCuspidalZetaSum_fourier_eq_gaussKernel`,
  `Automorphic.AdelicMatrixZeta.symmetricGaussianTheta`,
  `Automorphic.AdelicMatrixZeta.isMatrixThetaPair_detScaledSymGaussianTwo`
- `Automorphic.AdelicMatrixZeta.godement_jacquet_completed_zeta_continuation`,
  `Automorphic.AdelicMatrixZeta.extractedStandardL`,
  `Automorphic.AdelicMatrixZeta.archRootNumber_mul_extractedStandardL_func_eq`,
  `Automorphic.AdelicMatrixZeta.exists_hermiteCancelledRatio_holomorphic_at_point`
- `Automorphic.AdelicMatrixZeta.rank_two_self_dual_automorphic_synthesis`,
  `Automorphic.AdelicMatrixZeta.rank_three_nonselfdual_automorphic_synthesis`,
  `Automorphic.AdelicMatrixZeta.modCuspidalZetaSum_fourier_ne_gaussKernel_fin_one`,
  `Automorphic.AdelicMatrixZeta.adelic_nilpotent_orbit_and_spherical_pole_sharpness`

- R. Godement and H. Jacquet (1972), *Zeta Functions of Simple Algebras*, Springer LNM 260,
  §§1–2 and §§12–13, paired 1-to-1.
-/

@[expose] public section

open Filter MeasureTheory Matrix NumberField Set
open scoped BigOperators ComplexConjugate FourierTransform Real SchwartzMap Topology

namespace Automorphic.AdelicMatrixZeta

/-! ### 1. Adelic Matrix Self-Duality, Determinant Product Formula & Contragredient Fourier -/

/-- Two-sided primal contragredient action $(g, h) \cdot X = g X h^{-1}$ on $M_n(R)$. -/
def contragredientMatrixAction {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  g.1 * X * (h⁻¹ : GL (Fin n) R).val
/-- Definitional unfolding of `contragredientMatrixAction`. -/
theorem contragredientMatrixAction_def {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    contragredientMatrixAction g h X = g.1 * X * (h⁻¹ : GL (Fin n) R).val := rfl
/-- Identification of `contragredientMatrixAction` with nonsingular matrix inverse `h.1⁻¹`. -/
theorem contragredientMatrixAction_eq_inv {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    contragredientMatrixAction g h X = g.1 * X * h.1⁻¹ := by
  rw [contragredientMatrixAction_def, Matrix.coe_units_inv]
/-- Trivial action of $(1, 1)$ on $M_n(R)$. -/
@[scoped simp] theorem contragredientMatrixAction_one {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : contragredientMatrixAction 1 1 X = X := by
  rw [contragredientMatrixAction_def, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
/-- Zero-matrix preservation under `contragredientMatrixAction`. -/
@[scoped simp] theorem contragredientMatrixAction_zero {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) : contragredientMatrixAction g h 0 = 0 := by
  rw [contragredientMatrixAction_def, Matrix.mul_zero, Matrix.zero_mul]
/-- Additivity of `contragredientMatrixAction` in the matrix slot. -/
theorem contragredientMatrixAction_add {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (X₁ X₂ : Matrix (Fin n) (Fin n) R) :
    contragredientMatrixAction g h (X₁ + X₂) =
      contragredientMatrixAction g h X₁ + contragredientMatrixAction g h X₂ := by
  simp only [contragredientMatrixAction_def, Matrix.mul_add, Matrix.add_mul]
/-- Group-action composition law for `contragredientMatrixAction`. -/
theorem contragredientMatrixAction_mul {n : ℕ} {R : Type*} [CommRing R]
    (g₁ g₂ h₁ h₂ : GL (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    contragredientMatrixAction (g₁ * g₂) (h₁ * h₂) X =
      contragredientMatrixAction g₁ h₁ (contragredientMatrixAction g₂ h₂ X) := by
  simp only [contragredientMatrixAction_def, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
/-- Determinant scaling $\det(g X h^{-1}) = \det(g)\,\det(X)\,\det(h^{-1})$. -/
theorem det_contragredientMatrixAction {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (contragredientMatrixAction g h X).det =
      g.1.det * X.det * (h⁻¹ : GL (Fin n) R).val.det := by
  rw [contragredientMatrixAction_def, Matrix.det_mul, Matrix.det_mul]
/-- Dual contragredient action $(g, h) \star Y = h Y g^{-1}$ paired under reduced trace. -/
def dualContragredientAction {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  h.1 * Y * (g⁻¹ : GL (Fin n) R).val
/-- Definitional unfolding of `dualContragredientAction`. -/
theorem dualContragredientAction_def {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (Y : Matrix (Fin n) (Fin n) R) :
    dualContragredientAction g h Y = h.1 * Y * (g⁻¹ : GL (Fin n) R).val := rfl
/-- Identification of `dualContragredientAction` with nonsingular matrix inverse `g.1⁻¹`. -/
theorem dualContragredientAction_eq_inv {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (Y : Matrix (Fin n) (Fin n) R) :
    dualContragredientAction g h Y = h.1 * Y * g.1⁻¹ := by
  rw [dualContragredientAction_def, Matrix.coe_units_inv]
/-- Trivial action of $(1, 1)$ under `dualContragredientAction`. -/
@[scoped simp] theorem dualContragredientAction_one {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) : dualContragredientAction 1 1 Y = Y := by
  rw [dualContragredientAction_def, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
/-- Zero-matrix preservation under `dualContragredientAction`. -/
@[scoped simp] theorem dualContragredientAction_zero {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) : dualContragredientAction g h 0 = 0 := by
  rw [dualContragredientAction_def, Matrix.mul_zero, Matrix.zero_mul]
/-- Group-action composition law for `dualContragredientAction`. -/
theorem dualContragredientAction_mul {n : ℕ} {R : Type*} [CommRing R]
    (g₁ g₂ h₁ h₂ : GL (Fin n) R) (Y : Matrix (Fin n) (Fin n) R) :
    dualContragredientAction (g₁ * g₂) (h₁ * h₂) Y =
      dualContragredientAction g₁ h₁ (dualContragredientAction g₂ h₂ Y) := by
  simp only [dualContragredientAction_def, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
/-- Duality symmetry `dualContragredientAction g h Y = contragredientMatrixAction h g Y`. -/
theorem dualContragredientAction_symm {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (Y : Matrix (Fin n) (Fin n) R) :
    dualContragredientAction g h Y = contragredientMatrixAction h g Y := rfl
/-- Reduced trace pairing invariance between primal and dual contragredient actions. -/
theorem tracePairing_contragredientMatrixAction {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    tracePairing (contragredientMatrixAction g h X) (dualContragredientAction g h Y) =
      tracePairing X Y := by
  rw [contragredientMatrixAction_eq_inv, dualContragredientAction_eq_inv]
  exact tracePairing_glContragredient g h X Y
/-- Equivariance of `tracePairingDualEquiv` under two-sided contragredient actions. -/
theorem tracePairingDualEquiv_dualContragredientAction {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    tracePairingDualEquiv n R (dualContragredientAction g h Y) X =
      tracePairingDualEquiv n R Y (contragredientMatrixAction g⁻¹ h⁻¹ X) := by
  rw [tracePairingDualEquiv_apply, tracePairingDualEquiv_apply, dualContragredientAction_symm]
  have hX : X = dualContragredientAction h g (contragredientMatrixAction g⁻¹ h⁻¹ X) := by
    rw [dualContragredientAction_symm, ← contragredientMatrixAction_mul,
      mul_inv_cancel, mul_inv_cancel, contragredientMatrixAction_one]
  conv_lhs => rw [hX]
  exact tracePairing_contragredientMatrixAction h g Y (contragredientMatrixAction g⁻¹ h⁻¹ X)
/-- Principal adelic equivariance of `contragredientMatrixAction` over a number field $K$. -/
theorem diagonalMatrixAdele_contragredientMatrixAction {n : ℕ} (K : Type*) [Field K]
    [NumberField K] (g h : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    diagonalMatrixAdele n K (contragredientMatrixAction g h X) =
      contragredientMatrixAction (diagonalGLnAdele n K g) (diagonalGLnAdele n K h)
        (diagonalMatrixAdele n K X) := by
  rw [contragredientMatrixAction_def, contragredientMatrixAction_def, map_mul, map_mul,
    ← map_inv (diagonalGLnAdele n K) h, coe_diagonalGLnAdele, coe_diagonalGLnAdele]
/-- Compatibility of `diagonalMatrixAdele` with `upperParabolicMatrix`. -/
theorem diagonalMatrixAdele_upperParabolicMatrix {n : ℕ} (K : Type*) [Field K] [NumberField K]
    (r : ℕ) (B : Matrix (Fin n) (Fin n) K) :
    diagonalMatrixAdele n K (upperParabolicMatrix r B) =
      upperParabolicMatrix r (diagonalMatrixAdele n K B) := by
  ext i j
  rw [diagonalMatrixAdele_apply, upperParabolicMatrix_apply, upperParabolicMatrix_apply, map_add]
  congr 1
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  · by_cases hcond : i.1 < r ∧ r ≤ j.1
    · simp [hcond, diagonalMatrixAdele_apply]
    · simp [hcond]
/-- Compatibility of `diagonalGLnAdele` with bundled parabolic unipotents `upperParabolicGL`. -/
theorem diagonalGLnAdele_upperParabolicGL {n : ℕ} (K : Type*) [Field K] [NumberField K]
    (r : ℕ) (B : Matrix (Fin n) (Fin n) K) :
    diagonalGLnAdele n K (upperParabolicGL r B) =
      upperParabolicGL r (diagonalMatrixAdele n K B) := by
  ext i j
  rw [coe_diagonalGLnAdele, coe_upperParabolicGL, coe_upperParabolicGL,
    diagonalMatrixAdele_upperParabolicMatrix]
/-- Unimodularity $\|\det(\iota_{n, K}(u_r(B)))\|_{\mathbb{A}_K} = 1$ of adelic unipotents. -/
theorem norm_det_diagonalMatrixAdele_upperParabolicMatrix {n : ℕ} (K : Type*) [Field K]
    [NumberField K] (r : ℕ) (B : Matrix (Fin n) (Fin n) K) :
    ‖(diagonalMatrixAdele n K (upperParabolicMatrix r B)).det‖ = 1 :=
  norm_det_diagonalMatrixAdele_eq_one (det_upperParabolicMatrix r B ▸ one_ne_zero)
/-- Adelic reduced trace pairing invariance under principal global contragredient actions. -/
theorem tracePairing_diagonalMatrixAdele_contragredient {n : ℕ} (K : Type*) [Field K]
    [NumberField K] (g h : GL (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    tracePairing (diagonalMatrixAdele n K (contragredientMatrixAction g h X))
        (diagonalMatrixAdele n K (dualContragredientAction g h Y)) =
      algebraMap K (NumberField.AdeleRing (𝓞 K) K) (tracePairing X Y) := by
  rw [tracePairing_diagonalMatrixAdele, tracePairing_contragredientMatrixAction]
/-- Global-to-adelic invertibility criterion under two-sided $\mathrm{GL}_n(K)$ translation. -/
theorem isUnit_diagonalMatrixAdele_contragredient_iff {n : ℕ} (K : Type*) [Field K]
    [NumberField K] (g h : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    IsUnit (diagonalMatrixAdele n K (contragredientMatrixAction g h X)) ↔ X.det ≠ 0 := by
  rw [isUnit_diagonalMatrixAdele_iff, det_contragredientMatrixAction]
  refine ⟨fun hprod hX ↦ hprod (by rw [hX, mul_zero, zero_mul]), fun hX ↦
    mul_ne_zero (mul_ne_zero (Matrix.isUnits_det_units g).ne_zero hX)
      (Matrix.isUnits_det_units h⁻¹).ne_zero⟩
/-- Adelic determinant norm invariance under principal global contragredient translation. -/
theorem norm_det_diagonalMatrixAdele_contragredient_eq {n : ℕ} (K : Type*) [Field K]
    [NumberField K] (g h : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    ‖(diagonalMatrixAdele n K (contragredientMatrixAction g h X)).det‖ =
      ‖(diagonalMatrixAdele n K X).det‖ := by
  rcases norm_det_diagonalMatrixAdele_dichotomy (K := K) X with ⟨h0, hn0⟩ | ⟨hne, hn1⟩
  · rw [hn0, norm_det_diagonalMatrixAdele_eq_zero_of_det_eq_zero
      (by rw [det_contragredientMatrixAction, h0, mul_zero, zero_mul])]
  · rw [hn1, norm_det_diagonalMatrixAdele_eq_one
      ((isUnit_diagonalMatrixAdele_iff (contragredientMatrixAction g h X)).mp
        ((isUnit_diagonalMatrixAdele_contragredient_iff K g h X).mpr hne))]
/-- **Godement--Jacquet Adelic Contragredient Determinant Dichotomy and Product Formula**. -/
theorem adelic_contragredient_det_dichotomy_and_product_formula {n : ℕ} (K : Type*) [Field K]
    [NumberField K] (g h : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    (X.det = 0 ∧ ‖(diagonalMatrixAdele n K (contragredientMatrixAction g h X)).det‖ = 0) ∨
      (X.det ≠ 0 ∧ ‖(diagonalMatrixAdele n K (contragredientMatrixAction g h X)).det‖ = 1 ∧
        (∏ w : NumberField.InfinitePlace K, w (contragredientMatrixAction g h X).det ^ w.mult) *
          ∏ᶠ w : NumberField.FinitePlace K, w (contragredientMatrixAction g h X).det = 1) := by
  rw [norm_det_diagonalMatrixAdele_contragredient_eq]
  rcases norm_det_diagonalMatrixAdele_dichotomy (K := K) X with ⟨h0, hn0⟩ | ⟨hne, hn1⟩
  · exact Or.inl ⟨h0, hn0⟩
  · exact Or.inr ⟨hne, hn1, prod_abs_det_eq_one
      ((isUnit_diagonalMatrixAdele_iff (contragredientMatrixAction g h X)).mp
        ((isUnit_diagonalMatrixAdele_contragredient_iff K g h X).mpr hne))⟩
/-- Contragredient-transformed additive subgroup $g L h^{-1} \le M_n(\mathbb{Z}/q\mathbb{Z})$. -/
def contragredientAddSubgroup {n q : ℕ} (g h : GL (Fin n) (ZMod q))
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) :
    AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q)) where
  carrier := {X | contragredientMatrixAction g⁻¹ h⁻¹ X ∈ L}
  zero_mem' := by
    change contragredientMatrixAction g⁻¹ h⁻¹ 0 ∈ L
    rw [contragredientMatrixAction_zero]
    exact L.zero_mem
  add_mem' h₁ h₂ := by
    change contragredientMatrixAction g⁻¹ h⁻¹ (_ + _) ∈ L
    rw [contragredientMatrixAction_add]
    exact L.add_mem h₁ h₂
  neg_mem' {X} hX := by
    change contragredientMatrixAction g⁻¹ h⁻¹ (-X) ∈ L
    have hneg : contragredientMatrixAction g⁻¹ h⁻¹ (-X) =
        -contragredientMatrixAction g⁻¹ h⁻¹ X := by
      simp only [contragredientMatrixAction_def, Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg]
    exact L.neg_mem hX
/-- Membership characterization for `contragredientAddSubgroup`. -/
theorem mem_contragredientAddSubgroup_iff {n q : ℕ} (g h : GL (Fin n) (ZMod q))
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    X ∈ contragredientAddSubgroup g h L ↔ contragredientMatrixAction g⁻¹ h⁻¹ X ∈ L := Iff.rfl
/-- Trivial action of $(1, 1)$ on additive matrix subgroups. -/
theorem contragredientAddSubgroup_one {n q : ℕ}
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) : contragredientAddSubgroup 1 1 L = L := by
  ext X
  rw [mem_contragredientAddSubgroup_iff, inv_one, contragredientMatrixAction_one]
/-- Cardinality invariance of `contragredientAddSubgroup`. -/
theorem card_contragredientAddSubgroup {n q : ℕ} (g h : GL (Fin n) (ZMod q))
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q)))
    [Fintype L] [Fintype (contragredientAddSubgroup g h L)] :
    Fintype.card (contragredientAddSubgroup g h L) = Fintype.card L := by
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨contragredientMatrixAction g⁻¹ h⁻¹ x.1,
        (mem_contragredientAddSubgroup_iff g h L x.1).mp x.2⟩
      invFun := fun y ↦ ⟨contragredientMatrixAction g h y.1, by
        rw [mem_contragredientAddSubgroup_iff, ← contragredientMatrixAction_mul,
          inv_mul_cancel, inv_mul_cancel, contragredientMatrixAction_one]
        exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only
        rw [← contragredientMatrixAction_mul, mul_inv_cancel, mul_inv_cancel,
          contragredientMatrixAction_one])
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only
        rw [← contragredientMatrixAction_mul, inv_mul_cancel, inv_mul_cancel,
          contragredientMatrixAction_one]) }
/-- **Contragredient Trace-Annihilator Duality**: $(g L h^{-1})^\perp = h L^\perp g^{-1}$. -/
theorem modMatrixDualSubgroup_contragredientAddSubgroup (n q : ℕ) [NeZero q]
    (g h : GL (Fin n) (ZMod q)) (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) :
    modMatrixDualSubgroup n q (contragredientAddSubgroup g h L) =
      contragredientAddSubgroup h g (modMatrixDualSubgroup n q L) := by
  ext Y
  rw [mem_modMatrixDualSubgroup_iff_tracePairing, mem_contragredientAddSubgroup_iff,
    mem_modMatrixDualSubgroup_iff_tracePairing]
  have hY_eq : Y = dualContragredientAction g h (contragredientMatrixAction h⁻¹ g⁻¹ Y) := by
    rw [dualContragredientAction_symm, ← contragredientMatrixAction_mul,
      mul_inv_cancel, mul_inv_cancel, contragredientMatrixAction_one]
  constructor
  · intro hY X₀ hX₀
    have hmem : contragredientMatrixAction g h X₀ ∈ contragredientAddSubgroup g h L := by
      rw [mem_contragredientAddSubgroup_iff, ← contragredientMatrixAction_mul,
        inv_mul_cancel, inv_mul_cancel, contragredientMatrixAction_one]
      exact hX₀
    have hpair := hY (contragredientMatrixAction g h X₀) hmem
    rwa [hY_eq, tracePairing_contragredientMatrixAction] at hpair
  · intro hY X hX
    have hX_eq : X = contragredientMatrixAction g h (contragredientMatrixAction g⁻¹ h⁻¹ X) := by
      rw [← contragredientMatrixAction_mul, mul_inv_cancel, mul_inv_cancel,
        contragredientMatrixAction_one]
    rw [hX_eq, hY_eq, tracePairing_contragredientMatrixAction]
    exact hY (contragredientMatrixAction g⁻¹ h⁻¹ X) hX
/-- Contragredient equivariance of `modMatrixFourier`. -/
theorem modMatrixFourier_contragredientMatrixAction (n q : ℕ) [NeZero q]
    (g h : GL (Fin n) (ZMod q)) (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ)
    (Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixFourier n q (fun X ↦ Φ (contragredientMatrixAction g h X)) Y =
      modMatrixFourier n q Φ (dualContragredientAction g h Y) := by
  simp_rw [contragredientMatrixAction_eq_inv, dualContragredientAction_eq_inv]
  exact modMatrixFourier_glEquivariance n q g h Φ Y
/-- Two-sided contragredient invariance of the finite-level Plancherel inner product. -/
theorem modMatrixFourier_plancherel_contragredient (n q : ℕ) [NeZero q]
    (g h : GL (Fin n) (ZMod q)) (Φ₁ Φ₂ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) :
    (∑ Y : Matrix (Fin n) (Fin n) (ZMod q),
        modMatrixFourier n q Φ₁ (dualContragredientAction g h Y) *
          starRingEnd ℂ (modMatrixFourier n q Φ₂ (dualContragredientAction g h Y))) =
      (q : ℂ) ^ (n ^ 2) *
        ∑ X : Matrix (Fin n) (Fin n) (ZMod q), Φ₁ X * starRingEnd ℂ (Φ₂ X) := by
  simp_rw [← modMatrixFourier_contragredientMatrixAction n q g h]
  rw [modMatrixFourier_plancherel]
  congr 1
  refine Fintype.sum_equiv
    { toFun := contragredientMatrixAction g h
      invFun := contragredientMatrixAction g⁻¹ h⁻¹
      left_inv := fun X ↦ by
        rw [← contragredientMatrixAction_mul, inv_mul_cancel, inv_mul_cancel,
          contragredientMatrixAction_one]
      right_inv := fun Z ↦ by
        rw [← contragredientMatrixAction_mul, mul_inv_cancel, mul_inv_cancel,
          contragredientMatrixAction_one] } _ _ fun _ ↦ rfl
/-- Iterated Fourier inversion for contragredient-translated functions mod $q$. -/
theorem modMatrixFourier_inversion_contragredient (n q : ℕ) [NeZero q]
    (g h : GL (Fin n) (ZMod q)) (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ)
    (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixFourier n q (fun Y ↦ modMatrixFourier n q Φ (dualContragredientAction g h Y)) X =
      (q : ℂ) ^ (n ^ 2) * Φ (-contragredientMatrixAction g h X) := by
  simp_rw [← modMatrixFourier_contragredientMatrixAction n q g h]
  rw [modMatrixFourier_inversion]
  have hneg : contragredientMatrixAction g h (-X) = -contragredientMatrixAction g h X := by
    simp only [contragredientMatrixAction_def, Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg]
/-- **Contragredient Finite-Congruence Subgroup Matrix Poisson Summation**. -/
theorem modMatrixFourier_poisson_contragredient (n q : ℕ) [NeZero q]
    (g h : GL (Fin n) (ZMod q)) (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q)))
    [Fintype L] [Fintype (modMatrixDualSubgroup n q L)]
    (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) :
    (Fintype.card L : ℂ) *
        (∑ y : modMatrixDualSubgroup n q L,
          modMatrixFourier n q Φ (dualContragredientAction g h y.1)) =
      (q : ℂ) ^ (n ^ 2) * ∑ x : L, Φ (contragredientMatrixAction g h x.1) := by
  have hpois := modMatrixFourier_poisson_addSubgroup n q L
    (fun X ↦ Φ (contragredientMatrixAction g h X))
  simp_rw [modMatrixFourier_contragredientMatrixAction n q g h] at hpois
  exact hpois

/-! ### 2. Cuspidal-Weighted Matrix Theta Series & Singular-Boundary Annihilation ($n \ge 2$) -/

/-- Contragredient matrix coefficient $\widetilde{\beta}(g) = \beta(g^{-1})$. -/
def contragredientCuspidalCoeff {n : ℕ} {F : Type*} [Field F]
    (β : GL (Fin n) F → ℂ) (g : GL (Fin n) F) : ℂ := β g⁻¹
/-- Definitional unfolding of `contragredientCuspidalCoeff`. -/
theorem contragredientCuspidalCoeff_def {n : ℕ} {F : Type*} [Field F]
    (β : GL (Fin n) F → ℂ) (g : GL (Fin n) F) :
    contragredientCuspidalCoeff β g = β g⁻¹ := rfl
/-- Involution property $\widetilde{\widetilde{\beta}} = \beta$ of `contragredientCuspidalCoeff`. -/
@[scoped simp] theorem contragredientCuspidalCoeff_inv {n : ℕ} {F : Type*} [Field F]
    (β : GL (Fin n) F → ℂ) :
    contragredientCuspidalCoeff (contragredientCuspidalCoeff β) = β := by
  ext g
  rw [contragredientCuspidalCoeff_def, contragredientCuspidalCoeff_def, inv_inv]
/-- Zero-function preservation under `contragredientCuspidalCoeff`. -/
@[scoped simp] theorem contragredientCuspidalCoeff_zero {n : ℕ} {F : Type*} [Field F] :
    contragredientCuspidalCoeff (0 : GL (Fin n) F → ℂ) = 0 := rfl
/-- Parabolic cuspidality is preserved by contragredient inversion $g \mapsto g^{-1}$. -/
theorem isParabolicCuspidal_contragredientCuspidalCoeff {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {β : GL (Fin n) F → ℂ} (hβ : IsParabolicCuspidal β) :
    IsParabolicCuspidal (contragredientCuspidalCoeff β) := by
  rw [isParabolicCuspidal_iff] at hβ ⊢
  intro r hr₁ hr₂ g₁ g₂
  simp_rw [contragredientCuspidalCoeff_def]
  rw [← Equiv.sum_comp (Equiv.inv (parabolicUnipotentSubgroup n r F))]
  have hrew : ∀ u : parabolicUnipotentSubgroup n r F,
      (g₁ * ((Equiv.inv (parabolicUnipotentSubgroup n r F)) u).1 * g₂)⁻¹ =
        g₂⁻¹ * u.1 * g₁⁻¹ := fun u ↦ by
    rw [Equiv.inv_apply, Subgroup.coe_inv]
    group
  simp_rw [hrew]
  exact hβ r hr₁ hr₂ g₂⁻¹ g₁⁻¹
/-- Equivalence characterization of parabolic cuspidality under contragredient inversion. -/
theorem isParabolicCuspidal_contragredientCuspidalCoeff_iff {n : ℕ} {F : Type*} [Field F]
    [Fintype F] {β : GL (Fin n) F → ℂ} :
    IsParabolicCuspidal (contragredientCuspidalCoeff β) ↔ IsParabolicCuspidal β :=
  ⟨fun h ↦ contragredientCuspidalCoeff_inv β ▸
      isParabolicCuspidal_contragredientCuspidalCoeff h,
    isParabolicCuspidal_contragredientCuspidalCoeff⟩
/-- Finite-congruence Godement--Jacquet matrix zeta sum $Z_p(\Phi, \beta, x)$. -/
noncomputable def modCuspidalZetaSum {n p : ℕ} [Fact p.Prime]
    (Φ : Matrix (Fin n) (Fin n) (ZMod p) → ℂ) (β : GL (Fin n) (ZMod p) → ℂ)
    (x : GL (Fin n) (ZMod p)) : ℂ := ∑ g : GL (Fin n) (ZMod p), Φ g.1 * β (x * g)
/-- Definitional unfolding of `modCuspidalZetaSum`. -/
theorem modCuspidalZetaSum_def {n p : ℕ} [Fact p.Prime]
    (Φ : Matrix (Fin n) (Fin n) (ZMod p) → ℂ) (β : GL (Fin n) (ZMod p) → ℂ)
    (x : GL (Fin n) (ZMod p)) :
    modCuspidalZetaSum Φ β x = ∑ g : GL (Fin n) (ZMod p), Φ g.1 * β (x * g) := rfl
/-- Vanishing of `modCuspidalZetaSum` at the zero test function. -/
@[scoped simp] theorem modCuspidalZetaSum_zero_left {n p : ℕ} [Fact p.Prime]
    (β : GL (Fin n) (ZMod p) → ℂ) (x : GL (Fin n) (ZMod p)) :
    modCuspidalZetaSum 0 β x = 0 := by
  simp only [modCuspidalZetaSum_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
/-- Additivity of `modCuspidalZetaSum` in the matrix test function `Φ`. -/
theorem modCuspidalZetaSum_add_left {n p : ℕ} [Fact p.Prime]
    (Φ₁ Φ₂ : Matrix (Fin n) (Fin n) (ZMod p) → ℂ) (β : GL (Fin n) (ZMod p) → ℂ)
    (x : GL (Fin n) (ZMod p)) :
    modCuspidalZetaSum (Φ₁ + Φ₂) β x =
      modCuspidalZetaSum Φ₁ β x + modCuspidalZetaSum Φ₂ β x := by
  simp only [modCuspidalZetaSum_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
/-- Scalar linearity of `modCuspidalZetaSum` in the matrix test function `Φ`. -/
theorem modCuspidalZetaSum_smul_left {n p : ℕ} [Fact p.Prime] (c : ℂ)
    (Φ : Matrix (Fin n) (Fin n) (ZMod p) → ℂ) (β : GL (Fin n) (ZMod p) → ℂ)
    (x : GL (Fin n) (ZMod p)) :
    modCuspidalZetaSum (c • Φ) β x = c * modCuspidalZetaSum Φ β x := by
  simp only [modCuspidalZetaSum_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
/-- Non-abelian Godement--Jacquet matrix Gauss--Kloosterman kernel $K_{\psi_p, \beta}(g)$. -/
noncomputable def modGaussKernel {n p : ℕ} [Fact p.Prime]
    (β : GL (Fin n) (ZMod p) → ℂ) (g : GL (Fin n) (ZMod p)) : ℂ :=
  ∑ k : GL (Fin n) (ZMod p), modMatrixChar n p k.1 * β (k⁻¹ * g)
/-- Definitional unfolding of `modGaussKernel`. -/
theorem modGaussKernel_def {n p : ℕ} [Fact p.Prime]
    (β : GL (Fin n) (ZMod p) → ℂ) (g : GL (Fin n) (ZMod p)) :
    modGaussKernel β g = ∑ k : GL (Fin n) (ZMod p), modMatrixChar n p k.1 * β (k⁻¹ * g) := rfl
/-- Vanishing of `modGaussKernel` on the zero coefficient. -/
@[scoped simp] theorem modGaussKernel_zero {n p : ℕ} [Fact p.Prime] (g : GL (Fin n) (ZMod p)) :
    modGaussKernel (0 : GL (Fin n) (ZMod p) → ℂ) g = 0 := by
  simp only [modGaussKernel_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
/-- Conjugation invariance of `modGaussKernel β` for conjugation-invariant class functions `β`. -/
theorem modGaussKernel_conj_of_conj_invariant {n p : ℕ} [Fact p.Prime]
    {β : GL (Fin n) (ZMod p) → ℂ} (hconj : ∀ x g : GL (Fin n) (ZMod p), β (x * g * x⁻¹) = β g)
    (x g : GL (Fin n) (ZMod p)) :
    modGaussKernel β (x * g * x⁻¹) = modGaussKernel β g := by
  rw [modGaussKernel_def, modGaussKernel_def]
  symm
  refine Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ fun k ↦ ?_
  change modMatrixChar n p k.1 * β (k⁻¹ * g) =
    modMatrixChar n p (x * k * x⁻¹).1 * β ((x * k * x⁻¹)⁻¹ * (x * g * x⁻¹))
  have hchar : modMatrixChar n p (x * k * x⁻¹).1 = modMatrixChar n p k.1 := by
    have h1 : (x * k * x⁻¹).1 = x.1 * k.1 * (1 : GL (Fin n) (ZMod p)).1⁻¹ *
        ((1 : GL (Fin n) (ZMod p)).1 * 1 * x.1⁻¹) := by
      rw [← Matrix.coe_units_inv x]
      simp [Units.val_mul, Matrix.mul_assoc]
    rw [h1, modMatrixChar_glContragredient n p x 1 k.1 1, Matrix.mul_one]
  have hgrp : (x * k * x⁻¹)⁻¹ * (x * g * x⁻¹) = x * (k⁻¹ * g) * x⁻¹ := by group
  rw [hchar, hgrp, hconj]
/-- **Singular Trace-Character Annihilation ($n \ge 2$)**: vanishes whenever $\det X = 0$. -/
theorem sum_modMatrixChar_contragredientCuspidal_eq_zero_of_det_eq_zero
    {n p : ℕ} [Fact p.Prime] (hn : 2 ≤ n) {β : GL (Fin n) (ZMod p) → ℂ}
    (hβ : IsParabolicCuspidal β) (x : GL (Fin n) (ZMod p))
    {X : Matrix (Fin n) (Fin n) (ZMod p)} (hdet : X.det = 0) :
    ∑ h : GL (Fin n) (ZMod p),
      modMatrixChar n p (X * h.1) * contragredientCuspidalCoeff β (x * h) = 0 := by
  simp_rw [fun h : GL (Fin n) (ZMod p) ↦ modMatrixChar_mul_comm n p X h.1]
  exact sum_left_mul_eq_zero_of_det_eq_zero_of_cuspidal hn
    (isParabolicCuspidal_contragredientCuspidalCoeff hβ) (modMatrixChar n p) x hdet
/-- **Finite-Congruence Godement--Jacquet Local Functional Equation ($n \ge 2$)**. -/
theorem modCuspidalZetaSum_fourier_eq_gaussKernel {n p : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    {β : GL (Fin n) (ZMod p) → ℂ} (hβ : IsParabolicCuspidal β)
    (Φ : Matrix (Fin n) (Fin n) (ZMod p) → ℂ) (x : GL (Fin n) (ZMod p)) :
    modCuspidalZetaSum (modMatrixFourier n p Φ) (contragredientCuspidalCoeff β) x =
      ∑ g : GL (Fin n) (ZMod p), Φ g.1 * modGaussKernel β (g * x⁻¹) := by
  rw [modCuspidalZetaSum_def]
  simp_rw [modMatrixFourier_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ X : Matrix (Fin n) (Fin n) (ZMod p),
      (∑ h : GL (Fin n) (ZMod p),
          Φ X * modMatrixChar n p (X * h.1) * contragredientCuspidalCoeff β (x * h)) =
        Φ X * ∑ h : GL (Fin n) (ZMod p),
          modMatrixChar n p (X * h.1) * contragredientCuspidalCoeff β (x * h) := fun X ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun X : Matrix (Fin n) (Fin n) (ZMod p) ↦ X.det = 0)]
  have hsing : (∑ X ∈ Finset.univ.filter
        (fun X : Matrix (Fin n) (Fin n) (ZMod p) ↦ X.det = 0),
        Φ X * ∑ h : GL (Fin n) (ZMod p),
          modMatrixChar n p (X * h.1) * contragredientCuspidalCoeff β (x * h)) = 0 :=
    Finset.sum_eq_zero fun X hX ↦ by
      rw [sum_modMatrixChar_contragredientCuspidal_eq_zero_of_det_eq_zero hn hβ x
        (Finset.mem_filter.mp hX).2, mul_zero]
  rw [hsing, zero_add]
  have hbij : (∑ X ∈ Finset.univ.filter
        (fun X : Matrix (Fin n) (Fin n) (ZMod p) ↦ ¬X.det = 0),
        Φ X * ∑ h : GL (Fin n) (ZMod p),
          modMatrixChar n p (X * h.1) * contragredientCuspidalCoeff β (x * h)) =
      ∑ g : GL (Fin n) (ZMod p),
        Φ g.1 * ∑ h : GL (Fin n) (ZMod p),
          modMatrixChar n p (g.1 * h.1) * contragredientCuspidalCoeff β (x * h) :=
    Finset.sum_bij
      (fun (X : Matrix (Fin n) (Fin n) (ZMod p)) hX ↦
        Matrix.GeneralLinearGroup.mkOfDetNeZero X (Finset.mem_filter.mp hX).2)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg Units.val heq)
      (fun g _ ↦ ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.det.ne_zero⟩, Units.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  rw [modGaussKernel_def]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
  simp only [Equiv.coe_mulLeft, Units.val_mul, contragredientCuspidalCoeff_def]
  congr 2
  group
/-- Fourier-dual orthogonality of singular-supported functions against cuspidal coefficients. -/
theorem modCuspidalZetaSum_fourier_eq_zero_of_singular_support {n p : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) {β : GL (Fin n) (ZMod p) → ℂ} (hβ : IsParabolicCuspidal β)
    {Φ : Matrix (Fin n) (Fin n) (ZMod p) → ℂ}
    (hΦ : ∀ g : GL (Fin n) (ZMod p), Φ g.1 = 0) (x : GL (Fin n) (ZMod p)) :
    modCuspidalZetaSum (modMatrixFourier n p Φ) (contragredientCuspidalCoeff β) x = 0 := by
  rw [modCuspidalZetaSum_fourier_eq_gaussKernel hn hβ Φ x]
  exact Finset.sum_eq_zero fun g _ ↦ by rw [hΦ g, zero_mul]

private lemma continuousOn_oneDimGaussianTheta :
    ContinuousOn (fun t : ℝ ↦ ∑' m : ℤ, gaussianSchwartz (t * (m : ℝ))) (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  let δ : ℝ := t₀ / 2
  have hδ_pos : 0 < δ := half_pos ht₀_pos
  have hcont_Ici : ContinuousOn (fun t : ℝ ↦ ∑' m : ℤ, gaussianSchwartz (t * (m : ℝ)))
      (Set.Ici δ) := by
    refine continuousOn_tsum
      (fun m ↦ (gaussianSchwartz.continuous.comp
        (continuous_id.mul continuous_const)).continuousOn)
      (summable_norm_schwartz_add_mul_int gaussianSchwartz 0 hδ_pos) fun m t ht ↦ ?_
    have ht_ge : δ ≤ t := ht
    have htsq : δ ^ 2 * (m : ℝ) ^ 2 ≤ t ^ 2 * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le ht_ge 2) (sq_nonneg _)
    rw [zero_add, gaussianSchwartz_apply, gaussianSchwartz_apply]
    have hnorm : ∀ u : ℝ, ‖Complex.exp (-Real.pi * (u : ℂ) ^ 2)‖ =
        Real.exp (-Real.pi * u ^ 2) := fun u ↦ by
      have hrew : -Real.pi * (u : ℂ) ^ 2 = ((-Real.pi * u ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hrew, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm (t * (m : ℝ)), hnorm (δ * (m : ℝ))]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  exact (hcont_Ici.continuousAt (Ici_mem_nhds (half_lt_self ht₀_pos))).continuousWithinAt
/-- Continuity of `matrixGaussianTheta n` throughout $(0, \infty)$. -/
theorem continuousOn_matrixGaussianTheta (n : ℕ) :
    ContinuousOn (matrixGaussianTheta n) (Set.Ioi 0) := by
  refine ((continuousOn_oneDimGaussianTheta.pow n).pow n).congr fun t ht ↦ ?_
  dsimp only [Pi.pow_apply]
  rw [matrixGaussianTheta_def]
  have hfac := tsum_tensorMatrixSchwartz_add_smul_eq_prod (matrixGaussianSchwartz n) 0 ht
  have hz1 : ∀ γ : Matrix (Fin n) (Fin n) ℤ,
      (0 : Matrix (Fin n) (Fin n) ℝ) + t • intMatrixCast γ = t • intMatrixCast γ :=
    fun _ ↦ zero_add _
  have hz2 : ∀ m : ℤ, (0 : ℝ) + t * (m : ℝ) = t * (m : ℝ) := fun _ ↦ zero_add _
  simp_rw [Matrix.zero_apply, hz1, hz2, matrixGaussianSchwartz_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hfac
  exact hfac
/-- Punctured $M_n(\mathbb{Z})$ Gaussian theta series $\Theta_n^\circ(t) = \Theta_n(t) - 1$. -/
noncomputable def puncturedGaussianTheta (n : ℕ) (t : ℝ) : ℂ := matrixGaussianTheta n t - 1
/-- Definitional unfolding of `puncturedGaussianTheta`. -/
theorem puncturedGaussianTheta_def (n : ℕ) (t : ℝ) :
    puncturedGaussianTheta n t = matrixGaussianTheta n t - 1 := rfl
/-- Identification of `puncturedGaussianTheta n` with the punctured $M_n(\mathbb{Z})$ sum. -/
theorem puncturedGaussianTheta_eq_punctured_tsum (n : ℕ) {t : ℝ} (ht : 0 < t) :
    puncturedGaussianTheta n t =
      ∑' γ : {γ : Matrix (Fin n) (Fin n) ℤ // γ ≠ 0},
        tensorMatrixSchwartz (matrixGaussianSchwartz n) (t • intMatrixCast γ.1) := by
  rw [puncturedGaussianTheta_def, matrixGaussianTheta_sub_one_eq_punctured_tsum n ht]
/-- Rapid upper decay of `puncturedGaussianTheta n` on $[1, \infty)$ with rate $\pi$. -/
theorem hasRapidUpperDecay_puncturedGaussianTheta (n : ℕ) :
    HasRapidUpperDecay (puncturedGaussianTheta n) := by
  rw [hasRapidUpperDecay_iff]
  refine ⟨((continuousOn_matrixGaussianTheta n).sub continuousOn_const).mono
      (fun _ ht ↦ zero_lt_one.trans_le ht),
    4 * 2 ^ (n ^ 2), Real.pi, by positivity, Real.pi_pos, fun t ht ↦ ?_⟩
  rw [puncturedGaussianTheta_def]
  exact norm_matrixGaussianTheta_sub_one_le_exp n ht
/-- Self-dual `IsMatrixThetaPair` of `puncturedGaussianTheta n` ($n \ge 1$) with $R_0 = 1$. -/
theorem isMatrixThetaPair_puncturedGaussianTheta {n : ℕ} (hn : 1 ≤ n) :
    IsMatrixThetaPair ((n ^ 2 : ℕ) : ℝ) 1 1
      (puncturedGaussianTheta n) (puncturedGaussianTheta n) := by
  have hn_pos : 0 < ((n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Nat.pos_of_ne_zero (Nat.ne_of_gt hn)) 2
  have hcont : ContinuousOn (puncturedGaussianTheta n) (Set.Ioi 0) :=
    (continuousOn_matrixGaussianTheta n).sub continuousOn_const
  rw [isMatrixThetaPair_iff]
  refine ⟨hn_pos, hcont, hcont, hasRapidUpperDecay_puncturedGaussianTheta n,
    hasRapidUpperDecay_puncturedGaussianTheta n, fun t ht ↦ ?_⟩
  rw [puncturedGaussianTheta_def, puncturedGaussianTheta_def, sub_add_cancel, sub_add_cancel]
  let k : ℤ := -((n : ℤ) ^ 2)
  have hexp : -(((n ^ 2 : ℕ) : ℝ) : ℂ) = (k : ℂ) := by
    push_cast [k]
    ring
  rw [hexp, Complex.cpow_intCast]
  exact matrixGaussianTheta_functional_equation n ht
/-- Symmetric dilation-regularized $M_n(\mathbb{Z})$ Gaussian Schwartz theta series. -/
noncomputable def symmetricGaussianTheta (n : ℕ) (t : ℝ) : ℂ :=
  matrixGaussianTheta n (2 * t) - (1 + (2 : ℂ) ^ (-(n ^ 2 : ℤ))) * matrixGaussianTheta n t +
    (2 : ℂ) ^ (-(n ^ 2 : ℤ)) * matrixGaussianTheta n (2⁻¹ * t)
/-- Definitional unfolding of `symmetricGaussianTheta`. -/
theorem symmetricGaussianTheta_def (n : ℕ) (t : ℝ) :
    symmetricGaussianTheta n t =
      matrixGaussianTheta n (2 * t) - (1 + (2 : ℂ) ^ (-(n ^ 2 : ℤ))) * matrixGaussianTheta n t +
        (2 : ℂ) ^ (-(n ^ 2 : ℤ)) * matrixGaussianTheta n (2⁻¹ * t) := rfl
/-- Decomposition of `symmetricGaussianTheta n` into origin-punctured Gaussian lattice sums. -/
theorem symmetricGaussianTheta_eq_punctured_comb (n : ℕ) (t : ℝ) :
    symmetricGaussianTheta n t =
      puncturedGaussianTheta n (2 * t) -
        (1 + (2 : ℂ) ^ (-(n ^ 2 : ℤ))) * puncturedGaussianTheta n t +
        (2 : ℂ) ^ (-(n ^ 2 : ℤ)) * puncturedGaussianTheta n (2⁻¹ * t) := by
  rw [symmetricGaussianTheta_def, puncturedGaussianTheta_def, puncturedGaussianTheta_def,
    puncturedGaussianTheta_def]
  ring
/-- **Boundary-Free Schwartz Theta Inversion** for `symmetricGaussianTheta n` ($t > 0$). -/
theorem symmetricGaussianTheta_inversion (n : ℕ) {t : ℝ} (ht : 0 < t) :
    symmetricGaussianTheta n t =
      (t : ℂ) ^ (-(n ^ 2 : ℤ)) * symmetricGaussianTheta n t⁻¹ := by
  rw [symmetricGaussianTheta_def, symmetricGaussianTheta_def,
    matrixGaussianTheta_functional_equation n (mul_pos two_pos ht),
    matrixGaussianTheta_functional_equation n ht,
    matrixGaussianTheta_functional_equation n (mul_pos (by norm_num) ht)]
  have hinv1 : (2 * t)⁻¹ = 2⁻¹ * t⁻¹ := by field_simp [ht.ne']
  have hinv2 : (2⁻¹ * t)⁻¹ = 2 * t⁻¹ := by field_simp [ht.ne']
  have hzpow1 : ((2 * t : ℝ) : ℂ) ^ (-(n ^ 2 : ℤ)) =
      (2 : ℂ) ^ (-(n ^ 2 : ℤ)) * (t : ℂ) ^ (-(n ^ 2 : ℤ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zpow]
  have hzpow2 : (2 : ℂ) ^ (-(n ^ 2 : ℤ)) * ((2⁻¹ * t : ℝ) : ℂ) ^ (-(n ^ 2 : ℤ)) =
      (t : ℂ) ^ (-(n ^ 2 : ℤ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, mul_zpow, ← mul_assoc,
      ← mul_zpow, mul_inv_cancel₀ two_ne_zero, _root_.one_zpow, one_mul]
  rw [hinv1, hinv2, hzpow1, ← mul_assoc ((2 : ℂ) ^ (-(n ^ 2 : ℤ))), hzpow2]
  ring

private lemma continuousOn_symmetricGaussianTheta (n : ℕ) :
    ContinuousOn (symmetricGaussianTheta n) (Set.Ioi 0) := by
  have hc1 := (continuousOn_matrixGaussianTheta n).comp
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ 2 * t) (Set.Ioi 0)) (fun _ ht ↦ mul_pos two_pos ht)
  have hc3 := (continuousOn_matrixGaussianTheta n).comp
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ 2⁻¹ * t) (Set.Ioi 0))
    (fun _ ht ↦ mul_pos (by norm_num) ht)
  exact (hc1.sub (continuousOn_const.mul (continuousOn_matrixGaussianTheta n))).add
    (continuousOn_const.mul hc3)

private lemma hasRapidUpperDecay_of_tail {f : ℝ → ℂ} {B C c : ℝ}
    (hcont : ContinuousOn f (Set.Ici 1)) (hC : 0 < C) (hc : 0 < c)
    (htail : ∀ t : ℝ, B < t → ‖f t‖ ≤ C * Real.exp (-c * t)) :
    HasRapidUpperDecay f := by
  have hcpt : IsCompact (Set.Icc (1 : ℝ) B) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn (hcont.mono Set.Icc_subset_Ici_self)
  let K₁ : ℝ := (|M₀| + 1) * Real.exp (c * |B|)
  rw [hasRapidUpperDecay_iff]
  refine ⟨hcont, K₁ + C, c, by positivity, hc, fun t ht ↦ ?_⟩
  by_cases htB : t ≤ B
  · have hb : ‖f t‖ ≤ |M₀| + 1 := (hM₀ t ⟨ht, htB⟩).trans (by linarith [le_abs_self M₀])
    have hexp : 1 ≤ Real.exp (c * |B|) * Real.exp (-c * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hB_le : B ≤ |B| := le_abs_self B
      nlinarith
    have h1 : ‖f t‖ ≤ K₁ * Real.exp (-c * t) := by
      calc ‖f t‖ ≤ |M₀| + 1 := hb
        _ ≤ (|M₀| + 1) * (Real.exp (c * |B|) * Real.exp (-c * t)) :=
            le_mul_of_one_le_right (by positivity) hexp
        _ = K₁ * Real.exp (-c * t) := by ring
    have h2 : 0 ≤ C * Real.exp (-c * t) := by positivity
    linarith [add_mul K₁ C (Real.exp (-c * t))]
  · have hb := htail t (not_le.mp htB)
    have h1 : 0 ≤ K₁ * Real.exp (-c * t) := by positivity
    linarith [add_mul K₁ C (Real.exp (-c * t))]

private lemma norm_sym_comb_le (n : ℕ) {u E : ℝ} (hE : 0 ≤ E)
    (hb1 : ‖puncturedGaussianTheta n (2 * u)‖ ≤ (4 * 2 ^ (n ^ 2) : ℝ) * E)
    (hb2 : ‖puncturedGaussianTheta n u‖ ≤ (4 * 2 ^ (n ^ 2) : ℝ) * E)
    (hb3 : ‖puncturedGaussianTheta n (2⁻¹ * u)‖ ≤ (4 * 2 ^ (n ^ 2) : ℝ) * E) :
    ‖symmetricGaussianTheta n u‖ ≤ 4 * (4 * 2 ^ (n ^ 2) : ℝ) * E := by
  rw [symmetricGaussianTheta_eq_punctured_comb]
  have hz : ‖(2 : ℂ) ^ (-(n ^ 2 : ℤ))‖ ≤ 1 := by
    rw [norm_zpow, Complex.norm_ofNat, _root_.zpow_neg]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_pow₀ (by norm_num : 1 ≤ 2))
  have hm : ‖(1 + (2 : ℂ) ^ (-(n ^ 2 : ℤ)))‖ ≤ 2 := by
    have h1 := norm_add_le (1 : ℂ) ((2 : ℂ) ^ (-(n ^ 2 : ℤ)))
    rw [norm_one] at h1
    linarith
  have h12 := norm_sub_le (puncturedGaussianTheta n (2 * u))
    ((1 + (2 : ℂ) ^ (-(n ^ 2 : ℤ))) * puncturedGaussianTheta n u)
  have h123 := norm_add_le
    (puncturedGaussianTheta n (2 * u) -
      (1 + (2 : ℂ) ^ (-(n ^ 2 : ℤ))) * puncturedGaussianTheta n u)
    ((2 : ℂ) ^ (-(n ^ 2 : ℤ)) * puncturedGaussianTheta n (2⁻¹ * u))
  rw [norm_mul] at h12
  rw [norm_mul] at h123
  have hp2 := mul_le_mul hm hb2 (norm_nonneg _) zero_le_two
  have hp3 := mul_le_mul hz hb3 (norm_nonneg _) zero_le_one
  have hE' : 0 ≤ (4 * 2 ^ (n ^ 2) : ℝ) * E := mul_nonneg (by positivity) hE
  linarith
/-- Rapid upper decay of `symmetricGaussianTheta n` on $[1, \infty)$ with rate $\pi / 2$. -/
theorem hasRapidUpperDecay_symmetricGaussianTheta (n : ℕ) :
    HasRapidUpperDecay (symmetricGaussianTheta n) := by
  refine hasRapidUpperDecay_of_tail (B := 2) (C := 4 * (4 * 2 ^ (n ^ 2) : ℝ)) (c := Real.pi / 2)
    ((continuousOn_symmetricGaussianTheta n).mono (fun _ ht ↦ zero_lt_one.trans_le ht))
    (by positivity) (half_pos Real.pi_pos) fun t ht ↦ norm_sym_comb_le n (Real.exp_pos _).le
      ?_ ?_ ?_
  · rw [puncturedGaussianTheta_def]
    exact (norm_matrixGaussianTheta_sub_one_le_exp n (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by positivity))
  · rw [puncturedGaussianTheta_def]
    exact (norm_matrixGaussianTheta_sub_one_le_exp n (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by positivity))
  · rw [puncturedGaussianTheta_def]
    exact (norm_matrixGaussianTheta_sub_one_le_exp n (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
/-- Residue-free `IsMatrixThetaPair` of `symmetricGaussianTheta n` ($n \ge 1$). -/
theorem isMatrixThetaPair_symmetricGaussianTheta {n : ℕ} (hn : 1 ≤ n) :
    IsMatrixThetaPair ((n ^ 2 : ℕ) : ℝ) 0 0
      (symmetricGaussianTheta n) (symmetricGaussianTheta n) := by
  have hn_pos : 0 < ((n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Nat.pos_of_ne_zero (Nat.ne_of_gt hn)) 2
  rw [isMatrixThetaPair_iff]
  refine ⟨hn_pos, continuousOn_symmetricGaussianTheta n, continuousOn_symmetricGaussianTheta n,
    hasRapidUpperDecay_symmetricGaussianTheta n, hasRapidUpperDecay_symmetricGaussianTheta n,
    fun t ht ↦ ?_⟩
  rw [add_zero, add_zero]
  let k : ℤ := -((n : ℤ) ^ 2)
  have hexp : -(((n ^ 2 : ℕ) : ℝ) : ℂ) = (k : ℂ) := by
    push_cast [k]
    ring
  rw [hexp, Complex.cpow_intCast]
  exact symmetricGaussianTheta_inversion n ht

private lemma sqrt_cpow_neg_two_eq {t : ℝ} (ht : 0 < t) :
    ((Real.sqrt t : ℝ) : ℂ) ^ (-(((2 : ℕ) : ℤ) ^ 2)) = (t : ℂ) ^ (-(2 : ℂ)) := by
  have hexp : (-(((2 : ℕ) : ℤ) ^ 2) : ℤ) = (-4 : ℤ) := by norm_num
  rw [hexp, _root_.zpow_neg, _root_.zpow_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  have hsq4 : (Real.sqrt t) ^ 4 = t ^ 2 := by
    calc (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 := by ring
      _ = t ^ 2 := by rw [Real.sq_sqrt ht.le]
  have hcpow : (t : ℂ) ^ (-(2 : ℂ)) = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [show -(2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow ht.le, Real.rpow_neg ht.le, Real.rpow_two]
  rw [hsq4, hcpow]
/-- Determinant-scaled punctured $M_2(\mathbb{Z})$ Gaussian theta series $\Theta_2(\sqrt{t}) - 1$.
-/
noncomputable def detScaledPuncturedGaussianTwo (t : ℝ) : ℂ :=
  puncturedGaussianTheta 2 (Real.sqrt t)
/-- Definitional unfolding of `detScaledPuncturedGaussianTwo`. -/
theorem detScaledPuncturedGaussianTwo_def (t : ℝ) :
    detScaledPuncturedGaussianTwo t = puncturedGaussianTheta 2 (Real.sqrt t) := rfl
/-- Weight-$2$ `IsMatrixThetaPair` of `detScaledPuncturedGaussianTwo` with residues $(1, 1)$. -/
theorem isMatrixThetaPair_detScaledPuncturedGaussianTwo :
    IsMatrixThetaPair ((2 : ℕ) : ℝ) 1 1
      detScaledPuncturedGaussianTwo detScaledPuncturedGaussianTwo := by
  have hcont : ContinuousOn detScaledPuncturedGaussianTwo (Set.Ioi 0) :=
    ((continuousOn_matrixGaussianTheta 2).sub continuousOn_const).comp
      Real.continuous_sqrt.continuousOn (fun _ ht ↦ Real.sqrt_pos.mpr ht)
  have hdecay : HasRapidUpperDecay detScaledPuncturedGaussianTwo := by
    rw [hasRapidUpperDecay_iff]
    refine ⟨hcont.mono (fun _ ht ↦ zero_lt_one.trans_le ht),
      (4 * 2 ^ (2 ^ 2) : ℝ), Real.pi, by positivity, Real.pi_pos, fun t ht ↦ ?_⟩
    rw [detScaledPuncturedGaussianTwo_def, puncturedGaussianTheta_def]
    have hb := norm_matrixGaussianTheta_sub_one_le_exp_sq 2 (Real.one_le_sqrt.mpr ht)
    rwa [Real.sq_sqrt (zero_le_one.trans ht)] at hb
  rw [isMatrixThetaPair_iff]
  refine ⟨by norm_num, hcont, hcont, hdecay, hdecay, fun t ht ↦ ?_⟩
  rw [detScaledPuncturedGaussianTwo_def, detScaledPuncturedGaussianTwo_def,
    puncturedGaussianTheta_def, puncturedGaussianTheta_def, sub_add_cancel, sub_add_cancel,
    Real.sqrt_inv, matrixGaussianTheta_functional_equation 2 (Real.sqrt_pos.mpr ht)]
  congr 1
  rw [show -(((2 : ℕ) : ℝ) : ℂ) = -(2 : ℂ) by norm_num]
  exact sqrt_cpow_neg_two_eq ht
/-- Determinant-scaled regularized $M_2(\mathbb{Z})$ Gaussian Schwartz theta series. -/
noncomputable def detScaledSymGaussianTwo (t : ℝ) : ℂ := symmetricGaussianTheta 2 (Real.sqrt t)
/-- Definitional unfolding of `detScaledSymGaussianTwo`. -/
theorem detScaledSymGaussianTwo_def (t : ℝ) :
    detScaledSymGaussianTwo t = symmetricGaussianTheta 2 (Real.sqrt t) := rfl
/-- Weight-$2$ boundary-free theta inversion for `detScaledSymGaussianTwo`. -/
theorem detScaledSymGaussianTwo_inversion {t : ℝ} (ht : 0 < t) :
    detScaledSymGaussianTwo t = (t : ℂ) ^ (-(2 : ℂ)) * detScaledSymGaussianTwo t⁻¹ := by
  rw [detScaledSymGaussianTwo_def, detScaledSymGaussianTwo_def, Real.sqrt_inv,
    symmetricGaussianTheta_inversion 2 (Real.sqrt_pos.mpr ht), sqrt_cpow_neg_two_eq ht]
/-- Cuspidal ($R_0 = R_\infty = 0$) weight-$2$ `IsMatrixThetaPair` of `detScaledSymGaussianTwo`. -/
theorem isMatrixThetaPair_detScaledSymGaussianTwo :
    IsMatrixThetaPair ((2 : ℕ) : ℝ) 0 0 detScaledSymGaussianTwo detScaledSymGaussianTwo := by
  have hcont : ContinuousOn detScaledSymGaussianTwo (Set.Ioi 0) :=
    (continuousOn_symmetricGaussianTheta 2).comp Real.continuous_sqrt.continuousOn
      (fun _ ht ↦ Real.sqrt_pos.mpr ht)
  have hdecay : HasRapidUpperDecay detScaledSymGaussianTwo := by
    refine hasRapidUpperDecay_of_tail (B := 4) (C := 4 * (4 * 2 ^ (2 ^ 2) : ℝ)) (c := Real.pi / 4)
      (hcont.mono (fun _ ht ↦ zero_lt_one.trans_le ht)) (by positivity) (by positivity)
      fun t ht ↦ ?_
    have ht_nn : 0 ≤ t := by linarith
    have hsq_ge2 : 2 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
    rw [detScaledSymGaussianTwo_def]
    refine norm_sym_comb_le 2 (Real.exp_pos _).le ?_ ?_ ?_
    · rw [puncturedGaussianTheta_def]
      refine (norm_matrixGaussianTheta_sub_one_le_exp_sq 2 (by linarith)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : (2 * Real.sqrt t) ^ 2 = 4 * t := by
        calc (2 * Real.sqrt t) ^ 2 = 4 * (Real.sqrt t) ^ 2 := by ring
          _ = 4 * t := by rw [Real.sq_sqrt ht_nn]
      nlinarith [Real.pi_pos]
    · rw [puncturedGaussianTheta_def]
      refine (norm_matrixGaussianTheta_sub_one_le_exp_sq 2 (by linarith)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [Real.sq_sqrt ht_nn]
      nlinarith [Real.pi_pos]
    · rw [puncturedGaussianTheta_def]
      refine (norm_matrixGaussianTheta_sub_one_le_exp_sq 2 (by linarith)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : (2⁻¹ * Real.sqrt t) ^ 2 = t / 4 := by
        calc (2⁻¹ * Real.sqrt t) ^ 2 = 4⁻¹ * (Real.sqrt t) ^ 2 := by ring
          _ = t / 4 := by
            rw [Real.sq_sqrt ht_nn]
            ring
      nlinarith [Real.pi_pos]
  rw [isMatrixThetaPair_iff]
  refine ⟨by norm_num, hcont, hcont, hdecay, hdecay, fun t ht ↦ ?_⟩
  simpa using detScaledSymGaussianTwo_inversion ht
/-- Global entireness of the unitary zeta integral attached to `detScaledSymGaussianTwo`. -/
theorem differentiable_unitaryCuspidalZeta_detScaledSymGaussianTwo :
    Differentiable ℂ (unitaryCuspidalZeta 2 detScaledSymGaussianTwo detScaledSymGaussianTwo) :=
  differentiable_unitaryCuspidalZeta isMatrixThetaPair_detScaledSymGaussianTwo
/-- Self-dual $s \leftrightarrow 1 - s$ functional equation for `detScaledSymGaussianTwo`. -/
theorem unitaryCuspidalZeta_detScaledSymGaussianTwo_func_eq (s : ℂ) :
    unitaryCuspidalZeta 2 detScaledSymGaussianTwo detScaledSymGaussianTwo (1 - s) =
      unitaryCuspidalZeta 2 detScaledSymGaussianTwo detScaledSymGaussianTwo s :=
  unitaryCuspidalZeta_func_eq 2 detScaledSymGaussianTwo detScaledSymGaussianTwo s
/-- Origin-free $M_2(\mathbb{Z}) \setminus \{0\}$ Poisson summation for `hermiteOddMatrixSchwartz`.
-/
theorem hermiteOddMatrixSchwartz_origin_free_poisson {t : ℝ} (ht : 0 < t) :
    tensorMatrixSchwartz hermiteOddMatrixSchwartz 0 = 0 ∧
      tensorMatrixSchwartz (tensorMatrixFourier hermiteOddMatrixSchwartz) 0 = 0 ∧
      matrixTheta hermiteOddMatrixSchwartz t =
        (∑' γ : {γ : Matrix (Fin 2) (Fin 2) ℤ // γ ≠ 0},
          tensorMatrixSchwartz hermiteOddMatrixSchwartz (t • intMatrixCast γ.1)) ∧
      (∑' γ : {γ : Matrix (Fin 2) (Fin 2) ℤ // γ ≠ 0},
          tensorMatrixSchwartz hermiteOddMatrixSchwartz (t • intMatrixCast γ.1)) =
        (t : ℂ) ^ (-4 : ℤ) * ∑' γ : {γ : Matrix (Fin 2) (Fin 2) ℤ // γ ≠ 0},
          tensorMatrixSchwartz (tensorMatrixFourier hermiteOddMatrixSchwartz)
            (t⁻¹ • intMatrixCast γ.1) := by
  refine ⟨tensorMatrixSchwartz_hermiteOddMatrixSchwartz_zero,
    tensorMatrixSchwartz_fourier_hermiteOddMatrixSchwartz_zero, ?_,
    punctured_poisson_hermiteOddMatrixSchwartz ht⟩
  rw [matrixTheta_def]
  symm
  let s : Set (Matrix (Fin 2) (Fin 2) ℤ) := {γ | γ ≠ 0}
  change (∑' γ : ↑s, tensorMatrixSchwartz hermiteOddMatrixSchwartz (t • intMatrixCast γ.1)) = _
  rw [tsum_subtype s
    (fun γ ↦ tensorMatrixSchwartz hermiteOddMatrixSchwartz (t • intMatrixCast γ))]
  refine tsum_congr fun γ ↦ ?_
  by_cases hγ : γ = 0
  · subst hγ
    simp [s, Set.indicator, intMatrixCast_zero, smul_zero,
      tensorMatrixSchwartz_hermiteOddMatrixSchwartz_zero]
  · simp [s, Set.indicator, hγ]

/-! ### 3. Completed Godement--Jacquet Standard Zeta Continuation & Gamma Extraction -/

/-- **Godement--Jacquet Completed Standard Zeta Continuation and Unitary Functional Equation**
(LNM 260, Theorem 12.2 & Theorem 13.8). -/
theorem godement_jacquet_completed_zeta_continuation {n : ℕ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair (n : ℝ) 0 0 Θ Θdual) :
    Differentiable ℂ (unitaryCuspidalZeta n Θ Θdual) ∧
      Differentiable ℂ (unitaryCuspidalZeta n Θdual Θ) ∧
      (∀ σ₁ σ₂ : ℝ, ∃ B > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
        ‖unitaryCuspidalZeta n Θ Θdual s‖ ≤ B) ∧
      (∀ s : ℂ, ((n : ℝ) + 1) / 2 < s.re →
        unitaryCuspidalZeta n Θ Θdual s = mellin Θ (s + ((n : ℂ) - 1) / 2)) ∧
      (∀ s : ℂ, unitaryCuspidalZeta n Θ Θdual s = unitaryCuspidalZeta n Θdual Θ (1 - s)) :=
  ⟨differentiable_unitaryCuspidalZeta h,
    differentiable_unitaryCuspidalZeta h.symm,
    fun σ₁ σ₂ ↦ exists_norm_unitaryCuspidalZeta_le_of_strip h σ₁ σ₂,
    fun _ hs ↦ unitaryCuspidalZeta_eq_mellin h hs,
    fun s ↦ (unitaryCuspidalZeta_func_eq n Θdual Θ s).symm⟩
/-- Archimedean-extracted standard $L$-quotient $Z_{\mathrm{unit}}(s) / L_\infty(s, \mu, \delta)$.
-/
noncomputable def extractedStandardL (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ)
    (Θ Θdual : ℝ → ℂ) (s : ℂ) : ℂ := unitaryCuspidalZeta n Θ Θdual s / archLocalL n μ δ s
/-- Definitional unfolding of `extractedStandardL`. -/
theorem extractedStandardL_def (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ)
    (Θ Θdual : ℝ → ℂ) (s : ℂ) :
    extractedStandardL n μ δ Θ Θdual s =
      unitaryCuspidalZeta n Θ Θdual s / archLocalL n μ δ s := rfl
/-- Product representation of `extractedStandardL` via reciprocal `archGammaR` factors. -/
theorem extractedStandardL_eq_mul_prod_inv_gammaR (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ)
    (Θ Θdual : ℝ → ℂ) (s : ℂ) :
    extractedStandardL n μ δ Θ Θdual s =
      unitaryCuspidalZeta n Θ Θdual s *
        ∏ j : Fin n, (archGammaR (s + μ j + (δ j : ℂ)))⁻¹ := by
  rw [extractedStandardL_def, div_eq_mul_inv, archLocalL_def, ← Finset.prod_inv_distrib]
  simp_rw [← archGammaR_eq_gammaR]
/-- **Global Entireness of `extractedStandardL`** for any cuspidal matrix theta pair of rank $n$. -/
theorem differentiable_extractedStandardL {n : ℕ} (μ : Fin n → ℂ) (δ : Fin n → ℕ)
    {Θ Θdual : ℝ → ℂ} (h : IsMatrixThetaPair (n : ℝ) 0 0 Θ Θdual) :
    Differentiable ℂ (extractedStandardL n μ δ Θ Θdual) := by
  rw [funext (extractedStandardL_eq_mul_prod_inv_gammaR n μ δ Θ Θdual)]
  refine (differentiable_unitaryCuspidalZeta h).mul fun s ↦ ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℂ)
  | insert a u ha ih =>
      rw [show (fun w : ℂ ↦ ∏ j ∈ insert a u, (archGammaR (w + μ j + (δ j : ℂ)))⁻¹) =
          fun w : ℂ ↦ (archGammaR (w + μ a + (δ a : ℂ)))⁻¹ *
            ∏ j ∈ u, (archGammaR (w + μ j + (δ j : ℂ)))⁻¹ from funext fun _ ↦ Finset.prod_insert ha]
      exact ((differentiable_inv_archGammaR (s + μ a + (δ a : ℂ))).comp s
        ((differentiableAt_id.add_const (μ a)).add_const (δ a : ℂ))).mul ih
/-- Recovery of `unitaryCuspidalZeta` from `extractedStandardL * archLocalL` away from poles. -/
theorem extractedStandardL_mul_archLocalL {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    (Θ Θdual : ℝ → ℂ) {s : ℂ}
    (hs : ∀ (j : Fin n) (m : ℕ), s + μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ))) :
    extractedStandardL n μ δ Θ Θdual s * archLocalL n μ δ s =
      unitaryCuspidalZeta n Θ Θdual s := by
  rw [extractedStandardL_def]
  exact div_mul_cancel₀ _ (archLocalL_ne_zero_of_ne_poles hs)
/-- Right half-plane Mellin factorization `mellin Θ = extractedStandardL * archLocalL`. -/
theorem mellin_eq_extractedStandardL_mul_archLocalL {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    {Θ Θdual : ℝ → ℂ} (h : IsMatrixThetaPair (n : ℝ) 0 0 Θ Θdual) {s : ℂ}
    (hs_re : ((n : ℝ) + 1) / 2 < s.re)
    (hs_pole : ∀ (j : Fin n) (m : ℕ), s + μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ))) :
    mellin Θ (s + ((n : ℂ) - 1) / 2) =
      extractedStandardL n μ δ Θ Θdual s * archLocalL n μ δ s := by
  rw [extractedStandardL_mul_archLocalL Θ Θdual hs_pole, unitaryCuspidalZeta_eq_mellin h hs_re]
/-- Every archimedean root-number phase `archRootNumber n δ` has unit modulus. -/
theorem norm_archRootNumber_eq_one (n : ℕ) (δ : Fin n → ℕ) :
    ‖archRootNumber n δ‖ = 1 := by
  rw [archRootNumber_eq_pow_sum, norm_pow, Complex.norm_I, one_pow]
/-- Every archimedean root-number phase `archRootNumber n δ` is nonzero. -/
theorem archRootNumber_ne_zero (n : ℕ) (δ : Fin n → ℕ) : archRootNumber n δ ≠ 0 := by
  intro h0
  have h1 := norm_archRootNumber_eq_one n δ
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1
/-- **Archimedean-Quotient Functional Equation (Root-Number Form)** away from poles. -/
theorem archRootNumber_mul_extractedStandardL_func_eq {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    (Θ Θdual : ℝ → ℂ) {s : ℂ}
    (h₁ : ∀ (j : Fin n) (m : ℕ), s + μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ)))
    (h₂ : ∀ (j : Fin n) (m : ℕ), 1 - s - μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ))) :
    archRootNumber n δ * extractedStandardL n μ δ Θ Θdual s =
      archGammaRatio n μ δ s * extractedStandardL n (-μ) δ Θdual Θ (1 - s) := by
  have hL₁ : archLocalL n μ δ s ≠ 0 := archLocalL_ne_zero_of_ne_poles h₁
  have h₂' : ∀ (j : Fin n) (m : ℕ), (1 - s) + (-μ) j + (δ j : ℂ) ≠ -(2 * (m : ℂ)) := fun j m ↦ by
    have harg : (1 - s) + (-μ) j + (δ j : ℂ) = 1 - s - μ j + (δ j : ℂ) := by
      simp only [Pi.neg_apply]
      ring
    rw [harg]
    exact h₂ j m
  have hL₂ : archLocalL n (-μ) δ (1 - s) ≠ 0 := archLocalL_ne_zero_of_ne_poles h₂'
  have hgam := archGammaRatio_mul_archLocalL (n := n) (μ := μ) (δ := δ) (s := s)
    (fun j ↦ archGammaR_ne_zero (h₁ j))
  rw [extractedStandardL_def, extractedStandardL_def,
    (unitaryCuspidalZeta_func_eq n Θdual Θ s).symm]
  field_simp [hL₁, hL₂]
  linear_combination unitaryCuspidalZeta n Θdual Θ (1 - s) * hgam.symm
/-- Explicit solved form of the archimedean-quotient functional equation away from poles. -/
theorem extractedStandardL_func_eq_of_ne_poles {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    (Θ Θdual : ℝ → ℂ) {s : ℂ}
    (h₁ : ∀ (j : Fin n) (m : ℕ), s + μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ)))
    (h₂ : ∀ (j : Fin n) (m : ℕ), 1 - s - μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ))) :
    extractedStandardL n μ δ Θ Θdual s =
      (archRootNumber n δ)⁻¹ * archGammaRatio n μ δ s *
        extractedStandardL n (-μ) δ Θdual Θ (1 - s) := by
  have heq := archRootNumber_mul_extractedStandardL_func_eq Θ Θdual h₁ h₂
  calc extractedStandardL n μ δ Θ Θdual s
      = (archRootNumber n δ)⁻¹ * (archRootNumber n δ * extractedStandardL n μ δ Θ Θdual s) := by
        rw [inv_mul_cancel_left₀ (archRootNumber_ne_zero n δ)]
    _ = (archRootNumber n δ)⁻¹ * archGammaRatio n μ δ s *
          extractedStandardL n (-μ) δ Θdual Θ (1 - s) := by rw [heq, mul_assoc]
/-- Phase-free archimedean-quotient functional equation whenever $\varepsilon_\infty(\delta) = 1$.
-/
theorem extractedStandardL_func_eq_of_rootNumber_one {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ}
    (hε : archRootNumber n δ = 1) (Θ Θdual : ℝ → ℂ) {s : ℂ}
    (h₁ : ∀ (j : Fin n) (m : ℕ), s + μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ)))
    (h₂ : ∀ (j : Fin n) (m : ℕ), 1 - s - μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ))) :
    extractedStandardL n μ δ Θ Θdual s =
      archGammaRatio n μ δ s * extractedStandardL n (-μ) δ Θdual Θ (1 - s) := by
  have heq := archRootNumber_mul_extractedStandardL_func_eq Θ Θdual h₁ h₂
  rwa [hε, one_mul] at heq

private lemma ne_poles_of_tempered_re_pos {n : ℕ} {μ : Fin n → ℂ} (hμ : IsTemperedArchParam μ)
    (δ : Fin n → ℕ) {w : ℂ} (hw : 0 < w.re) (j : Fin n) (m : ℕ) :
    w + μ j + (δ j : ℂ) ≠ -(2 * (m : ℂ)) := by
  intro hm
  have hre : 0 < (w + μ j + (δ j : ℂ)).re := by
    rw [isTemperedArchParam_def] at hμ
    simp only [Complex.add_re, hμ j, add_zero, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (δ j)]
  rw [hm] at hre
  simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
    Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]
/-- Critical-strip archimedean-quotient functional equation for tempered $\mu$. -/
theorem extractedStandardL_tempered_strip_func_eq {n : ℕ} {μ : Fin n → ℂ}
    (hμ : IsTemperedArchParam μ) (δ : Fin n → ℕ) (Θ Θdual : ℝ → ℂ) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    archRootNumber n δ * extractedStandardL n μ δ Θ Θdual s =
      archGammaRatio n μ δ s * extractedStandardL n (-μ) δ Θdual Θ (1 - s) := by
  have hμ_neg : IsTemperedArchParam (-μ) := by
    rw [isTemperedArchParam_def] at hμ ⊢
    intro j
    simp only [Pi.neg_apply, Complex.neg_re, hμ j, neg_zero]
  have h1s_pos : 0 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  refine archRootNumber_mul_extractedStandardL_func_eq Θ Θdual
    (ne_poles_of_tempered_re_pos hμ δ hs₀) fun j m ↦ ?_
  have harg : 1 - s - μ j + (δ j : ℂ) = (1 - s) + (-μ) j + (δ j : ℂ) := by
    simp only [Pi.neg_apply]
    ring
  rw [harg]
  exact ne_poles_of_tempered_re_pos hμ_neg δ h1s_pos j m
/-- **Critical-Line Isometric Norm Symmetry** of `extractedStandardL` for tempered $\mu$. -/
theorem norm_extractedStandardL_criticalLine_symm {n : ℕ} {μ : Fin n → ℂ}
    (hμ : IsTemperedArchParam μ) (δ : Fin n → ℕ) (Θ Θdual : ℝ → ℂ) (t : ℝ) :
    ‖extractedStandardL n μ δ Θ Θdual ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ =
      ‖extractedStandardL n (-μ) δ Θdual Θ ((1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ := by
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ)
  have hs_re : s.re = 1 / 2 := by
    simp only [s, Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im]
    ring
  have hfe := extractedStandardL_tempered_strip_func_eq hμ δ Θ Θdual
    (s := s) (by linarith) (by linarith)
  have h1s : 1 - s = (1 / 2 : ℂ) - Complex.I * (t : ℂ) := by
    dsimp only [s]
    ring
  have hnorm := congrArg norm hfe
  rwa [norm_mul, norm_mul, norm_archRootNumber_eq_one,
    norm_archGammaRatio_criticalLine hμ δ t, one_mul, one_mul, h1s] at hnorm
/-- Finite $\mathbb{C}$-linear combinations of `hermiteShiftedZeta` divide `archLocalL` cleanly. -/
theorem sum_hermiteShiftedZeta_div_archLocalL {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    {n : ℕ} {μ : Fin n → ℂ} {δ : Fin n → ℕ} (m : ι → Fin n → ℕ) {s : ℂ}
    (hs : ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ)).re) :
    (∑ a ∈ S, c a * hermiteShiftedZeta n μ δ (m a) s) / archLocalL n μ δ s =
      ∑ a ∈ S, c a * archPolyMultiplier n μ δ (m a) s := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_div_assoc, hermiteShiftedZeta_div_archLocalL hs]
/-- Entireness of any finite $\mathbb{C}$-linear combination of `archPolyMultiplier`. -/
theorem differentiable_sum_archPolyMultiplier {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (n : ℕ) (μ : Fin n → ℂ) (δ : Fin n → ℕ) (m : ι → Fin n → ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ ∑ a ∈ S, c a * archPolyMultiplier n μ δ (m a) s) := by
  classical
  intro s
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using differentiableAt_const (0 : ℂ)
  | insert a u ha ih =>
      rw [show (fun w : ℂ ↦ ∑ b ∈ insert a u, c b * archPolyMultiplier n μ δ (m b) w) =
          fun w : ℂ ↦ c a * archPolyMultiplier n μ δ (m a) w +
            ∑ b ∈ u, c b * archPolyMultiplier n μ δ (m b) w
        from funext fun _ ↦ Finset.sum_insert ha]
      exact ((differentiable_archPolyMultiplier n μ δ (m a) s).const_mul (c a)).add ih
/-- Pole-cancelled local-to-global ratio $R_{\mathbf{m}}(s)$ via `hermiteShiftedZeta`. -/
noncomputable def hermiteCancelledRatio (n : ℕ) (μ : Fin n → ℂ) (δ m : Fin n → ℕ)
    (Θ Θdual : ℝ → ℂ) (s : ℂ) : ℂ :=
  (unitaryCuspidalZeta n Θ Θdual s / hermiteShiftedZeta n μ δ m s) * archPolyMultiplier n μ δ m s
/-- Definitional unfolding of `hermiteCancelledRatio`. -/
theorem hermiteCancelledRatio_def (n : ℕ) (μ : Fin n → ℂ) (δ m : Fin n → ℕ)
    (Θ Θdual : ℝ → ℂ) (s : ℂ) :
    hermiteCancelledRatio n μ δ m Θ Θdual s =
      (unitaryCuspidalZeta n Θ Θdual s / hermiteShiftedZeta n μ δ m s) *
        archPolyMultiplier n μ δ m s := rfl
/-- Right half-plane agreement `hermiteCancelledRatio = extractedStandardL`. -/
theorem hermiteCancelledRatio_eq_extractedStandardL {n : ℕ} {μ : Fin n → ℂ} {δ m : Fin n → ℕ}
    (Θ Θdual : ℝ → ℂ) {s : ℂ} (hs : ∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ)).re) :
    hermiteCancelledRatio n μ δ m Θ Θdual s = extractedStandardL n μ δ Θ Θdual s := by
  have hL_ne : archLocalL n μ δ s ≠ 0 := archLocalL_ne_zero_of_shifted_re_pos hs
  have hQ_ne : archPolyMultiplier n μ δ m s ≠ 0 := by
    rw [archPolyMultiplier_def]
    refine mul_ne_zero (archNormConst_ne_zero n) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    rw [archShiftPoly_def]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (fun h0 ↦ ?_)
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hre := hs j
    have hz : (s + μ j + (δ j : ℂ) + 2 * (k : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hz hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hZ : hermiteShiftedZeta n μ δ m s = archPolyMultiplier n μ δ m s * archLocalL n μ δ s :=
    (div_eq_iff hL_ne).mp (hermiteShiftedZeta_div_archLocalL hs)
  rw [hermiteCancelledRatio_def, extractedStandardL_def, hZ]
  field_simp [hL_ne, hQ_ne]
/-- **Godement--Jacquet Local-to-Global Hermite--Gaussian Pole Cancellation** (Theorem 13.8). -/
theorem exists_hermiteCancelledRatio_holomorphic_at_point {n : ℕ} (μ : Fin n → ℂ)
    (δ : Fin n → ℕ) {Θ Θdual : ℝ → ℂ} (h : IsMatrixThetaPair (n : ℝ) 0 0 Θ Θdual) (s₀ : ℂ) :
    ∃ m : Fin n → ℕ,
      (∀ j : Fin n,
        MellinConvergent
          (fun a : ℝ ↦ (a : ℂ) ^ (δ j + 2 * m j) * (Real.exp (-Real.pi * a ^ 2) : ℂ))
          (s₀ + μ j)) ∧
      hermiteShiftedZeta n μ δ m s₀ ≠ 0 ∧
      DifferentiableAt ℂ (hermiteCancelledRatio n μ δ m Θ Θdual) s₀ ∧
      ∀ s : ℂ, (∀ j : Fin n, 0 < (s + μ j + (δ j : ℂ)).re) →
        hermiteCancelledRatio n μ δ m Θ Θdual s = extractedStandardL n μ δ Θ Θdual s := by
  obtain ⟨m, hconv, hdiff_loc, hne_loc⟩ :=
    exists_hermiteShiftedZeta_holomorphic_ne_zero n μ δ s₀
  refine ⟨m, hconv, hne_loc, ?_, fun _ hs ↦ hermiteCancelledRatio_eq_extractedStandardL Θ Θdual hs⟩
  rw [funext (hermiteCancelledRatio_def n μ δ m Θ Θdual)]
  exact (((differentiable_unitaryCuspidalZeta h s₀).div hdiff_loc hne_loc).mul
    (differentiable_archPolyMultiplier n μ δ m s₀))

/-! ### 4. Concrete Higher-Rank ($n = 2, 3$) Witnesses & $n = 1$ / Non-Cuspidal Sharpness -/

/-- Self-contragredience $\widetilde{\chi}_2 = \chi_2$ of `glTwoF3CuspidalCoeff`. -/
theorem contragredientCuspidalCoeff_glTwoF3 :
    contragredientCuspidalCoeff glTwoF3CuspidalCoeff = glTwoF3CuspidalCoeff := by
  ext g
  rw [contragredientCuspidalCoeff_def, glTwoF3CuspidalCoeff_def, glTwoF3CuspidalCoeff_def,
    glTwoF3CuspidalInt_def, glTwoF3CuspidalInt_def]
  have hmul : g.1.det * (g⁻¹ : GL (Fin 2) (ZMod 3)).1.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hdet : (g⁻¹ : GL (Fin 2) (ZMod 3)).1.det = 1 ↔ g.1.det = 1 :=
    ⟨fun hinv ↦ by rwa [hinv, mul_one] at hmul, fun hg ↦ by rwa [hg, one_mul] at hmul⟩
  have hpow : (g⁻¹ : GL (Fin 2) (ZMod 3)) ^ 4 = 1 ↔ g ^ 4 = 1 := by rw [inv_pow, inv_eq_one]
  simp only [hdet, hpow]
/-- Finite-level Godement--Jacquet Fourier-Poisson collapse on $\mathrm{GL}_2(\mathbb{F}_3)$. -/
theorem modCuspidalZetaSum_fourier_glTwoF3
    (Φ : Matrix (Fin 2) (Fin 2) (ZMod 3) → ℂ) (x : GL (Fin 2) (ZMod 3)) :
    modCuspidalZetaSum (modMatrixFourier 2 3 Φ) glTwoF3CuspidalCoeff x =
      ∑ g : GL (Fin 2) (ZMod 3), Φ g.1 * modGaussKernel glTwoF3CuspidalCoeff (g * x⁻¹) := by
  conv_lhs => rw [← contragredientCuspidalCoeff_glTwoF3]
  exact modCuspidalZetaSum_fourier_eq_gaussKernel (Nat.le_refl 2)
    isParabolicCuspidal_glTwoF3CuspidalCoeff Φ x
/-- Trivial root number $\varepsilon_\infty(\delta^{\mathrm{Maass}}) = 1$ on $\mathrm{GL}_2$. -/
theorem archRootNumber_maassParity : archRootNumber 2 maassParity = 1 := by
  rw [archRootNumber_eq_pow_sum, Fin.sum_univ_two, maassParity_def]
  simp
/-- Self-dual archimedean-extracted functional equation for spherical Maass parameters. -/
theorem extractedStandardL_maass_self_dual_func_eq (r : ℝ) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    extractedStandardL 2 (maassSpectralParams r) maassParity
        cuspidalThetaTwo cuspidalThetaTwo s =
      archGammaRatio 2 (maassSpectralParams r) maassParity s *
        extractedStandardL 2 (maassSpectralParams r) maassParity
          cuspidalThetaTwo cuspidalThetaTwo (1 - s) := by
  have hfe := extractedStandardL_tempered_strip_func_eq
    (isTemperedArchParam_maassSpectralParams r) maassParity cuspidalThetaTwo cuspidalThetaTwo
    hs₀ hs₁
  rw [archRootNumber_maassParity, one_mul] at hfe
  have hpar : maassParity = maassParity ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j
    fin_cases j
    · rfl
    · rfl
  have hswapL : archLocalL 2 (-maassSpectralParams r) maassParity (1 - s) =
      archLocalL 2 (maassSpectralParams r) maassParity (1 - s) := by
    rw [neg_maassSpectralParams_eq_comp_swap r]
    conv_lhs => rw [hpar]
    exact archLocalL_comp_perm (maassSpectralParams r) maassParity (Equiv.swap 0 1) (1 - s)
  rw [hfe]
  congr 1
  rw [extractedStandardL_def, extractedStandardL_def, hswapL]
/-- Edge-line nonvanishing at $s = 1$ of `extractedStandardL` for spherical Maass parameters. -/
theorem extractedStandardL_maass_one_ne_zero (r : ℝ) :
    extractedStandardL 2 (maassSpectralParams r) maassParity
      cuspidalThetaTwo cuspidalThetaTwo 1 ≠ 0 := by
  rw [extractedStandardL_def]
  exact div_ne_zero unitaryCuspidalZeta_two_one_ne_zero
    (archLocalL_maass_ne_zero r (by norm_num))
/-- Edge-line nonvanishing at $s = 1$ of `extractedStandardL` for weight-$k$ discrete series. -/
theorem extractedStandardL_discreteSeries_one_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    extractedStandardL 2 (discreteSeriesParams k) discreteSeriesParity
      cuspidalThetaTwo cuspidalThetaTwo 1 ≠ 0 := by
  rw [extractedStandardL_def]
  refine div_ne_zero unitaryCuspidalZeta_two_one_ne_zero
    (archLocalL_discreteSeries_ne_zero k ?_)
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  simp only [Complex.one_re]
  linarith
/-- Adelic unit-determinant norm and trace pairing on $\mathbb{Q}[i] \subset M_2(\mathbb{Q})$. -/
theorem imagQuadMatrix_adelic_trace_and_det {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) :
    IsUnit (diagonalMatrixAdele 2 ℚ (imagQuadMatrix a b)) ∧
      ‖(diagonalMatrixAdele 2 ℚ (imagQuadMatrix a b)).det‖ = 1 ∧
      tracePairing (diagonalMatrixAdele 2 ℚ (imagQuadMatrix a b))
        (diagonalMatrixAdele 2 ℚ (imagQuadMatrix a (-b))) =
        algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) (2 * (a ^ 2 + b ^ 2)) := by
  refine ⟨(isUnit_diagonalMatrixAdele_iff (imagQuadMatrix a b)).mpr (det_imagQuadMatrix_ne_zero h),
    norm_det_diagonalMatrixAdele_imagQuadMatrix h, ?_⟩
  rw [tracePairing_diagonalMatrixAdele, tracePairing_imagQuadMatrix]
  congr 1
  ring
/-- **Witness 1 ($n = 2$ Self-Dual Non-Abelian Synthesis)** on $\mathrm{GL}_2(\mathbb{F}_3)$. -/
theorem rank_two_self_dual_automorphic_synthesis (r : ℝ) (t : ℝ) :
    (∃ x y : GL (Fin 2) (ZMod 3), x * y ≠ y * x) ∧
      IsParabolicCuspidal glTwoF3CuspidalCoeff ∧
      Differentiable ℂ (unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo) ∧
      (∀ s : ℂ, unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo (1 - s) =
        unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo s) ∧
      (‖archGammaRatio 2 (maassSpectralParams r) maassParity ((1 / 2 : ℂ) + Complex.I * t)‖ = 1 ∧
        unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo 1 ≠ 0 ∧
        ‖(diagonalMatrixAdele 2 ℚ (imagQuadMatrix 1 1)).det‖ = 1) :=
  ⟨exists_mul_ne_comm_gl_two_zmod_three, isParabolicCuspidal_glTwoF3CuspidalCoeff,
    differentiable_unitaryCuspidalZeta_two, unitaryCuspidalZeta_two_func_eq,
    ⟨norm_archGammaRatio_criticalLine (isTemperedArchParam_maassSpectralParams r) maassParity t,
      unitaryCuspidalZeta_two_one_ne_zero,
      norm_det_diagonalMatrixAdele_imagQuadMatrix (Or.inl one_ne_zero)⟩⟩
/-- Inversion invariance of `glThreeF2CuspidalCoeff` on simple $\mathrm{GL}_3(\mathbb{F}_2)$. -/
theorem contragredientCuspidalCoeff_glThreeF2 :
    contragredientCuspidalCoeff glThreeF2CuspidalCoeff = glThreeF2CuspidalCoeff := by
  ext g
  rw [contragredientCuspidalCoeff_def, glThreeF2CuspidalCoeff_def, glThreeF2CuspidalCoeff_def,
    glThreeF2CuspidalTwoInt_def, glThreeF2CuspidalTwoInt_def]
  have h1 : (g⁻¹ : GL (Fin 3) (ZMod 2)) = 1 ↔ g = 1 := inv_eq_one
  have hp : ∀ k : ℕ, (g⁻¹ : GL (Fin 3) (ZMod 2)) ^ k = 1 ↔ g ^ k = 1 := fun k ↦ by
    rw [inv_pow, inv_eq_one]
  simp only [h1, hp 2, hp 3, hp 4]
/-- Finite-level Godement--Jacquet Fourier-Poisson collapse on $\mathrm{GL}_3(\mathbb{F}_2)$. -/
theorem modCuspidalZetaSum_fourier_glThreeF2
    (Φ : Matrix (Fin 3) (Fin 3) (ZMod 2) → ℂ) (x : GL (Fin 3) (ZMod 2)) :
    modCuspidalZetaSum (modMatrixFourier 3 2 Φ) glThreeF2CuspidalCoeff x =
      ∑ g : GL (Fin 3) (ZMod 2), Φ g.1 * modGaussKernel glThreeF2CuspidalCoeff (g * x⁻¹) := by
  conv_lhs => rw [← contragredientCuspidalCoeff_glThreeF2]
  exact modCuspidalZetaSum_fourier_eq_gaussKernel (by decide : 2 ≤ 3)
    isParabolicCuspidal_glThreeF2CuspidalCoeff Φ x
/-- Root-number evaluation $\varepsilon_\infty(\delta^{(3)}) = i$ for `rankThreeParity`. -/
theorem archRootNumber_rankThreeParity : archRootNumber 3 rankThreeParity = Complex.I := by
  rw [archRootNumber_eq_pow_sum, Fin.sum_univ_three, rankThreeParity_def]
  simp
/-- Critical-strip archimedean-extracted contragredient functional equation at rank $3$. -/
theorem extractedStandardL_rankThree_strip_func_eq {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    Complex.I *
        extractedStandardL 3 rankThreeTemperedParams rankThreeParity
          cuspidalThetaThree cuspidalThetaThreeDual s =
      archGammaRatio 3 rankThreeTemperedParams rankThreeParity s *
        extractedStandardL 3 (-rankThreeTemperedParams) rankThreeParity
          cuspidalThetaThreeDual cuspidalThetaThree (1 - s) := by
  rw [← archRootNumber_rankThreeParity]
  exact extractedStandardL_tempered_strip_func_eq
    isTemperedArchParam_rankThreeTemperedParams rankThreeParity
    cuspidalThetaThree cuspidalThetaThreeDual hs₀ hs₁
/-- **Witness 2 ($n = 3$ Strictly Non-Self-Dual Simple Non-Abelian Synthesis)**. -/
theorem rank_three_nonselfdual_automorphic_synthesis (t : ℝ) :
    IsParabolicCuspidal glThreeF2CuspidalCoeff ∧
      Differentiable ℂ (unitaryCuspidalZeta 3 cuspidalThetaThree cuspidalThetaThreeDual) ∧
      (∀ s : ℂ,
        unitaryCuspidalZeta 3 cuspidalThetaThree cuspidalThetaThreeDual s =
          unitaryCuspidalZeta 3 cuspidalThetaThreeDual cuspidalThetaThree (1 - s)) ∧
      unitaryCuspidalZeta 3 cuspidalThetaThree cuspidalThetaThreeDual 2 ≠
        unitaryCuspidalZeta 3 cuspidalThetaThreeDual cuspidalThetaThree 2 ∧
      (∀ σ : Equiv.Perm (Fin 3), rankThreeTemperedParams ∘ σ ≠ -rankThreeTemperedParams) ∧
      ‖archGammaRatio 3 rankThreeTemperedParams rankThreeParity ((1 / 2 : ℂ) + Complex.I * t)‖ =
        1 :=
  ⟨isParabolicCuspidal_glThreeF2CuspidalCoeff, differentiable_unitaryCuspidalZeta_three,
    (godement_jacquet_completed_zeta_continuation isMatrixThetaPair_cuspidalThetaThree).2.2.2.2,
    fun heq ↦ re_unitaryCuspidalZeta_three_two_lt_dual.ne (congrArg Complex.re heq),
    rankThreeTemperedParams_comp_perm_ne_neg,
    norm_archGammaRatio_criticalLine isTemperedArchParam_rankThreeTemperedParams
      rankThreeParity t⟩
/-- **Sharpness of $n \ge 2$ in Finite-Level Fourier-Poisson Collapse** at $n = 1$. -/
theorem modCuspidalZetaSum_fourier_ne_gaussKernel_fin_one :
    IsParabolicCuspidal (fun _ : GL (Fin 1) (ZMod 3) ↦ (1 : ℂ)) ∧
      let δ₀ : Matrix (Fin 1) (Fin 1) (ZMod 3) → ℂ := fun X ↦ if X = 0 then 1 else 0
      modCuspidalZetaSum (modMatrixFourier 1 3 δ₀)
          (contragredientCuspidalCoeff (fun _ ↦ (1 : ℂ))) 1 ≠
        ∑ g : GL (Fin 1) (ZMod 3),
          δ₀ g.1 * modGaussKernel (fun _ ↦ (1 : ℂ)) (g * 1⁻¹) := by
  refine ⟨isParabolicCuspidal_fin_one _, ?_⟩
  intro δ₀
  have hF : ∀ Y : Matrix (Fin 1) (Fin 1) (ZMod 3), modMatrixFourier 1 3 δ₀ Y = 1 := fun Y ↦ by
    simp only [modMatrixFourier_def, δ₀, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, modMatrixChar_zero]
  have hlhs : modCuspidalZetaSum (modMatrixFourier 1 3 δ₀)
      (contragredientCuspidalCoeff (fun _ ↦ (1 : ℂ))) 1 = 2 := by
    rw [modCuspidalZetaSum_def]
    simp_rw [hF, contragredientCuspidalCoeff_def, one_mul]
    exact sum_gl_one_zmod_three_const_one
  have hrhs : (∑ g : GL (Fin 1) (ZMod 3),
      δ₀ g.1 * modGaussKernel (fun _ ↦ (1 : ℂ)) (g * 1⁻¹)) = 0 :=
    Finset.sum_eq_zero fun g _ ↦ by
      have hne : g.1 ≠ 0 := fun h0 ↦
        (Matrix.isUnits_det_units g).ne_zero (by rw [h0, Matrix.det_zero])
      simp only [δ₀, hne, ↓reduceIte, zero_mul]
  rw [hlhs, hrhs]
  norm_num
/-- **Sharpness of Cuspidality on $M_2(\mathbb{Z})$ Gaussian Theta Series**: poles at $s = 2, 0$. -/
theorem not_differentiableAt_meromorphicSplitZeta_detScaledPuncturedTwo :
    ¬ DifferentiableAt ℂ
        (meromorphicSplitZeta ((2 : ℕ) : ℝ) 1 1
          detScaledPuncturedGaussianTwo detScaledPuncturedGaussianTwo) 2 ∧
      ¬ DifferentiableAt ℂ
        (meromorphicSplitZeta ((2 : ℕ) : ℝ) 1 1
          detScaledPuncturedGaussianTwo detScaledPuncturedGaussianTwo) 0 :=
  ⟨by
    simpa using not_differentiableAt_meromorphicSplitZeta_kappa
      isMatrixThetaPair_detScaledPuncturedGaussianTwo one_ne_zero,
    not_differentiableAt_meromorphicSplitZeta_zero
      isMatrixThetaPair_detScaledPuncturedGaussianTwo one_ne_zero⟩
/-- Non-cuspidal $n = 2$ boundary breakdown for constant $1$ and `noncuspidalThetaTwo`. -/
theorem noncuspidal_two_both_poles_sharpness :
    ¬ IsParabolicCuspidal (fun _ : GL (Fin 2) (ZMod 3) ↦ (1 : ℂ)) ∧
      ¬ DifferentiableAt ℂ
        (meromorphicSplitZeta ((2 : ℕ) : ℝ) 1 1 noncuspidalThetaTwo noncuspidalThetaTwo) 2 ∧
      ¬ DifferentiableAt ℂ
        (meromorphicSplitZeta ((2 : ℕ) : ℝ) 1 1 noncuspidalThetaTwo noncuspidalThetaTwo) 0 :=
  ⟨not_isParabolicCuspidal_const_one (Nat.le_refl 2),
    not_differentiableAt_meromorphicSplitZeta_noncuspidalTwo_two,
    not_differentiableAt_meromorphicSplitZeta_noncuspidalTwo_zero⟩
/-- Every matrix in the contragredient orbit of `nilpotentUnitMatrix` is nonzero. -/
theorem contragredient_nilpotentUnitMatrix_ne_zero (g h : GL (Fin 2) ℚ) :
    contragredientMatrixAction g h nilpotentUnitMatrix ≠ 0 := fun h0 ↦
  nilpotentUnitMatrix_ne_zero <| by
    calc nilpotentUnitMatrix
        = contragredientMatrixAction g⁻¹ h⁻¹
            (contragredientMatrixAction g h nilpotentUnitMatrix) := by
          rw [← contragredientMatrixAction_mul, inv_mul_cancel, inv_mul_cancel,
            contragredientMatrixAction_one]
      _ = 0 := by rw [h0, contragredientMatrixAction_zero]
/-- **Singular Adelic Orbit & Unshifted Spherical Pole Sharpness** at $s = 0$. -/
theorem adelic_nilpotent_orbit_and_spherical_pole_sharpness {n : ℕ} (hn : 1 ≤ n)
    (g h : GL (Fin 2) ℚ) :
    diagonalMatrixAdele 2 ℚ (contragredientMatrixAction g h nilpotentUnitMatrix) ≠ 0 ∧
      ‖(diagonalMatrixAdele 2 ℚ (contragredientMatrixAction g h nilpotentUnitMatrix)).det‖ = 0 ∧
      ¬ DifferentiableAt ℂ (archLocalL n 0 0) 0 ∧
      ∃ m : Fin n → ℕ, DifferentiableAt ℂ (hermiteShiftedZeta n 0 0 m) 0 ∧
        hermiteShiftedZeta n 0 0 m 0 ≠ 0 := by
  refine ⟨?_, ?_, not_differentiableAt_archLocalL_zero hn, ?_⟩
  · rw [← map_zero (diagonalMatrixAdele 2 ℚ)]
    exact (diagonalMatrixAdele_injective 2 ℚ).ne (contragredient_nilpotentUnitMatrix_ne_zero g h)
  · rw [norm_det_diagonalMatrixAdele_contragredient_eq,
      norm_det_diagonalMatrixAdele_nilpotentUnitMatrix]
  · obtain ⟨m, _, hd, hne⟩ := exists_hermiteShiftedZeta_holomorphic_ne_zero n 0 0 0
    exact ⟨m, hd, hne⟩

end Automorphic.AdelicMatrixZeta
