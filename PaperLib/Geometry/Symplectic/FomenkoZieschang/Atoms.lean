module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LowDimTopology.SeifertFibration

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Atoms, Symplectic Orientation Frames, and Admissible Torus Bases

Reusable infrastructure for three-dimensional Fomenko atoms and admissible homology bases on
boundary Liouville tori of integrable Hamiltonian systems with two degrees of freedom, following
A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
Classification* (Chapman & Hall/CRC, 2004, Vol. 1, Chapters 3--4).

1. **Four-dimensional symplectic orientation frame near an elliptic atom**:
   For canonical cotangent coordinates $(p_r, p_\varphi, r, \varphi)$ with symplectic form
   $\omega = dp_r \wedge dr + dp_\varphi \wedge d\varphi$ and Liouville volume form
   $\omega \wedge \omega = -2 \, dp_r \wedge dp_\varphi \wedge dr \wedge d\varphi$, the rows of
   `PaperLib.FomenkoZieschang.atomAOrientMatrix` record $\nabla H$, the inward-pointing normal
   $N$ along decreasing secondary integral, and tangent generators $v_\lambda, v_\mu$ of a regular
   Liouville torus. We establish pairwise Euclidean orthogonality of $N$ to $\nabla H$,
   $v_\lambda$, and $v_\mu$, prove the exact determinant formula
   `det = -(1 / pr) * (pr ^ 2 + hr ^ 2 + k ^ 2 / fSq ^ 2)`, and deduce strict negativity for
   $p_r > 0$ (hence positive Liouville orientation $-2 \det > 0$).
2. **Upstairs cycle lattice and central involution quotient lattice**:
   Cycle coordinates in `Fin 2 → ℚ` model both the standard upstairs lattice
   `PaperLib.FomenkoZieschang.IsInUpstairsLattice` ($\mathbb{Z}^2$) and the index-two central
   involution quotient lattice `PaperLib.FomenkoZieschang.IsInCentralQuotientLattice` generated
   by $(1, 0)$ and $(1/2, 1/2)$. We verify that the canonical elliptic and saddle basis pairs span
   the quotient lattice over $\mathbb{Z}$ with relative orientation determinant $+1/2$ with respect
   to $((1, 0), (0, \pm 1))$.
3. **Seifert-fibered solid torus models and admissible basis gauge groups**:
   Elliptic $3$-atoms $A$ and neighborhoods of exceptional $(2, 1)$ critical circles in starred
   saddle $3$-atoms connect directly to `TauCeti.SolidTorus.fiberSetoid 0 1` and
   `TauCeti.SolidTorus.fiberSetoid 1 2`. Admissible basis transformations on elliptic atoms
   (`PaperLib.FomenkoZieschang.IsEllipticBasisGauge`) and saddle atom families
   (`PaperLib.FomenkoZieschang.IsSaddleBasisFamilyGauge`), together with the starred double-cover
   section transition `PaperLib.FomenkoZieschang.starDoubleBasisMu`, satisfy complete equivalence,
   unimodular characterization, and global section-sum preservation laws.

## Main declarations

* `PaperLib.FomenkoZieschang.atomAOrientAlpha`, `PaperLib.FomenkoZieschang.atomAOrientBeta`,
  `PaperLib.FomenkoZieschang.atomAOrientGradH`, `PaperLib.FomenkoZieschang.atomAOrientNormal`,
  `PaperLib.FomenkoZieschang.atomAOrientLambdaVec`, `PaperLib.FomenkoZieschang.atomAOrientMuVec`,
  `PaperLib.FomenkoZieschang.atomAOrientMatrix`
* `PaperLib.FomenkoZieschang.dotProduct_atomAOrientNormal_gradH`,
  `PaperLib.FomenkoZieschang.det_atomAOrientMatrix`,
  `PaperLib.FomenkoZieschang.det_atomAOrientMatrix_neg`,
  `PaperLib.FomenkoZieschang.pos_neg_two_mul_det_atomAOrientMatrix`
* `PaperLib.FomenkoZieschang.IsInUpstairsLattice`,
  `PaperLib.FomenkoZieschang.IsInCentralQuotientLattice`,
  `PaperLib.FomenkoZieschang.SpansCentralQuotientLattice`,
  `PaperLib.FomenkoZieschang.relativeBasisDet`
* `PaperLib.FomenkoZieschang.ellipticAtomFiberSetoid`,
  `PaperLib.FomenkoZieschang.starredAtomFiberSetoid`,
  `PaperLib.FomenkoZieschang.starredAtomFiberSetoid_ne_ellipticAtomFiberSetoid`
* `PaperLib.FomenkoZieschang.basisShearMatrix`,
  `PaperLib.FomenkoZieschang.IsEllipticBasisGauge`,
  `PaperLib.FomenkoZieschang.isEllipticBasisGauge_iff_exists_unimodular`,
  `PaperLib.FomenkoZieschang.IsSaddleBasisFamilyGauge`,
  `PaperLib.FomenkoZieschang.sum_row_one_eq_of_isSaddleBasisFamilyGauge`,
  `PaperLib.FomenkoZieschang.starDoubleBasisMu`
-/

public section

open Metric Set TauCeti

namespace PaperLib.FomenkoZieschang

/-! ### Four-dimensional symplectic orientation frame near an elliptic atom -/

/-- Normal-component coefficient $\alpha = (k / f^2) \cdot p_r / (p_r^2 + h_r^2)$ of the
isoenergy normal vector in canonical coordinates $(p_r, p_\varphi, r, \varphi)$. -/
noncomputable def atomAOrientAlpha (pr k fSq hr : ℝ) : ℝ :=
  (k / fSq) * (pr / (pr ^ 2 + hr ^ 2))

/-- Defining formula for `atomAOrientAlpha`. -/
theorem atomAOrientAlpha_def (pr k fSq hr : ℝ) :
    atomAOrientAlpha pr k fSq hr = (k / fSq) * (pr / (pr ^ 2 + hr ^ 2)) :=
  (rfl)

/-- Meridian-tangent slope $\beta = -h_r / p_r$ along a radial level curve in $(p_r, r)$-space. -/
noncomputable def atomAOrientBeta (pr hr : ℝ) : ℝ :=
  -(hr / pr)

/-- Defining formula for `atomAOrientBeta`. -/
theorem atomAOrientBeta_def (pr hr : ℝ) :
    atomAOrientBeta pr hr = -(hr / pr) :=
  (rfl)

/-- Gradient vector $\nabla H = (p_r, k / f^2, h_r, 0)$ of a rotationally invariant Hamiltonian in
coordinates $(p_r, p_\varphi, r, \varphi)$. -/
noncomputable def atomAOrientGradH (pr k fSq hr : ℝ) : Fin 4 → ℝ :=
  ![pr, k / fSq, hr, 0]

/-- Defining formula for `atomAOrientGradH`. -/
theorem atomAOrientGradH_def (pr k fSq hr : ℝ) :
    atomAOrientGradH pr k fSq hr = ![pr, k / fSq, hr, 0] :=
  (rfl)

@[simp, grind =]
theorem atomAOrientGradH_apply_zero (pr k fSq hr : ℝ) :
    atomAOrientGradH pr k fSq hr 0 = pr :=
  (rfl)

@[simp, grind =]
theorem atomAOrientGradH_apply_one (pr k fSq hr : ℝ) :
    atomAOrientGradH pr k fSq hr 1 = k / fSq :=
  (rfl)

@[simp, grind =]
theorem atomAOrientGradH_apply_two (pr k fSq hr : ℝ) :
    atomAOrientGradH pr k fSq hr 2 = hr :=
  (rfl)

@[simp, grind =]
theorem atomAOrientGradH_apply_three (pr k fSq hr : ℝ) :
    atomAOrientGradH pr k fSq hr 3 = 0 :=
  (rfl)

/-- Isoenergy normal vector $N = (\alpha, -1, -\alpha \beta, 0)$ orthogonal to $\nabla H$ and to
the Liouville torus tangent plane, with $dp_\varphi(N) = -1 < 0$. -/
noncomputable def atomAOrientNormal (pr k fSq hr : ℝ) : Fin 4 → ℝ :=
  ![atomAOrientAlpha pr k fSq hr, -1, -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr, 0]

/-- Defining formula for `atomAOrientNormal`. -/
theorem atomAOrientNormal_def (pr k fSq hr : ℝ) :
    atomAOrientNormal pr k fSq hr =
      ![atomAOrientAlpha pr k fSq hr, -1,
        -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr, 0] :=
  (rfl)

@[simp, grind =]
theorem atomAOrientNormal_apply_zero (pr k fSq hr : ℝ) :
    atomAOrientNormal pr k fSq hr 0 = atomAOrientAlpha pr k fSq hr :=
  (rfl)

@[simp, grind =]
theorem atomAOrientNormal_apply_one (pr k fSq hr : ℝ) :
    atomAOrientNormal pr k fSq hr 1 = -1 :=
  (rfl)

@[simp, grind =]
theorem atomAOrientNormal_apply_two (pr k fSq hr : ℝ) :
    atomAOrientNormal pr k fSq hr 2 =
      -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr :=
  (rfl)

@[simp, grind =]
theorem atomAOrientNormal_apply_three (pr k fSq hr : ℝ) :
    atomAOrientNormal pr k fSq hr 3 = 0 :=
  (rfl)

/-- Tangent vector $v_\lambda = (\beta, 0, 1, 0)$ along the radial meridian cycle of a regular
Liouville torus. -/
noncomputable def atomAOrientLambdaVec (pr hr : ℝ) : Fin 4 → ℝ :=
  ![atomAOrientBeta pr hr, 0, 1, 0]

/-- Defining formula for `atomAOrientLambdaVec`. -/
theorem atomAOrientLambdaVec_def (pr hr : ℝ) :
    atomAOrientLambdaVec pr hr = ![atomAOrientBeta pr hr, 0, 1, 0] :=
  (rfl)

@[simp, grind =]
theorem atomAOrientLambdaVec_apply_zero (pr hr : ℝ) :
    atomAOrientLambdaVec pr hr 0 = atomAOrientBeta pr hr :=
  (rfl)

@[simp, grind =]
theorem atomAOrientLambdaVec_apply_one (pr hr : ℝ) :
    atomAOrientLambdaVec pr hr 1 = 0 :=
  (rfl)

@[simp, grind =]
theorem atomAOrientLambdaVec_apply_two (pr hr : ℝ) :
    atomAOrientLambdaVec pr hr 2 = 1 :=
  (rfl)

@[simp, grind =]
theorem atomAOrientLambdaVec_apply_three (pr hr : ℝ) :
    atomAOrientLambdaVec pr hr 3 = 0 :=
  (rfl)

/-- Tangent vector $v_\mu = (0, 0, 0, 1)$ along the cyclic angle coordinate $\varphi$. -/
def atomAOrientMuVec : Fin 4 → ℝ :=
  ![0, 0, 0, 1]

/-- Defining formula for `atomAOrientMuVec`. -/
theorem atomAOrientMuVec_def : atomAOrientMuVec = ![0, 0, 0, 1] :=
  (rfl)

@[simp, grind =]
theorem atomAOrientMuVec_apply_zero : atomAOrientMuVec 0 = 0 :=
  (rfl)

@[simp, grind =]
theorem atomAOrientMuVec_apply_one : atomAOrientMuVec 1 = 0 :=
  (rfl)

@[simp, grind =]
theorem atomAOrientMuVec_apply_two : atomAOrientMuVec 2 = 0 :=
  (rfl)

@[simp, grind =]
theorem atomAOrientMuVec_apply_three : atomAOrientMuVec 3 = 1 :=
  (rfl)

/-- Four-by-four real orientation frame matrix in canonical coordinates $(p_r, p_\varphi, r,
\varphi)$ whose rows are $\nabla H$, $N$, $v_\lambda$, and $v_\mu$. -/
noncomputable def atomAOrientMatrix (pr k fSq hr : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![pr, k / fSq, hr, 0],
      ![atomAOrientAlpha pr k fSq hr, -1,
        -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr, 0],
      ![atomAOrientBeta pr hr, 0, 1, 0],
      ![0, 0, 0, 1]]

/-- Defining formula for `atomAOrientMatrix`. -/
theorem atomAOrientMatrix_def (pr k fSq hr : ℝ) :
    atomAOrientMatrix pr k fSq hr =
      Matrix.of
        ![![pr, k / fSq, hr, 0],
          ![atomAOrientAlpha pr k fSq hr, -1,
            -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr, 0],
          ![atomAOrientBeta pr hr, 0, 1, 0],
          ![0, 0, 0, 1]] :=
  (rfl)

@[simp, grind =]
theorem atomAOrientMatrix_row_zero (pr k fSq hr : ℝ) :
    atomAOrientMatrix pr k fSq hr 0 = atomAOrientGradH pr k fSq hr :=
  (rfl)

@[simp, grind =]
theorem atomAOrientMatrix_row_one (pr k fSq hr : ℝ) :
    atomAOrientMatrix pr k fSq hr 1 = atomAOrientNormal pr k fSq hr :=
  (rfl)

@[simp, grind =]
theorem atomAOrientMatrix_row_two (pr k fSq hr : ℝ) :
    atomAOrientMatrix pr k fSq hr 2 = atomAOrientLambdaVec pr hr :=
  (rfl)

@[simp, grind =]
theorem atomAOrientMatrix_row_three (pr k fSq hr : ℝ) :
    atomAOrientMatrix pr k fSq hr 3 = atomAOrientMuVec :=
  (rfl)

/-- The second coordinate of `atomAOrientNormal` is strictly negative ($-1 < 0$), confirming that
$N$ points toward decreasing $p_\varphi$. -/
theorem atomAOrientNormal_one_neg (pr k fSq hr : ℝ) :
    atomAOrientNormal pr k fSq hr 1 < 0 := by
  simp

/-- For $p_r \neq 0$, the normal vector $N$ is orthogonal to $\nabla H$ in $\mathbb{R}^4$. -/
theorem dotProduct_atomAOrientNormal_gradH {pr : ℝ} (hpr : pr ≠ 0) (k fSq hr : ℝ) :
    dotProduct (atomAOrientNormal pr k fSq hr) (atomAOrientGradH pr k fSq hr) = 0 := by
  have hsum : pr ^ 2 + hr ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hpr)
    (sq_nonneg hr))
  simp only [dotProduct, Fin.sum_univ_four, atomAOrientNormal_apply_zero,
    atomAOrientNormal_apply_one, atomAOrientNormal_apply_two, atomAOrientNormal_apply_three,
    atomAOrientGradH_apply_zero, atomAOrientGradH_apply_one, atomAOrientGradH_apply_two,
    atomAOrientGradH_apply_three, atomAOrientAlpha_def, atomAOrientBeta_def]
  field_simp
  ring

/-- The normal vector $N$ is orthogonal to the meridian tangent vector $v_\lambda$. -/
@[simp]
theorem dotProduct_atomAOrientNormal_lambdaVec (pr k fSq hr : ℝ) :
    dotProduct (atomAOrientNormal pr k fSq hr) (atomAOrientLambdaVec pr hr) = 0 := by
  simp only [dotProduct, Fin.sum_univ_four, atomAOrientNormal_apply_zero,
    atomAOrientNormal_apply_one, atomAOrientNormal_apply_two, atomAOrientNormal_apply_three,
    atomAOrientLambdaVec_apply_zero, atomAOrientLambdaVec_apply_one,
    atomAOrientLambdaVec_apply_two, atomAOrientLambdaVec_apply_three]
  ring

/-- The normal vector $N$ is orthogonal to the cyclic longitude tangent vector $v_\mu$. -/
@[simp]
theorem dotProduct_atomAOrientNormal_muVec (pr k fSq hr : ℝ) :
    dotProduct (atomAOrientNormal pr k fSq hr) atomAOrientMuVec = 0 := by
  simp [dotProduct, Fin.sum_univ_four]

/-- For $p_r \neq 0$, the meridian tangent vector $v_\lambda$ is tangent to the isoenergy
hypersurface ($\langle v_\lambda, \nabla H \rangle = 0$). -/
theorem dotProduct_atomAOrientLambdaVec_gradH {pr : ℝ} (hpr : pr ≠ 0) (k fSq hr : ℝ) :
    dotProduct (atomAOrientLambdaVec pr hr) (atomAOrientGradH pr k fSq hr) = 0 := by
  simp only [dotProduct, Fin.sum_univ_four, atomAOrientLambdaVec_apply_zero,
    atomAOrientLambdaVec_apply_one, atomAOrientLambdaVec_apply_two,
    atomAOrientLambdaVec_apply_three, atomAOrientGradH_apply_zero, atomAOrientGradH_apply_one,
    atomAOrientGradH_apply_two, atomAOrientGradH_apply_three, atomAOrientBeta_def]
  field_simp
  ring

/-- Exact determinant formula for the four-by-four symplectic orientation matrix when $p_r \neq 0$:
$\det M = -(1 / p_r) \cdot (p_r^2 + h_r^2 + k^2 / (f^2)^2)$. -/
theorem det_atomAOrientMatrix {pr : ℝ} (hpr : pr ≠ 0) (k fSq hr : ℝ) :
    (atomAOrientMatrix pr k fSq hr).det =
      -(1 / pr) * (pr ^ 2 + hr ^ 2 + k ^ 2 / fSq ^ 2) := by
  have hsum : pr ^ 2 + hr ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hpr)
    (sq_nonneg hr))
  let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![pr, k / fSq, hr],
      ![atomAOrientAlpha pr k fSq hr, -1,
        -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr],
      ![atomAOrientBeta pr hr, 0, 1]]
  have h4 : (atomAOrientMatrix pr k fSq hr).det = M3.det := by
    rw [atomAOrientMatrix_def, Matrix.det_succ_row _ 3, Fin.sum_univ_four]
    have h30 : (Matrix.of ![![pr, k / fSq, hr, 0],
        ![atomAOrientAlpha pr k fSq hr, -1,
          -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr, 0],
        ![atomAOrientBeta pr hr, 0, 1, 0], ![0, 0, 0, 1]] : Matrix (Fin 4) (Fin 4) ℝ) 3 0 = 0 := rfl
    have h31 : (Matrix.of ![![pr, k / fSq, hr, 0],
        ![atomAOrientAlpha pr k fSq hr, -1,
          -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr, 0],
        ![atomAOrientBeta pr hr, 0, 1, 0], ![0, 0, 0, 1]] : Matrix (Fin 4) (Fin 4) ℝ) 3 1 = 0 := rfl
    have h32 : (Matrix.of ![![pr, k / fSq, hr, 0],
        ![atomAOrientAlpha pr k fSq hr, -1,
          -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr, 0],
        ![atomAOrientBeta pr hr, 0, 1, 0], ![0, 0, 0, 1]] : Matrix (Fin 4) (Fin 4) ℝ) 3 2 = 0 := rfl
    have h33 : (Matrix.of ![![pr, k / fSq, hr, 0],
        ![atomAOrientAlpha pr k fSq hr, -1,
          -atomAOrientAlpha pr k fSq hr * atomAOrientBeta pr hr, 0],
        ![atomAOrientBeta pr hr, 0, 1, 0], ![0, 0, 0, 1]] : Matrix (Fin 4) (Fin 4) ℝ) 3 3 = 1 := rfl
    have hpow : (-1 : ℝ) ^ ((3 : Fin 4).val + (3 : Fin 4).val) = 1 := by
      change (-1 : ℝ) ^ (3 + 3) = 1
      norm_num
    rw [h30, h31, h32, h33, hpow]
    simp only [mul_zero, zero_mul, zero_add, one_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h4, Matrix.det_fin_three]
  simp only [M3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    atomAOrientAlpha_def, atomAOrientBeta_def]
  set q : ℝ := k / fSq
  have hq : k ^ 2 / fSq ^ 2 = q ^ 2 := (div_pow k fSq 2).symm
  rw [hq]
  field_simp
  ring

/-- When $p_r > 0$, the orientation frame matrix has strictly negative determinant. -/
theorem det_atomAOrientMatrix_neg {pr : ℝ} (hpr : 0 < pr) (k fSq hr : ℝ) :
    (atomAOrientMatrix pr k fSq hr).det < 0 := by
  rw [det_atomAOrientMatrix hpr.ne' k fSq hr]
  have hpos : 0 < pr ^ 2 + hr ^ 2 + k ^ 2 / fSq ^ 2 := by positivity
  have hinv : 0 < 1 / pr := one_div_pos.mpr hpr
  linarith [mul_pos hinv hpos]

/-- When $p_r > 0$, evaluating the Liouville volume form
$\omega \wedge \omega = -2 \, dp_r \wedge dp_\varphi \wedge dr \wedge d\varphi$ on the frame
$(\nabla H, N, v_\lambda, v_\mu)$ gives $-2 \det M > 0$. -/
theorem pos_neg_two_mul_det_atomAOrientMatrix {pr : ℝ} (hpr : 0 < pr) (k fSq hr : ℝ) :
    0 < -2 * (atomAOrientMatrix pr k fSq hr).det := by
  linarith [det_atomAOrientMatrix_neg hpr k fSq hr]

/-- When $p_r > 0$, $k \neq 0$, and $f^2 > 0$, the nonvanishing angular momentum term strictly
lowers the determinant below $-p_r$. -/
theorem det_atomAOrientMatrix_lt_neg_self {pr k fSq : ℝ} (hpr : 0 < pr) (hk : k ≠ 0)
    (hf : 0 < fSq) (hr : ℝ) :
    (atomAOrientMatrix pr k fSq hr).det < -pr := by
  rw [det_atomAOrientMatrix hpr.ne' k fSq hr]
  have hksq : 0 < k ^ 2 / fSq ^ 2 := div_pos (sq_pos_of_ne_zero hk) (sq_pos_of_pos hf)
  have hhr : 0 ≤ hr ^ 2 := sq_nonneg hr
  have h1 : pr ^ 2 < pr ^ 2 + hr ^ 2 + k ^ 2 / fSq ^ 2 := by linarith
  have h2 : pr < (pr ^ 2 + hr ^ 2 + k ^ 2 / fSq ^ 2) / pr := by
    rw [lt_div_iff₀ hpr]
    simpa [sq] using h1
  linarith [show -(1 / pr) * (pr ^ 2 + hr ^ 2 + k ^ 2 / fSq ^ 2) =
    -((pr ^ 2 + hr ^ 2 + k ^ 2 / fSq ^ 2) / pr) by ring]

/-! ### Oriented rank-two torus basis lattices and central involution quotients -/

/-- Membership in the standard upstairs integral cycle lattice $\mathbb{Z}^2 \subset \mathbb{Q}^2$
with respect to an upstairs torus angle basis $(\alpha_r, \alpha_\varphi)$. -/
def IsInUpstairsLattice (v : Fin 2 → ℚ) : Prop :=
  ∃ a b : ℤ, v = ![(a : ℚ), (b : ℚ)]

/-- Defining condition for `IsInUpstairsLattice`. -/
theorem isInUpstairsLattice_def (v : Fin 2 → ℚ) :
    IsInUpstairsLattice v ↔ ∃ a b : ℤ, v = ![(a : ℚ), (b : ℚ)] :=
  Iff.rfl

@[grind =]
theorem isInUpstairsLattice_iff (v : Fin 2 → ℚ) :
    IsInUpstairsLattice v ↔ ∃ a b : ℤ, v 0 = a ∧ v 1 = b := by
  rw [isInUpstairsLattice_def]
  refine ⟨fun ⟨a, b, hv⟩ ↦ ⟨a, b, by simp [hv]⟩, fun ⟨a, b, h0, h1⟩ ↦ ⟨a, b, ?_⟩⟩
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Membership in the central involution quotient lattice generated over $\mathbb{Z}$ by $(1, 0)$
and $(1/2, 1/2)$, corresponding to periods $(2\pi, 0)$ and $(\pi, \pi)$ on the quotient torus. -/
def IsInCentralQuotientLattice (v : Fin 2 → ℚ) : Prop :=
  ∃ a b : ℤ, v = ![(a : ℚ) + (b : ℚ) / 2, (b : ℚ) / 2]

/-- Defining condition for `IsInCentralQuotientLattice`. -/
theorem isInCentralQuotientLattice_def (v : Fin 2 → ℚ) :
    IsInCentralQuotientLattice v ↔ ∃ a b : ℤ, v = ![(a : ℚ) + (b : ℚ) / 2, (b : ℚ) / 2] :=
  Iff.rfl

@[grind =]
theorem isInCentralQuotientLattice_iff (v : Fin 2 → ℚ) :
    IsInCentralQuotientLattice v ↔
      ∃ a b : ℤ, v 0 = (a : ℚ) + (b : ℚ) / 2 ∧ v 1 = (b : ℚ) / 2 := by
  rw [isInCentralQuotientLattice_def]
  refine ⟨fun ⟨a, b, hv⟩ ↦ ⟨a, b, by simp [hv]⟩, fun ⟨a, b, h0, h1⟩ ↦ ⟨a, b, ?_⟩⟩
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Every vector in the upstairs lattice $\mathbb{Z}^2$ belongs to the central quotient lattice. -/
theorem isInCentralQuotientLattice_of_upstairs {v : Fin 2 → ℚ} (hv : IsInUpstairsLattice v) :
    IsInCentralQuotientLattice v := by
  rw [isInUpstairsLattice_iff] at hv
  obtain ⟨a, b, h0, h1⟩ := hv
  rw [isInCentralQuotientLattice_iff]
  refine ⟨a - b, 2 * b, ?_, ?_⟩ <;> push_cast <;> linarith

/-- The half-period generator $(1/2, 1/2)$ belongs to the central quotient lattice but not to the
upstairs lattice $\mathbb{Z}^2$. -/
theorem not_isInUpstairsLattice_half_half :
    IsInCentralQuotientLattice ![1 / 2, 1 / 2] ∧ ¬ IsInUpstairsLattice ![1 / 2, 1 / 2] := by
  refine ⟨⟨0, 1, by ext i; fin_cases i <;> norm_num⟩, ?_⟩
  rw [isInUpstairsLattice_iff]
  rintro ⟨a, b, _, hb⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb
  have h2b : (2 * b : ℤ) = (1 : ℤ) := by
    exact_mod_cast (show (2 : ℚ) * (b : ℚ) = 1 by linarith)
  omega

/-- Predicate stating that an ordered rational cycle pair $(\lambda', \mu')$ generates
`IsInCentralQuotientLattice` over $\mathbb{Z}$. -/
def SpansCentralQuotientLattice (lam mu : Fin 2 → ℚ) : Prop :=
  ∀ v : Fin 2 → ℚ, IsInCentralQuotientLattice v ↔ ∃ c d : ℤ, v = (c : ℚ) • lam + (d : ℚ) • mu

/-- Defining condition for `SpansCentralQuotientLattice`. -/
theorem spansCentralQuotientLattice_def (lam mu : Fin 2 → ℚ) :
    SpansCentralQuotientLattice lam mu ↔
      ∀ v : Fin 2 → ℚ, IsInCentralQuotientLattice v ↔
        ∃ c d : ℤ, v = (c : ℚ) • lam + (d : ℚ) • mu :=
  Iff.rfl

/-- Orientation determinant of a cycle pair $(\lambda', \mu')$ relative to a reference basis
$(e_1, e_2)$ of $\mathbb{Q}^2$, computed as $\det(\lambda', \mu') / \det(e_1, e_2)$. -/
def relativeBasisDet (lam mu e₁ e₂ : Fin 2 → ℚ) : ℚ :=
  (Matrix.of ![lam, mu]).det / (Matrix.of ![e₁, e₂]).det

/-- Defining formula for `relativeBasisDet`. -/
theorem relativeBasisDet_def (lam mu e₁ e₂ : Fin 2 → ℚ) :
    relativeBasisDet lam mu e₁ e₂ = (Matrix.of ![lam, mu]).det / (Matrix.of ![e₁, e₂]).det :=
  (rfl)

@[simp, grind =]
theorem relativeBasisDet_apply (lam mu e₁ e₂ : Fin 2 → ℚ) :
    relativeBasisDet lam mu e₁ e₂ =
      (lam 0 * mu 1 - lam 1 * mu 0) / (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) := by
  simp [relativeBasisDet_def, Matrix.det_fin_two]

/-- The elliptic basis $((1, 0), (1/2, 1/2))$ spans the central quotient lattice over $\mathbb{Z}$
and has positive relative determinant $+1/2$ with respect to $((1, 0), (0, 1))$. -/
theorem spansCentralQuotientLattice_elliptic_pos :
    SpansCentralQuotientLattice ![1, 0] ![1 / 2, 1 / 2] ∧
      relativeBasisDet ![1, 0] ![1 / 2, 1 / 2] ![1, 0] ![0, 1] = 1 / 2 := by
  refine ⟨fun v ↦ ?_, by norm_num [relativeBasisDet_apply]⟩
  rw [isInCentralQuotientLattice_iff]
  constructor
  · rintro ⟨a, b, h0, h1⟩
    refine ⟨a, b, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1] <;> ring
  · rintro ⟨c, d, rfl⟩
    refine ⟨c, d, ?_, ?_⟩ <;> simp <;> ring

/-- The elliptic basis $((1, 0), (1/2, -1/2))$ spans the central quotient lattice over $\mathbb{Z}$
and has positive relative determinant $+1/2$ with respect to $((1, 0), (0, -1))$. -/
theorem spansCentralQuotientLattice_elliptic_neg :
    SpansCentralQuotientLattice ![1, 0] ![1 / 2, -(1 / 2)] ∧
      relativeBasisDet ![1, 0] ![1 / 2, -(1 / 2)] ![1, 0] ![0, -1] = 1 / 2 := by
  refine ⟨fun v ↦ ?_, by norm_num [relativeBasisDet_apply]⟩
  rw [isInCentralQuotientLattice_iff]
  constructor
  · rintro ⟨a, b, h0, h1⟩
    refine ⟨a + b, -b, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1] <;> ring
  · rintro ⟨c, d, rfl⟩
    refine ⟨c + d, -d, ?_, ?_⟩ <;> simp <;> ring

/-- The saddle basis $((0, 1), (-1/2, 1/2))$ spans the central quotient lattice over $\mathbb{Z}$
and has positive relative determinant $+1/2$ with respect to $((1, 0), (0, 1))$. -/
theorem spansCentralQuotientLattice_saddle_pos :
    SpansCentralQuotientLattice ![0, 1] ![-(1 / 2), 1 / 2] ∧
      relativeBasisDet ![0, 1] ![-(1 / 2), 1 / 2] ![1, 0] ![0, 1] = 1 / 2 := by
  refine ⟨fun v ↦ ?_, by norm_num [relativeBasisDet_apply]⟩
  rw [isInCentralQuotientLattice_iff]
  constructor
  · rintro ⟨a, b, h0, h1⟩
    refine ⟨a + b, -(2 * a + b), ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1] <;> ring
  · rintro ⟨c, d, rfl⟩
    refine ⟨-(c + d), 2 * c + d, ?_, ?_⟩ <;> simp <;> ring

/-- The saddle basis $((0, 1), (1/2, -1/2))$ spans the central quotient lattice over $\mathbb{Z}$
and has positive relative determinant $+1/2$ with respect to $((1, 0), (0, -1))$. -/
theorem spansCentralQuotientLattice_saddle_neg :
    SpansCentralQuotientLattice ![0, 1] ![1 / 2, -(1 / 2)] ∧
      relativeBasisDet ![0, 1] ![1 / 2, -(1 / 2)] ![1, 0] ![0, -1] = 1 / 2 := by
  refine ⟨fun v ↦ ?_, by norm_num [relativeBasisDet_apply]⟩
  rw [isInCentralQuotientLattice_iff]
  constructor
  · rintro ⟨a, b, h0, h1⟩
    refine ⟨a + b, 2 * a + b, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1] <;> ring
  · rintro ⟨c, d, rfl⟩
    refine ⟨d - c, 2 * c - d, ?_, ?_⟩ <;> simp <;> ring

/-! ### Three-atoms as Seifert-fibered solid tori -/

/-- The regular product Seifert fibration $V(0, 1)$ on `TauCeti.SolidTorus`, modeling the
Liouville foliation near an elliptic critical circle (atom $A$). -/
def ellipticAtomFiberSetoid : Setoid SolidTorus :=
  SolidTorus.fiberSetoid 0 1

/-- Defining identity for `ellipticAtomFiberSetoid`. -/
theorem ellipticAtomFiberSetoid_def : ellipticAtomFiberSetoid = SolidTorus.fiberSetoid 0 1 :=
  (rfl)

@[simp, grind =]
theorem ellipticAtomFiberSetoid_iff {a b : SolidTorus} :
    ellipticAtomFiberSetoid a b ↔ a.1 = b.1 :=
  SolidTorus.fiberSetoid_zero_one

/-- The exceptional $(1, 2)$ Seifert fibration $V(1, 2)$ on `TauCeti.SolidTorus`, modeling the
tubular neighborhood of an exceptional critical circle inside a starred saddle $3$-atom. -/
def starredAtomFiberSetoid : Setoid SolidTorus :=
  SolidTorus.fiberSetoid 1 2

/-- Defining identity for `starredAtomFiberSetoid`. -/
theorem starredAtomFiberSetoid_def : starredAtomFiberSetoid = SolidTorus.fiberSetoid 1 2 :=
  (rfl)

@[grind =]
theorem starredAtomFiberSetoid_iff {a b : SolidTorus} :
    starredAtomFiberSetoid a b ↔
      ∃ t : Circle, ((t ^ (1 : ℤ) : Circle) : ℂ) * a.1 = b.1 ∧ t ^ (2 : ℤ) * a.2 = b.2 :=
  SolidTorus.fiberSetoid_iff

/-- The elliptic $3$-atom fibration $V(0, 1)$ is a genuine Seifert fibration on `SolidTorus`. -/
theorem isSeifertFibration_ellipticAtomFiberSetoid :
    IsSeifertFibration ellipticAtomFiberSetoid :=
  SolidTorus.isSeifertFibration_fiberSetoid one_ne_zero

/-- The starred $3$-atom exceptional model $V(1, 2)$ is a genuine Seifert fibration on
`SolidTorus`. -/
theorem isSeifertFibration_starredAtomFiberSetoid :
    IsSeifertFibration starredAtomFiberSetoid :=
  SolidTorus.isSeifertFibration_fiberSetoid (by decide : (2 : ℤ) ≠ 0)

/-- Every fiber of the elliptic atom model is homeomorphic to `Circle`. -/
theorem nonempty_homeomorph_circle_ellipticAtomFiber (a : SolidTorus) :
    Nonempty ({b | ellipticAtomFiberSetoid a b} ≃ₜ Circle) :=
  isSeifertFibration_ellipticAtomFiberSetoid.nonempty_homeomorph_circle a

/-- Every fiber of the starred saddle exceptional model is homeomorphic to `Circle`. -/
theorem nonempty_homeomorph_circle_starredAtomFiber (a : SolidTorus) :
    Nonempty ({b | starredAtomFiberSetoid a b} ≃ₜ Circle) :=
  isSeifertFibration_starredAtomFiberSetoid.nonempty_homeomorph_circle a

/-- Both the regular elliptic fibration $V(0, 1)$ and the exceptional starred fibration $V(1, 2)$
have the core circle $\{0\} \times S^1$ as a single fiber. -/
theorem core_mem_starredAtomFiberSetoid_iff {a b : SolidTorus} (ha : (a.1 : ℂ) = 0) :
    starredAtomFiberSetoid a b ↔ (b.1 : ℂ) = 0 := by
  rw [starredAtomFiberSetoid_iff]
  constructor
  · rintro ⟨t, h1, _⟩
    rw [ha, mul_zero] at h1
    exact h1.symm
  · intro hb
    obtain ⟨t, ht⟩ := Circle.exists_pow_nat_eq (b.2 * a.2⁻¹) (by decide : 2 ≠ 0)
    refine ⟨t, by rw [ha, mul_zero, hb], ?_⟩
    rw [zpow_ofNat, ht, inv_mul_cancel_right]

/-- The exceptional $(1, 2)$ Seifert fibration of a starred saddle neighborhood is strictly
distinct from the regular $(0, 1)$ elliptic fibration: antipodal boundary points
$(1, 1)$ and $(-1, 1)$ lie in the same $(1, 2)$-fiber via $t = -1$ but in distinct $(0, 1)$-fibers.
-/
theorem starredAtomFiberSetoid_ne_ellipticAtomFiberSetoid :
    starredAtomFiberSetoid ≠ ellipticAtomFiberSetoid := by
  intro h
  let a : SolidTorus := (⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩, 1)
  let b : SolidTorus := (⟨-1, mem_closedBall_zero_iff.mpr (by norm_num)⟩, 1)
  let t0 : Circle := Circle.exp Real.pi
  have ht0 : (t0 : ℂ) = -1 := by simp [t0]
  have hstar : starredAtomFiberSetoid a b := by
    rw [starredAtomFiberSetoid_iff]
    refine ⟨t0, ?_, ?_⟩
    · simp [a, b, ht0]
    · ext
      simp [a, b, sq, Circle.coe_mul, ht0]
  have hell : ellipticAtomFiberSetoid a b := h ▸ hstar
  rw [ellipticAtomFiberSetoid_iff] at hell
  have h1 : (1 : ℂ) = -1 := congrArg Subtype.val hell
  norm_num at h1

/-- Direct Setoid inequality `SolidTorus.fiberSetoid 1 2 ≠ SolidTorus.fiberSetoid 0 1`. -/
theorem fiberSetoid_one_two_ne_zero_one :
    SolidTorus.fiberSetoid 1 2 ≠ SolidTorus.fiberSetoid 0 1 :=
  starredAtomFiberSetoid_ne_ellipticAtomFiberSetoid

/-! ### Admissible basis gauge transformations on elliptic and saddle atoms -/

/-- Lower-triangular shear matrix $\begin{pmatrix} 1 & 0 \\ k & 1 \end{pmatrix}$ over $\mathbb{Q}$
acting on row bases $(\lambda, \mu)$ by $(\lambda, \mu) \mapsto (\lambda, \mu + k \lambda)$. -/
def basisShearMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![1, 0], ![(k : ℚ), 1]]

/-- Defining formula for `basisShearMatrix`. -/
theorem basisShearMatrix_def (k : ℤ) :
    basisShearMatrix k = Matrix.of ![![1, 0], ![(k : ℚ), 1]] :=
  (rfl)

@[simp, grind =]
theorem basisShearMatrix_zero : basisShearMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basisShearMatrix_def]

@[simp, grind =]
theorem basisShearMatrix_mul (k l : ℤ) :
    basisShearMatrix k * basisShearMatrix l = basisShearMatrix (k + l) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisShearMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp, grind =]
theorem det_basisShearMatrix (k : ℤ) : (basisShearMatrix k).det = 1 := by
  simp [basisShearMatrix_def, Matrix.det_fin_two]

@[simp, grind =]
theorem basisShearMatrix_mul_row_zero (k : ℤ) (B : Matrix (Fin 2) (Fin 2) ℚ) :
    (basisShearMatrix k * B) 0 = B 0 := by
  ext j
  fin_cases j <;> simp [basisShearMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem basisShearMatrix_mul_row_one (k : ℤ) (B : Matrix (Fin 2) (Fin 2) ℚ) :
    (basisShearMatrix k * B) 1 = (k : ℚ) • B 0 + B 1 := by
  ext j
  fin_cases j <;> simp [basisShearMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Admissible basis gauge equivalence on an elliptic $3$-atom $A$: $B'$ is obtained from $B$ by
keeping the meridian row $\lambda' = \lambda$ and shifting the longitude by an integer multiple
$\mu' = \mu + k \lambda$. -/
def IsEllipticBasisGauge (B B' : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  ∃ k : ℤ, B' = Matrix.of ![![1, 0], ![(k : ℚ), 1]] * B

/-- Defining condition for `IsEllipticBasisGauge`. -/
theorem isEllipticBasisGauge_def (B B' : Matrix (Fin 2) (Fin 2) ℚ) :
    IsEllipticBasisGauge B B' ↔ ∃ k : ℤ, B' = Matrix.of ![![1, 0], ![(k : ℚ), 1]] * B :=
  Iff.rfl

@[grind =]
theorem isEllipticBasisGauge_iff (B B' : Matrix (Fin 2) (Fin 2) ℚ) :
    IsEllipticBasisGauge B B' ↔ ∃ k : ℤ, B' = basisShearMatrix k * B :=
  Iff.rfl

/-- `IsEllipticBasisGauge` is an equivalence relation on $2 \times 2$ rational basis matrices. -/
theorem equivalence_isEllipticBasisGauge : Equivalence IsEllipticBasisGauge where
  refl B := by
    rw [isEllipticBasisGauge_iff]
    exact ⟨0, by rw [basisShearMatrix_zero, one_mul]⟩
  symm := by
    rintro B B' ⟨k, rfl⟩
    exact ⟨-k, by rw [← mul_assoc, ← basisShearMatrix_def, ← basisShearMatrix_def,
      basisShearMatrix_mul, neg_add_cancel, basisShearMatrix_zero, one_mul]⟩
  trans := by
    rintro B₁ B₂ B₃ ⟨k, rfl⟩ ⟨l, rfl⟩
    refine ⟨l + k, ?_⟩
    rw [← basisShearMatrix_def, ← basisShearMatrix_def, ← basisShearMatrix_def, ← mul_assoc,
      basisShearMatrix_mul]

/-- An elliptic gauge transformation preserves the meridian row $\lambda = B_0$ and the orientation
determinant $\det B$. -/
theorem row_zero_and_det_of_isEllipticBasisGauge {B B' : Matrix (Fin 2) (Fin 2) ℚ}
    (h : IsEllipticBasisGauge B B') : B' 0 = B 0 ∧ B'.det = B.det := by
  rw [isEllipticBasisGauge_iff] at h
  obtain ⟨k, rfl⟩ := h
  exact ⟨basisShearMatrix_mul_row_zero k B, by rw [Matrix.det_mul, det_basisShearMatrix, one_mul]⟩

/-- Characterization of elliptic admissible bases: for any nondegenerate basis $B$
($\det B \neq 0$), $B'$ is related to $B$ by an integral unimodular transition matrix
$M \in \mathrm{GL}_2(\mathbb{Z})$ preserving the meridian row ($B'_0 = B_0$) and flow
co-orientation ($0 < M_{11}$) if and only if `IsEllipticBasisGauge B B'` holds; the same holds for
$\det M = 1$ and $B'_0 = B_0$. -/
theorem isEllipticBasisGauge_iff_exists_unimodular {B B' : Matrix (Fin 2) (Fin 2) ℚ}
    (hB : B.det ≠ 0) :
    IsEllipticBasisGauge B B' ↔
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
        (M.det = 1 ∨ (|M.det| = 1 ∧ 0 < M 1 1)) ∧
        B' 0 = B 0 ∧ B' = M.map (Int.cast : ℤ → ℚ) * B := by
  rw [isEllipticBasisGauge_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨Matrix.of ![![1, 0], ![k, 1]], Or.inl (by simp [Matrix.det_fin_two]),
      basisShearMatrix_mul_row_zero k B, ?_⟩
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [basisShearMatrix_def]
  · rintro ⟨M, hMdet, hrow, rfl⟩
    have h00 := congrFun hrow 0
    have h01 := congrFun hrow 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at h00 h01
    have hdetQ : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by
      simpa [Matrix.det_fin_two] using hB
    have hm00 : (M 0 0 : ℚ) = 1 := by
      apply mul_right_cancel₀ hdetQ
      linear_combination B 1 1 * h00 - B 1 0 * h01
    have hm01 : (M 0 1 : ℚ) = 0 := by
      apply mul_right_cancel₀ hdetQ
      linear_combination -B 0 1 * h00 + B 0 0 * h01
    have hm00Z : M 0 0 = 1 := by exact_mod_cast hm00
    have hm01Z : M 0 1 = 0 := by exact_mod_cast hm01
    have hm11Z : M 1 1 = 1 := by
      rw [Matrix.det_fin_two, hm00Z, hm01Z, one_mul, zero_mul, sub_zero] at hMdet
      rcases hMdet with h1 | ⟨habs, hpos⟩
      · exact h1
      · rcases abs_cases (M 1 1) with ⟨hval, _⟩ | ⟨hval, _⟩ <;> omega
    refine ⟨M 1 0, ?_⟩
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [basisShearMatrix_def, hm00Z, hm01Z, hm11Z]

/-- Admissible basis-family gauge equivalence across the $m$ boundary tori of a saddle $3$-atom:
each boundary basis $B_j$ transforms by $\mu'_j = \mu_j + k_j \lambda_j$ with global zero sum
$\sum_j k_j = 0$. -/
def IsSaddleBasisFamilyGauge {m : ℕ} (B B' : Fin m → Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  ∃ k : Fin m → ℤ, (∑ j, k j = 0) ∧
    ∀ j, B' j = Matrix.of ![![1, 0], ![(k j : ℚ), 1]] * B j

/-- Defining condition for `IsSaddleBasisFamilyGauge`. -/
theorem isSaddleBasisFamilyGauge_def {m : ℕ} (B B' : Fin m → Matrix (Fin 2) (Fin 2) ℚ) :
    IsSaddleBasisFamilyGauge B B' ↔
      ∃ k : Fin m → ℤ, (∑ j, k j = 0) ∧
        ∀ j, B' j = Matrix.of ![![1, 0], ![(k j : ℚ), 1]] * B j :=
  Iff.rfl

@[grind =]
theorem isSaddleBasisFamilyGauge_iff {m : ℕ} (B B' : Fin m → Matrix (Fin 2) (Fin 2) ℚ) :
    IsSaddleBasisFamilyGauge B B' ↔
      ∃ k : Fin m → ℤ, (∑ j, k j = 0) ∧ ∀ j, B' j = basisShearMatrix (k j) * B j :=
  Iff.rfl

/-- `IsSaddleBasisFamilyGauge` is an equivalence relation on $m$-tuples of boundary torus bases. -/
theorem equivalence_isSaddleBasisFamilyGauge (m : ℕ) :
    Equivalence (@IsSaddleBasisFamilyGauge m) where
  refl B := by
    refine ⟨0, by simp, fun j ↦ ?_⟩
    rw [Pi.zero_apply, ← basisShearMatrix_def, basisShearMatrix_zero, one_mul]
  symm := by
    rintro B B' ⟨k, hsum, hk⟩
    refine ⟨-k, by simp [Finset.sum_neg_distrib, hsum], fun j ↦ ?_⟩
    rw [hk j, ← basisShearMatrix_def, ← basisShearMatrix_def, Pi.neg_apply, ← mul_assoc,
      basisShearMatrix_mul, neg_add_cancel, basisShearMatrix_zero, one_mul]
  trans := by
    rintro B₁ B₂ B₃ ⟨k, hsumk, hk⟩ ⟨l, hsuml, hl⟩
    refine ⟨l + k, by simp [Finset.sum_add_distrib, hsuml, hsumk], fun j ↦ ?_⟩
    rw [hl j, hk j, ← basisShearMatrix_def, ← basisShearMatrix_def, ← basisShearMatrix_def,
      Pi.add_apply, ← mul_assoc, basisShearMatrix_mul]

/-- A saddle basis-family gauge transformation preserves every boundary fiber $\lambda_j = (B_j)_0$
and every boundary orientation determinant $\det B_j$. -/
theorem fiber_and_det_of_isSaddleBasisFamilyGauge {m : ℕ}
    {B B' : Fin m → Matrix (Fin 2) (Fin 2) ℚ} (h : IsSaddleBasisFamilyGauge B B') (j : Fin m) :
    B' j 0 = B j 0 ∧ (B' j).det = (B j).det := by
  rw [isSaddleBasisFamilyGauge_iff] at h
  obtain ⟨k, _, hk⟩ := h
  rw [hk j]
  exact ⟨basisShearMatrix_mul_row_zero (k j) (B j),
    by rw [Matrix.det_mul, det_basisShearMatrix, one_mul]⟩

/-- On a saddle atom whose boundary tori share the common Seifert fiber class $\lambda$
(`∀ j, B j 0 = lam`), any saddle basis-family gauge transformation preserves the global section sum
$\sum_j \mu_j = \sum_j \mu'_j$. -/
theorem sum_row_one_eq_of_isSaddleBasisFamilyGauge {m : ℕ}
    {B B' : Fin m → Matrix (Fin 2) (Fin 2) ℚ} {lam : Fin 2 → ℚ}
    (hlam : ∀ j, B j 0 = lam) (h : IsSaddleBasisFamilyGauge B B') :
    ∑ j, B j 1 = ∑ j, B' j 1 := by
  rw [isSaddleBasisFamilyGauge_iff] at h
  obtain ⟨k, hsum, hk⟩ := h
  have hpoint : ∀ j, B' j 1 = (k j : ℚ) • lam + B j 1 := fun j ↦ by
    rw [hk j, basisShearMatrix_mul_row_one, hlam j]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  have hsumQ : (∑ j, (k j : ℚ)) = 0 := by exact_mod_cast hsum
  rw [hsumQ, zero_smul, zero_add]

/-- Conversely, for a nonzero common Seifert fiber class $\lambda \neq 0$, a tuple of shear shifts
$k : \mathrm{Fin}\, m \to \mathbb{Z}$ preserves the global section sum $\sum_j \mu_j$ if and only
if $\sum_j k_j = 0$. -/
theorem sum_eq_zero_iff_sum_row_one_eq {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℚ)
    {lam : Fin 2 → ℚ} (hlam : ∀ j, B j 0 = lam) (hne : lam ≠ 0) (k : Fin m → ℤ) :
    (∑ j, k j = 0) ↔
      (∑ j, (basisShearMatrix (k j) * B j) 1) = ∑ j, B j 1 := by
  simp_rw [basisShearMatrix_mul_row_one, hlam, Finset.sum_add_distrib, ← Finset.sum_smul,
    add_eq_right]
  constructor
  · intro h
    have hQ : (∑ j, (k j : ℚ)) = 0 := by exact_mod_cast h
    rw [hQ, zero_smul]
  · intro h
    have hne' : lam 0 ≠ 0 ∨ lam 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hne
      ext i
      fin_cases i <;> simp [hc]
    have hQ : ∑ j, (k j : ℚ) = 0 := by
      rcases hne' with h0 | h1
      · have h0' := congrFun h 0
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0'
        exact h0'.resolve_right h0
      · have h1' := congrFun h 1
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h1'
        exact h1'.resolve_right h1
    exact_mod_cast hQ

/-- Double-cover section rule for a boundary torus of a starred saddle $3$-atom: on a boundary
component invariant under the deck involution (`fixedByInvolution = true`), the admissible section
is $\mu = (\lambda + \hat{\mu}) / 2$; on an exchanged pair (`false`), $\mu = \hat{\mu}$. -/
def starDoubleBasisMu (fixedByInvolution : Bool) (lam muHat : Fin 2 → ℚ) : Fin 2 → ℚ :=
  if fixedByInvolution then (lam + muHat) / 2 else muHat

/-- Defining formula for `starDoubleBasisMu`. -/
theorem starDoubleBasisMu_def (fixedByInvolution : Bool) (lam muHat : Fin 2 → ℚ) :
    starDoubleBasisMu fixedByInvolution lam muHat =
      if fixedByInvolution then (lam + muHat) / 2 else muHat :=
  (rfl)

@[simp, grind =]
theorem starDoubleBasisMu_true (lam muHat : Fin 2 → ℚ) :
    starDoubleBasisMu true lam muHat = (lam + muHat) / 2 :=
  (rfl)

@[simp, grind =]
theorem starDoubleBasisMu_false (lam muHat : Fin 2 → ℚ) :
    starDoubleBasisMu false lam muHat = muHat :=
  (rfl)

/-- Recovering the upstairs section on an involution-fixed boundary component:
$2 \mu - \lambda = \hat{\mu}$. -/
theorem two_smul_starDoubleBasisMu_true_sub (lam muHat : Fin 2 → ℚ) :
    (2 : ℚ) • starDoubleBasisMu true lam muHat - lam = muHat := by
  ext i
  simp [starDoubleBasisMu_true]
  ring

/-- Shifting the upstairs section $\hat{\mu}$ on an involution-fixed boundary component by an even
multiple $2 k \lambda$ shifts the downstairs admissible section $\mu$ by $k \lambda$. -/
theorem starDoubleBasisMu_shift_even (lam muHat : Fin 2 → ℚ) (k : ℤ) :
    starDoubleBasisMu true lam (muHat + (2 * k : ℚ) • lam) =
      starDoubleBasisMu true lam muHat + (k : ℚ) • lam := by
  ext i
  simp [starDoubleBasisMu_true]
  ring

/-- Shifting the upstairs section $\hat{\mu}$ on an exchanged boundary component by $k \lambda$
shifts the downstairs admissible section $\mu$ by $k \lambda$. -/
theorem starDoubleBasisMu_false_shift (lam muHat : Fin 2 → ℚ) (k : ℤ) :
    starDoubleBasisMu false lam (muHat + (k : ℚ) • lam) =
      starDoubleBasisMu false lam muHat + (k : ℚ) • lam :=
  (rfl)

/-- On an involution-fixed boundary component, passing from $(\lambda, \hat{\mu})$ to
$(\lambda, (\lambda + \hat{\mu}) / 2)$ halves the orientation determinant, reflecting the index-two
covering projection. -/
theorem det_starDoubleBasisMu_true (lam muHat : Fin 2 → ℚ) :
    (Matrix.of ![lam, starDoubleBasisMu true lam muHat]).det =
      (1 / 2) * (Matrix.of ![lam, muHat]).det := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    starDoubleBasisMu_true, Pi.div_apply, Pi.add_apply, Pi.ofNat_apply]
  ring

/-- Across $s$ involution-fixed boundary components whose upstairs sections sum to zero, the
downstairs admissible sections sum to $(s / 2) \lambda$. -/
theorem sum_starDoubleBasisMu_true_of_sum_eq_zero {s : ℕ} (lam : Fin 2 → ℚ)
    (muHat : Fin s → Fin 2 → ℚ) (hsum : ∑ i, muHat i = 0) :
    ∑ i, starDoubleBasisMu true lam (muHat i) = ((s : ℚ) / 2) • lam := by
  ext c
  have hc := congrFun hsum c
  simp only [Finset.sum_apply, Pi.zero_apply] at hc
  simp only [Finset.sum_apply, starDoubleBasisMu_true, Pi.div_apply, Pi.add_apply,
    Pi.ofNat_apply, Pi.smul_apply, smul_eq_mul, add_div, Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc,
    zero_div, add_zero]
  ring

end PaperLib.FomenkoZieschang
