/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.CRHypersurface.GraphingChart
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Segre--Levi Matrices, Determinants, and Scalar-Bundled Equivalence

Segre--Levi matrix and determinant theory for complexified graphing functions of real-analytic
Cauchy--Riemann (CR) hypersurfaces in $\mathbb{C}^2$ and
$(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$:
1. Scalar Segre map (`TauCeti.segreMapC2`), $2 \times 2$ Segre--Levi matrix
   (`TauCeti.leviMatrixC2`), Segre--Levi determinant (`TauCeti.leviDetC2`), and Segre--Levi
   nondegeneracy (`TauCeti.IsLeviNondegenerateC2At`), with analyticity, recentering invariance, and
   Heisenberg sphere evaluation ($-2i$).
2. Bundled $(n + 1) \times (n + 1)$ Segre--Levi matrix (`TauCeti.leviMatrixCn1`), Segre--Levi
   determinant (`TauCeti.leviDetCn1`), and Segre--Levi nondegeneracy
   (`TauCeti.IsLeviNondegenerateCn1At`), with analyticity, recentering invariance, and Heisenberg
   pseudosphere evaluation ($(-1)^n \prod_j (2i \epsilon_{k, j})$).
3. Canonical $\mathbb{C}$-linear equivalence `TauCeti.equivFinOneGraphArg` identifying bundled
   $n = 1$ complexified graphing coordinates with scalar $\mathbb{C} \times \mathbb{C} \times
   \mathbb{C}$ coordinates, transporting `conjTBar 1`, `graphedHypersurfaceTBar 1`,
   `IsRealGraphingFunCn1At 1`, `leviMatrixCn1 1`, `leviDetCn1 1`, and `IsLeviNondegenerateCn1At 1`
   to their scalar counterparts.

## Main declarations

- `TauCeti.segreMapC2`, `TauCeti.leviMatrixC2`, `TauCeti.leviDetC2`,
  `TauCeti.IsLeviNondegenerateC2At`, `TauCeti.leviDetC2_heisenbergSphereGraphingFunC2`.
- `TauCeti.leviMatrixCn1`, `TauCeti.leviDetCn1`, `TauCeti.IsLeviNondegenerateCn1At`,
  `TauCeti.leviDetCn1_heisenbergGraphingFunTBar`.
- `TauCeti.equivFinOneGraphArg`, `TauCeti.leviMatrixCn1_one_comp_equivFinOneGraphArg`,
  `TauCeti.leviDetCn1_one_comp_equivFinOneGraphArg`,
  `TauCeti.isRealGraphingFunCn1At_one_comp_equivFinOneGraphArg_iff`.

## References

- M. S. Baouendi, P. Ebenfelt, and L. P. Rothschild, *Real Submanifolds in Complex Space and Their
  Mappings*, Princeton University Press (1999), DOI `10.1515/9781400883967`.
- H. Jacobowitz, *An Introduction to CR Structures*, Mathematical Surveys and Monographs 32,
  American Mathematical Society (1990), DOI `10.1090/surv/032`.
- J. Merker, *Nonrigid spherical real analytic hypersurfaces in $\mathbb{C}^2$*, Complex Variables
  and Elliptic Equations 55 (2010), 1155–1182, DOI `10.1080/17476931003728370`.
-/

namespace TauCeti

public section

/-! ### Part 1: Scalar Segre Map and `2 × 2` Segre--Levi Matrix on `ℂ³` -/

section LeviC2

open Matrix Filter
open scoped Topology

/-- Scalar Segre map $(\underline{z}, \underline{w}) \mapsto (\Theta(z, \underline{z},
\underline{w}), \Theta_z(z, \underline{z}, \underline{w}))$ on $\mathbb{C}^2$. -/
@[expose] noncomputable def segreMapC2 (Θ : ℂ × ℂ × ℂ → ℂ) (z : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Θ (z, p.1, p.2), partialDerivC3 1 0 0 Θ (z, p.1, p.2))

lemma segreMapC2_def (Θ : ℂ × ℂ × ℂ → ℂ) (z : ℂ) (p : ℂ × ℂ) :
    segreMapC2 Θ z p = (Θ (z, p.1, p.2), partialDerivC3 1 0 0 Θ (z, p.1, p.2)) := rfl

/-- Scalar $2 \times 2$ Segre--Levi matrix
$\begin{pmatrix} \Theta_{\underline{z}} & \Theta_{\underline{w}} \\
\Theta_{z\underline{z}} & \Theta_{z\underline{w}} \end{pmatrix}$ at $x \in \mathbb{C}^3$. -/
@[expose] noncomputable def leviMatrixC2 (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => partialDerivC3 0 1 0 Θ x
    | 0, 1 => partialDerivC3 0 0 1 Θ x
    | 1, 0 => partialDerivC3 1 1 0 Θ x
    | 1, 1 => partialDerivC3 1 0 1 Θ x

@[simp] lemma leviMatrixC2_zero_zero (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    leviMatrixC2 Θ x 0 0 = partialDerivC3 0 1 0 Θ x := rfl

@[simp] lemma leviMatrixC2_zero_one (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    leviMatrixC2 Θ x 0 1 = partialDerivC3 0 0 1 Θ x := rfl

@[simp] lemma leviMatrixC2_one_zero (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    leviMatrixC2 Θ x 1 0 = partialDerivC3 1 1 0 Θ x := rfl

@[simp] lemma leviMatrixC2_one_one (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    leviMatrixC2 Θ x 1 1 = partialDerivC3 1 0 1 Θ x := rfl

/-- Scalar $2 \times 2$ Segre--Levi determinant $\Delta_{(1)}(\Theta)(x) =
\det(L_{(1)}(\Theta)(x))$. -/
@[expose] noncomputable def leviDetC2 (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) : ℂ :=
  (leviMatrixC2 Θ x).det

lemma leviDetC2_def (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    leviDetC2 Θ x = (leviMatrixC2 Θ x).det := rfl

lemma leviDetC2_eq (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    leviDetC2 Θ x =
      partialDerivC3 0 1 0 Θ x * partialDerivC3 1 0 1 Θ x -
        partialDerivC3 0 0 1 Θ x * partialDerivC3 1 1 0 Θ x := by
  rw [leviDetC2_def, Matrix.det_fin_two]; rfl

/-- Scalar Segre--Levi nondegeneracy of $\Theta : \mathbb{C}^3 \to \mathbb{C}$ at $x$:
`leviDetC2 Θ x ≠ 0`. -/
@[expose] def IsLeviNondegenerateC2At (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) : Prop :=
  leviDetC2 Θ x ≠ 0

@[simp]
lemma isLeviNondegenerateC2At_iff {Θ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ} :
    IsLeviNondegenerateC2At Θ x ↔ leviDetC2 Θ x ≠ 0 := Iff.rfl

/-- Invertibility characterization of scalar Segre--Levi nondegeneracy. -/
theorem isUnit_leviMatrixC2_iff_isLeviNondegenerateC2At (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    IsUnit (leviMatrixC2 Θ x) ↔ IsLeviNondegenerateC2At Θ x := by
  rw [Matrix.isUnit_iff_isUnit_det, ← leviDetC2_def, isUnit_iff_ne_zero,
    isLeviNondegenerateC2At_iff]

private lemma dirDeriv_segreMapC2_apply {Θ : ℂ × ℂ × ℂ → ℂ} {z : ℂ} {p : ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ (z, p.1, p.2)) (v : ℂ × ℂ) :
    dirDeriv ℂ v (segreMapC2 Θ z) p =
      (dirDeriv ℂ (0, v.1, v.2) Θ (z, p.1, p.2),
        dirDeriv ℂ (0, v.1, v.2) (partialDerivC3 1 0 0 Θ) (z, p.1, p.2)) := by
  have hemb : HasFDerivAt (fun y : ℂ × ℂ ↦ (z, y.1, y.2))
      ((0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ (ℂ × ℂ))) p :=
    (hasFDerivAt_const z p).prodMk (hasFDerivAt_id p)
  have h1 := hΘ.differentiableAt.hasFDerivAt.comp p hemb
  have h2 := (analyticAt_partialDerivC3 hΘ 1 0 0).differentiableAt.hasFDerivAt.comp p hemb
  exact dirDeriv_of_hasFDerivAt (h1.prodMk h2) v

/-- Directional derivative of `segreMapC2 Θ z` along $(1, 0)$ equals column $0$ of
`leviMatrixC2 Θ (z, p.1, p.2)`. -/
theorem dirDeriv_segreMapC2_fst {Θ : ℂ × ℂ × ℂ → ℂ} {z : ℂ} {p : ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ (z, p.1, p.2)) :
    dirDeriv ℂ ((1 : ℂ), (0 : ℂ)) (segreMapC2 Θ z) p =
      (leviMatrixC2 Θ (z, p.1, p.2) 0 0, leviMatrixC2 Θ (z, p.1, p.2) 1 0) := by
  rw [dirDeriv_segreMapC2_apply hΘ]
  exact Prod.ext rfl (dirDeriv_dirZBar_partialDerivC3 hΘ 1 0 0)

/-- Directional derivative of `segreMapC2 Θ z` along $(0, 1)$ equals column $1$ of
`leviMatrixC2 Θ (z, p.1, p.2)`. -/
theorem dirDeriv_segreMapC2_snd {Θ : ℂ × ℂ × ℂ → ℂ} {z : ℂ} {p : ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ (z, p.1, p.2)) :
    dirDeriv ℂ ((0 : ℂ), (1 : ℂ)) (segreMapC2 Θ z) p =
      (leviMatrixC2 Θ (z, p.1, p.2) 0 1, leviMatrixC2 Θ (z, p.1, p.2) 1 1) := by
  rw [dirDeriv_segreMapC2_apply hΘ]
  exact Prod.ext rfl (dirDeriv_dirWBar_partialDerivC3 hΘ 1 0 0)

@[fun_prop]
lemma analyticAt_leviDetC2 {Θ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ} (hΘ : AnalyticAt ℂ Θ x) :
    AnalyticAt ℂ (leviDetC2 Θ) x := by
  rw [funext (leviDetC2_eq Θ)]
  exact ((analyticAt_partialDerivC3 hΘ 0 1 0).mul (analyticAt_partialDerivC3 hΘ 1 0 1)).sub
    ((analyticAt_partialDerivC3 hΘ 0 0 1).mul (analyticAt_partialDerivC3 hΘ 1 1 0))

@[fun_prop]
lemma analyticOnNhd_leviDetC2 {Θ : ℂ × ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ × ℂ)}
    (hΘ : AnalyticOnNhd ℂ Θ U) :
    AnalyticOnNhd ℂ (leviDetC2 Θ) U :=
  fun _ hx ↦ analyticAt_leviDetC2 (hΘ _ hx)

lemma eventually_isLeviNondegenerateC2At {Θ : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ p) (hp : IsLeviNondegenerateC2At Θ p) :
    ∀ᶠ x in 𝓝 p, IsLeviNondegenerateC2At Θ x :=
  (analyticAt_leviDetC2 hΘ).continuousAt.eventually_ne hp

@[simp]
lemma leviMatrixC2_recenterGraphingFun (Θ : ℂ × ℂ × ℂ → ℂ) (p x : ℂ × ℂ × ℂ) :
    leviMatrixC2 (recenterGraphingFun Θ p) x = leviMatrixC2 Θ (x + p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> exact partialDerivC3_recenterGraphingFun (by omega) Θ p x

/-- Translation invariance of `leviDetC2` under recentering. -/
@[simp]
theorem leviDetC2_recenterGraphingFun (Θ : ℂ × ℂ × ℂ → ℂ) (p x : ℂ × ℂ × ℂ) :
    leviDetC2 (recenterGraphingFun Θ p) x = leviDetC2 Θ (x + p) := by
  rw [leviDetC2_def, leviMatrixC2_recenterGraphingFun, leviDetC2_def]

/-- Evaluation at $0$ of `leviDetC2` on the recentered graphing function equals `leviDetC2 Θ p`. -/
theorem leviDetC2_recenterGraphingFun_zero (Θ : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) :
    leviDetC2 (recenterGraphingFun Θ p) 0 = leviDetC2 Θ p := by
  rw [leviDetC2_recenterGraphingFun, zero_add]

theorem isLeviNondegenerateC2At_recenterGraphingFun_zero_iff (Θ : ℂ × ℂ × ℂ → ℂ)
    (p : ℂ × ℂ × ℂ) :
    IsLeviNondegenerateC2At (recenterGraphingFun Θ p) 0 ↔ IsLeviNondegenerateC2At Θ p := by
  rw [isLeviNondegenerateC2At_iff, isLeviNondegenerateC2At_iff, leviDetC2_recenterGraphingFun_zero]

lemma dirDeriv_heisenbergSphereGraphingFunC2 (v x : ℂ × ℂ × ℂ) :
    dirDeriv ℂ v heisenbergSphereGraphingFunC2 x =
      v.2.2 + 2 * Complex.I * (v.1 * x.2.1 + x.1 * v.2.1) := by
  have h1 : DifferentiableAt ℂ (fun y : ℂ × ℂ × ℂ ↦ y.1) x := differentiableAt_fst
  have h21 : DifferentiableAt ℂ (fun y : ℂ × ℂ × ℂ ↦ y.2.1) x :=
    differentiableAt_fst.comp x differentiableAt_snd
  have h22 : DifferentiableAt ℂ (fun y : ℂ × ℂ × ℂ ↦ y.2.2) x :=
    differentiableAt_snd.comp x differentiableAt_snd
  have hprod : DifferentiableAt ℂ (fun y : ℂ × ℂ × ℂ ↦ y.1 * y.2.1) x := h1.mul h21
  have heq : heisenbergSphereGraphingFunC2 =
      fun y : ℂ × ℂ × ℂ ↦ y.2.2 + (2 * Complex.I) * (y.1 * y.2.1) := by
    ext y; rw [heisenbergSphereGraphingFunC2_def, mul_assoc]
  rw [heq, dirDeriv_add v h22 (hprod.const_mul (2 * Complex.I)),
    dirDeriv_snd_snd_c3, dirDeriv_const_mul v (2 * Complex.I) hprod,
    dirDeriv_mul v h1 h21, dirDeriv_fst_c3, dirDeriv_snd_fst_c3]

@[simp]
lemma partialDerivC3_one_zero_zero_heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    partialDerivC3 1 0 0 heisenbergSphereGraphingFunC2 x = 2 * Complex.I * x.2.1 := by
  rw [partialDerivC3_one_zero_zero_eq, dirDeriv_heisenbergSphereGraphingFunC2]
  change (0 : ℂ) + 2 * Complex.I * (1 * x.2.1 + x.1 * 0) = 2 * Complex.I * x.2.1; ring

@[simp]
lemma partialDerivC3_zero_one_zero_heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    partialDerivC3 0 1 0 heisenbergSphereGraphingFunC2 x = 2 * Complex.I * x.1 := by
  rw [partialDerivC3_zero_one_zero_eq, dirDeriv_heisenbergSphereGraphingFunC2]
  change (0 : ℂ) + 2 * Complex.I * (0 * x.2.1 + x.1 * 1) = 2 * Complex.I * x.1; ring

@[simp]
lemma partialDerivC3_zero_zero_one_heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    partialDerivC3 0 0 1 heisenbergSphereGraphingFunC2 x = 1 := by
  rw [partialDerivC3_zero_zero_one_eq, dirDeriv_heisenbergSphereGraphingFunC2]
  change (1 : ℂ) + 2 * Complex.I * (0 * x.2.1 + x.1 * 0) = 1; ring

@[simp]
lemma partialDerivC3_one_one_zero_heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    partialDerivC3 1 1 0 heisenbergSphereGraphingFunC2 x = 2 * Complex.I := by
  rw [partialDerivC3_one_one_zero_eq]
  have hfun : dirDeriv ℂ dirZBar heisenbergSphereGraphingFunC2 =
      fun y : ℂ × ℂ × ℂ ↦ (2 * Complex.I) * y.1 :=
    funext partialDerivC3_zero_one_zero_heisenbergSphereGraphingFunC2
  rw [hfun, dirDeriv_const_mul dirZ (2 * Complex.I) differentiableAt_fst, dirDeriv_fst_c3]
  change 2 * Complex.I * (1 : ℂ) = 2 * Complex.I; ring

@[simp]
lemma partialDerivC3_one_zero_one_heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    partialDerivC3 1 0 1 heisenbergSphereGraphingFunC2 x = 0 := by
  rw [partialDerivC3_one_zero_one_eq]
  have hfun : dirDeriv ℂ dirWBar heisenbergSphereGraphingFunC2 = fun _ ↦ (1 : ℂ) :=
    funext partialDerivC3_zero_zero_one_heisenbergSphereGraphingFunC2
  rw [hfun, dirDeriv_const]

/-- The scalar Segre--Levi determinant of `heisenbergSphereGraphingFunC2` equals $-2i$
everywhere. -/
@[simp]
theorem leviDetC2_heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    leviDetC2 heisenbergSphereGraphingFunC2 x = -2 * Complex.I := by
  rw [leviDetC2_eq]; simp

/-- `heisenbergSphereGraphingFunC2` is Segre--Levi nondegenerate at every point of
$\mathbb{C}^3$. -/
theorem isLeviNondegenerateC2At_heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    IsLeviNondegenerateC2At heisenbergSphereGraphingFunC2 x := by
  rw [isLeviNondegenerateC2At_iff, leviDetC2_heisenbergSphereGraphingFunC2]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

/-- The identically zero graphing function on $\mathbb{C}^3$ is nowhere Segre--Levi
nondegenerate. -/
theorem not_isLeviNondegenerateC2At_zero (x : ℂ × ℂ × ℂ) :
    ¬IsLeviNondegenerateC2At (fun _ ↦ 0) x := by
  rw [isLeviNondegenerateC2At_iff, not_not, leviDetC2_eq, partialDerivC3_zero_one_zero_eq,
    partialDerivC3_zero_zero_one_eq]
  simp

end LeviC2

/-! ### Part 2: Bundled `(n + 1) × (n + 1)` Segre--Levi Matrix and Determinant -/

section LeviCn1

open Matrix Finset Filter
open scoped Topology

section Defs

variable (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)

/-- Bundled $(n + 1) \times (n + 1)$ Segre--Levi matrix $L_n(\Theta)(x)$: row $0$ consists of
$\Theta_{\underline{t}_\mu}(x)$ and row $k + 1$ consists of $\Theta_{z_k \underline{t}_\mu}(x)$. -/
@[expose] noncomputable def leviMatrixCn1 (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i μ ↦ Fin.cases (partialDerivTBarCn1 μ Θ x)
    (fun k ↦ partialDerivZCn1 k (partialDerivTBarCn1 μ Θ) x) i

lemma leviMatrixCn1_def (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviMatrixCn1 n Θ x = Matrix.of fun i μ ↦ Fin.cases (partialDerivTBarCn1 μ Θ x)
      (fun k ↦ partialDerivZCn1 k (partialDerivTBarCn1 μ Θ) x) i := rfl

@[simp] lemma leviMatrixCn1_zero (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) (μ : Fin (n + 1)) :
    leviMatrixCn1 n Θ x 0 μ = partialDerivTBarCn1 μ Θ x := rfl

@[simp] lemma leviMatrixCn1_succ (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) (k : Fin n)
    (μ : Fin (n + 1)) :
    leviMatrixCn1 n Θ x k.succ μ = partialDerivZCn1 k (partialDerivTBarCn1 μ Θ) x := rfl

/-- Bundled $(n + 1) \times (n + 1)$ Segre--Levi determinant $\Delta_n(\Theta)(x) =
\det(L_n(\Theta)(x))$. -/
@[expose] noncomputable def leviDetCn1 (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : ℂ :=
  (leviMatrixCn1 n Θ x).det

lemma leviDetCn1_def (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviDetCn1 n Θ x = (leviMatrixCn1 n Θ x).det := rfl

/-- Bundled Segre--Levi nondegeneracy of $\Theta$ at $x$: `leviDetCn1 n Θ x ≠ 0`. -/
@[expose] def IsLeviNondegenerateCn1At (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : Prop :=
  leviDetCn1 n Θ x ≠ 0

/-- Invertibility characterization of bundled Segre--Levi nondegeneracy. -/
theorem isUnit_leviMatrixCn1_iff_isLeviNondegenerateCn1At (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsUnit (leviMatrixCn1 n Θ x) ↔ IsLeviNondegenerateCn1At n Θ x := by
  rw [Matrix.isUnit_iff_isUnit_det, ← leviDetCn1_def, isUnit_iff_ne_zero]; rfl

@[simp] lemma leviMatrixCn1_recenterGraphingFun (p x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviMatrixCn1 n (recenterGraphingFun Θ p) x = leviMatrixCn1 n Θ (x + p) := by
  ext i μ; refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp

lemma leviMatrixCn1_recenterGraphingFun_zero (p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviMatrixCn1 n (recenterGraphingFun Θ p) 0 = leviMatrixCn1 n Θ p := by
  rw [leviMatrixCn1_recenterGraphingFun, zero_add]

/-- Translation invariance of `leviDetCn1` under recentering. -/
@[simp] theorem leviDetCn1_recenterGraphingFun (p x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviDetCn1 n (recenterGraphingFun Θ p) x = leviDetCn1 n Θ (x + p) := by
  rw [leviDetCn1_def, leviMatrixCn1_recenterGraphingFun, ← leviDetCn1_def]

/-- Evaluation at $0$ of `leviDetCn1 n` on the recentered graphing function equals
`leviDetCn1 n Θ p`. -/
theorem leviDetCn1_recenterGraphingFun_zero (p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviDetCn1 n (recenterGraphingFun Θ p) 0 = leviDetCn1 n Θ p := by
  rw [leviDetCn1_recenterGraphingFun, zero_add]

theorem isLeviNondegenerateCn1At_recenterGraphingFun_zero_iff
    (p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsLeviNondegenerateCn1At n (recenterGraphingFun Θ p) 0 ↔ IsLeviNondegenerateCn1At n Θ p := by
  change leviDetCn1 n (recenterGraphingFun Θ p) 0 ≠ 0 ↔ leviDetCn1 n Θ p ≠ 0
  rw [leviDetCn1_recenterGraphingFun_zero]

end Defs

private lemma analyticAt_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun y ↦ A y i j) x) :
    AnalyticAt ℂ (fun y ↦ (A y).det) x := by
  have hdet : (fun y ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, A y (σ i) i :=
    funext fun y ↦ by
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hA (σ i) i)

section Analytic

variable {n : ℕ} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}

@[simp] lemma isLeviNondegenerateCn1At_iff {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)} :
    IsLeviNondegenerateCn1At n Θ x ↔ leviDetCn1 n Θ x ≠ 0 := Iff.rfl

@[fun_prop] lemma analyticAt_leviMatrixCn1_entry {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (hΘ : AnalyticAt ℂ Θ x) (i μ : Fin (n + 1)) :
    AnalyticAt ℂ (fun y ↦ leviMatrixCn1 n Θ y i μ) x := by
  refine Fin.cases (analyticAt_partialDerivTBarCn1 hΘ μ) (fun k ↦ ?_) i
  exact analyticAt_partialDerivZCn1 (analyticAt_partialDerivTBarCn1 hΘ μ) k

@[fun_prop] lemma analyticAt_leviDetCn1 {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (hΘ : AnalyticAt ℂ Θ x) : AnalyticAt ℂ (leviDetCn1 n Θ) x :=
  analyticAt_matrix_det fun i μ ↦ analyticAt_leviMatrixCn1_entry hΘ i μ

@[fun_prop] lemma analyticOnNhd_leviDetCn1 {U : Set ((Fin n → ℂ) × (Fin (n + 1) → ℂ))}
    (hΘ : AnalyticOnNhd ℂ Θ U) : AnalyticOnNhd ℂ (leviDetCn1 n Θ) U :=
  fun _ hx ↦ analyticAt_leviDetCn1 (hΘ _ hx)

lemma eventually_isLeviNondegenerateCn1At {p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (hΘ : AnalyticAt ℂ Θ p) (hp : IsLeviNondegenerateCn1At n Θ p) :
    ∀ᶠ x in 𝓝 p, IsLeviNondegenerateCn1At n Θ x :=
  (analyticAt_leviDetCn1 hΘ).continuousAt.eventually_ne hp

end Analytic

section Heisenberg

variable (n k : ℕ)

private lemma projFst_diffAt (j : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    DifferentiableAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.1 j) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).comp
    (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ))).differentiableAt

private lemma projSnd_diffAt (ν : Fin (n + 1)) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    DifferentiableAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.2 ν) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) ν).comp
    (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ))).differentiableAt

private lemma differentiableAt_heisenbergTerm (j : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    DifferentiableAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
      heisenbergSign k j * q.1 j * q.2 (Fin.castSucc j)) x :=
  ((projFst_diffAt n j x).const_mul (heisenbergSign k j)).mul
    (projSnd_diffAt n (Fin.castSucc j) x)

private lemma partialDerivTBarCn1_heisenbergGraphingFunTBar_eq (μ : Fin (n + 1))
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivTBarCn1 μ (heisenbergGraphingFunTBar n k) x =
      (dirTBarCn1 μ).2 (Fin.last n) + 2 * Complex.I *
        ∑ j : Fin n, heisenbergSign k j * x.1 j * (dirTBarCn1 μ).2 (Fin.castSucc j) := by
  have hfun : heisenbergGraphingFunTBar n k = fun q ↦ q.2 (Fin.last n) +
      2 * Complex.I * ∑ j : Fin n, heisenbergSign k j * q.1 j * q.2 (Fin.castSucc j) :=
    funext (heisenbergGraphingFunTBar_def n k)
  have hsum_diff : DifferentiableAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
      ∑ j : Fin n, heisenbergSign k j * q.1 j * q.2 (Fin.castSucc j)) x :=
    DifferentiableAt.fun_sum fun j _ ↦ differentiableAt_heisenbergTerm n k j x
  rw [partialDerivTBarCn1_def, hfun,
    dirDeriv_add (dirTBarCn1 μ) (projSnd_diffAt n (Fin.last n) x)
      (hsum_diff.const_mul (2 * Complex.I)),
    dirDeriv_snd_apply_cn1, dirDeriv_const_mul (dirTBarCn1 μ) (2 * Complex.I) hsum_diff,
    dirDeriv_finset_sum (dirTBarCn1 μ) Finset.univ
      (fun j _ ↦ differentiableAt_heisenbergTerm n k j x)]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := projFst_diffAt n j x
  rw [dirDeriv_mul (dirTBarCn1 μ) (h1.const_mul (heisenbergSign k j))
      (projSnd_diffAt n (Fin.castSucc j) x),
    dirDeriv_const_mul (dirTBarCn1 μ) (heisenbergSign k j) h1,
    dirDeriv_fst_apply_cn1, dirDeriv_snd_apply_cn1]
  simp

@[simp] lemma partialDerivTBarCn1_last_heisenbergGraphingFunTBar
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivTBarCn1 (Fin.last n) (heisenbergGraphingFunTBar n k) x = 1 := by
  rw [partialDerivTBarCn1_heisenbergGraphingFunTBar_eq]; simp

@[simp] lemma partialDerivTBarCn1_castSucc_heisenbergGraphingFunTBar (m : Fin n)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivTBarCn1 (Fin.castSucc m) (heisenbergGraphingFunTBar n k) x =
      2 * Complex.I * heisenbergSign k m * x.1 m := by
  rw [partialDerivTBarCn1_heisenbergGraphingFunTBar_eq]
  have hlast : (dirTBarCn1 (Fin.castSucc m)).2 (Fin.last n) = 0 := by simp
  have hsum : (∑ j : Fin n, heisenbergSign k j * x.1 j *
      (dirTBarCn1 (Fin.castSucc m)).2 (Fin.castSucc j)) = heisenbergSign k m * x.1 m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; simp [Pi.single_eq_of_ne (Fin.castSucc_inj.not.mpr hjm)]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  rw [hlast, hsum, zero_add]; ring

@[simp] lemma partialDerivZCn1_partialDerivTBarCn1_last_heisenbergGraphingFunTBar
    (i : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivZCn1 i
      (partialDerivTBarCn1 (Fin.last n) (heisenbergGraphingFunTBar n k)) x = 0 := by
  have hfun : partialDerivTBarCn1 (Fin.last n) (heisenbergGraphingFunTBar n k) = fun _ ↦ 1 :=
    funext (partialDerivTBarCn1_last_heisenbergGraphingFunTBar n k)
  rw [partialDerivZCn1_def, hfun, dirDeriv_const]

@[simp] lemma partialDerivZCn1_partialDerivTBarCn1_castSucc_heisenbergGraphingFunTBar
    (i m : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivZCn1 i
      (partialDerivTBarCn1 (Fin.castSucc m) (heisenbergGraphingFunTBar n k)) x =
      if i = m then 2 * Complex.I * heisenbergSign k m else 0 := by
  have hfun : partialDerivTBarCn1 (Fin.castSucc m) (heisenbergGraphingFunTBar n k) =
      fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ (2 * Complex.I * heisenbergSign k m) * y.1 m :=
    funext (partialDerivTBarCn1_castSucc_heisenbergGraphingFunTBar n k m)
  rw [partialDerivZCn1_def, hfun, dirDeriv_const_mul (dirZCn1 i)
    (2 * Complex.I * heisenbergSign k m) (projFst_diffAt n m x), dirDeriv_fst_apply_cn1]
  by_cases him : i = m
  · subst him; simp
  · simp [him]

private lemma submatrix_leviMatrixCn1_heisenbergGraphingFunTBar
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    (leviMatrixCn1 n (heisenbergGraphingFunTBar n k) x).submatrix Fin.succ Fin.castSucc =
      Matrix.diagonal (fun m : Fin n ↦ 2 * Complex.I * heisenbergSign k m) := by
  ext i m
  simp only [Matrix.submatrix_apply, leviMatrixCn1_succ,
    partialDerivZCn1_partialDerivTBarCn1_castSucc_heisenbergGraphingFunTBar, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

/-- Closed-form formula for `leviDetCn1` on `heisenbergGraphingFunTBar n k`:
$\Delta_n(\Theta_{n, k})(x) = (-1)^n \prod_{j=0}^{n-1} (2i \epsilon_{k, j})$. -/
theorem leviDetCn1_heisenbergGraphingFunTBar (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviDetCn1 n (heisenbergGraphingFunTBar n k) x =
      (-1 : ℂ) ^ n * ∏ j : Fin n, (2 * Complex.I * heisenbergSign k j) := by
  rw [leviDetCn1_def, Matrix.det_succ_column _ (Fin.last n), Fin.sum_univ_succ]
  have hrest : (∑ i : Fin n, (-1 : ℂ) ^ ((i.succ : ℕ) + (Fin.last n : ℕ)) *
        leviMatrixCn1 n (heisenbergGraphingFunTBar n k) x i.succ (Fin.last n) *
        ((leviMatrixCn1 n (heisenbergGraphingFunTBar n k) x).submatrix
          i.succ.succAbove (Fin.last n).succAbove).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hrest, add_zero, Fin.val_zero, zero_add, Fin.val_last,
    leviMatrixCn1_zero, partialDerivTBarCn1_last_heisenbergGraphingFunTBar, mul_one,
    Fin.succAbove_zero, Fin.succAbove_last,
    submatrix_leviMatrixCn1_heisenbergGraphingFunTBar, Matrix.det_diagonal]

/-- `heisenbergGraphingFunTBar n k` is Segre--Levi nondegenerate at every point. -/
theorem isLeviNondegenerateCn1At_heisenbergGraphingFunTBar
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsLeviNondegenerateCn1At n (heisenbergGraphingFunTBar n k) x := by
  rw [isLeviNondegenerateCn1At_iff, leviDetCn1_heisenbergGraphingFunTBar]
  refine mul_ne_zero (pow_ne_zero n (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (heisenbergSign_ne_zero k j)

end Heisenberg

/-- The identically zero bundled graphing function is nowhere Segre--Levi nondegenerate. -/
theorem not_isLeviNondegenerateCn1At_zero (n : ℕ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    ¬IsLeviNondegenerateCn1At n (fun _ ↦ 0) x := by
  rw [isLeviNondegenerateCn1At_iff, not_not, leviDetCn1_def]
  have hzero : leviMatrixCn1 n (fun _ ↦ 0) x = 0 := by
    ext i μ
    have hconst : partialDerivTBarCn1 μ
        (fun _ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ (0 : ℂ)) = fun _ ↦ 0 :=
      funext fun y ↦ by rw [partialDerivTBarCn1_def, dirDeriv_const]
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [leviMatrixCn1_zero, hconst]; rfl
    · rw [leviMatrixCn1_succ, hconst, partialDerivZCn1_def, dirDeriv_const]; rfl
  rw [hzero, Matrix.det_zero]

end LeviCn1

/-! ### Part 3: Canonical `n = 1` Equivalence Between Bundled and Scalar Coordinates -/

section EquivFinOneGraphArg

open Set Filter
open scoped Topology

/-- Continuous $\mathbb{C}$-linear equivalence identifying bundled $n = 1$ complexified graphing
coordinates $(\mathrm{Fin}\, 1 \to \mathbb{C}) \times (\mathrm{Fin}\, 2 \to \mathbb{C})$ with
scalar coordinates $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$. -/
@[expose] def equivFinOneGraphArg : ((Fin 1 → ℂ) × (Fin 2 → ℂ)) ≃L[ℂ] (ℂ × ℂ × ℂ) where
  toFun x := (x.1 0, x.2 0, x.2 1)
  invFun y := (fun _ ↦ y.1, Fin.cases y.2.1 (fun _ ↦ y.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Prod.ext (funext fun j ↦ by fin_cases j; rfl)
    (funext fun μ ↦ by fin_cases μ <;> rfl)
  right_inv _ := rfl
  continuous_toFun := ((continuous_apply 0).comp continuous_fst).prodMk
    (((continuous_apply 0).comp continuous_snd).prodMk ((continuous_apply 1).comp continuous_snd))
  continuous_invFun := (continuous_pi fun _ ↦ continuous_fst).prodMk
    (continuous_pi fun μ ↦ by
      fin_cases μ
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd)

@[simp]
theorem equivFinOneGraphArg_apply (x : (Fin 1 → ℂ) × (Fin 2 → ℂ)) :
    equivFinOneGraphArg x = (x.1 0, x.2 0, x.2 1) := rfl

@[simp]
theorem equivFinOneGraphArg_symm_fst (y : ℂ × ℂ × ℂ) (j : Fin 1) :
    (equivFinOneGraphArg.symm y).1 j = y.1 := rfl

@[simp]
theorem equivFinOneGraphArg_symm_snd_zero (y : ℂ × ℂ × ℂ) :
    (equivFinOneGraphArg.symm y).2 0 = y.2.1 := rfl

@[simp]
theorem equivFinOneGraphArg_symm_snd_one (y : ℂ × ℂ × ℂ) :
    (equivFinOneGraphArg.symm y).2 1 = y.2.2 := rfl

/-- `equivFinOneGraphArg` intertwines `conjTBar 1` with `conjPtC2 ∘ equivFinOneCn1`. -/
theorem equivFinOneGraphArg_conjTBar (p : (Fin 1 → ℂ) × ℂ) :
    equivFinOneGraphArg (conjTBar 1 p) = conjPtC2 (equivFinOneCn1 p) := by
  have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [equivFinOneGraphArg_apply, h0, h1, conjTBar_snd_castSucc, conjTBar_snd_last]
  rfl

/-- `equivFinOneCn1` identifies `graphedHypersurfaceTBar 1` with `graphedHypersurface`. -/
theorem equivFinOneCn1_mem_graphedHypersurface_iff {Θ : ℂ × ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    {p : (Fin 1 → ℂ) × ℂ} :
    equivFinOneCn1 p ∈ graphedHypersurface Θ U ↔
      p ∈ graphedHypersurfaceTBar 1 (Θ ∘ equivFinOneGraphArg) (equivFinOneCn1 ⁻¹' U) := by
  rw [mem_graphedHypersurface_iff, mem_graphedHypersurfaceTBar_iff, mem_preimage,
    Function.comp_apply, equivFinOneGraphArg_conjTBar, equivFinOneCn1_apply]
  rfl

/-- Image of `graphedHypersurfaceTBar 1` under `equivFinOneCn1` equals `graphedHypersurface`. -/
theorem equivFinOneCn1_image_graphedHypersurfaceTBar (Θ : ℂ × ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) :
    equivFinOneCn1 '' graphedHypersurfaceTBar 1 (Θ ∘ equivFinOneGraphArg) (equivFinOneCn1 ⁻¹' U) =
      graphedHypersurface Θ U := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact equivFinOneCn1_mem_graphedHypersurface_iff.mpr hp
  · intro hq
    exact ⟨equivFinOneCn1.symm q,
      equivFinOneCn1_mem_graphedHypersurface_iff.mp (by simpa using hq),
      equivFinOneCn1.apply_symm_apply q⟩

/-- Scalar and bundled intrinsic reality conditions match under `equivFinOneGraphArg`. -/
theorem isRealGraphingFunCn1At_one_comp_equivFinOneGraphArg_iff {Θ : ℂ × ℂ × ℂ → ℂ}
    {x : (Fin 1 → ℂ) × (Fin 2 → ℂ)} :
    IsRealGraphingFunCn1At 1 (Θ ∘ equivFinOneGraphArg) x ↔
      IsRealGraphingFunC2At Θ (equivFinOneGraphArg x) := by
  rw [isRealGraphingFunCn1At_iff, isRealGraphingFunC2At_iff]
  have hfun : (fun z : (Fin 1 → ℂ) × (Fin 2 → ℂ) ↦
      conjGraphingFunCn1 1 (Θ ∘ equivFinOneGraphArg)
        (fun j ↦ z.2 (Fin.castSucc j), Fin.snoc z.1 ((Θ ∘ equivFinOneGraphArg) z))) =
      fun z ↦ conjGraphingFunC2 Θ
        ((equivFinOneGraphArg z).2.1, (equivFinOneGraphArg z).1, Θ (equivFinOneGraphArg z)) := by
    ext z
    have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    simp only [conjGraphingFunCn1_def, Function.comp_apply, equivFinOneGraphArg_apply,
      conjGraphingFunC2_def, h0, h1, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hfun]
  have hrhs : (fun z : (Fin 1 → ℂ) × (Fin 2 → ℂ) ↦ z.2 (Fin.last 1)) =
      fun z ↦ (equivFinOneGraphArg z).2.2 := rfl
  rw [hrhs]
  have ht : Tendsto equivFinOneGraphArg.symm (𝓝 (equivFinOneGraphArg x)) (𝓝 x) := by
    have ht0 := equivFinOneGraphArg.symm.continuous.tendsto (equivFinOneGraphArg x)
    rwa [equivFinOneGraphArg.symm_apply_apply] at ht0
  exact ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_tendsto ht,
    fun h ↦ h.comp_tendsto equivFinOneGraphArg.continuousAt⟩

lemma dirDeriv_comp_equivFinOneGraphArg (Θ : ℂ × ℂ × ℂ → ℂ)
    (v x : (Fin 1 → ℂ) × (Fin 2 → ℂ)) :
    dirDeriv ℂ v (Θ ∘ equivFinOneGraphArg) x =
      dirDeriv ℂ (equivFinOneGraphArg v) Θ (equivFinOneGraphArg x) := by
  rw [dirDeriv_def, equivFinOneGraphArg.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ← dirDeriv_def]
  rfl

/-- Under `equivFinOneGraphArg`, the $n = 1$ bundled Segre--Levi matrix coincides identically with
the scalar $2 \times 2$ Segre--Levi matrix `leviMatrixC2`. -/
@[simp]
theorem leviMatrixCn1_one_comp_equivFinOneGraphArg (Θ : ℂ × ℂ × ℂ → ℂ)
    (x : (Fin 1 → ℂ) × (Fin 2 → ℂ)) :
    leviMatrixCn1 1 (Θ ∘ equivFinOneGraphArg) x = leviMatrixC2 Θ (equivFinOneGraphArg x) := by
  have hz : equivFinOneGraphArg (dirZCn1 0) = dirZ := by
    rw [equivFinOneGraphArg_apply, dirZ_def]; simp
  have hzb : equivFinOneGraphArg (dirTBarCn1 0) = dirZBar := by
    rw [equivFinOneGraphArg_apply, dirZBar_def]; simp
  have hwb : equivFinOneGraphArg (dirTBarCn1 1) = dirWBar := by
    rw [equivFinOneGraphArg_apply, dirWBar_def]; simp
  have ht0 : partialDerivTBarCn1 0 (Θ ∘ equivFinOneGraphArg) =
      (partialDerivC3 0 1 0 Θ) ∘ equivFinOneGraphArg := by
    ext y
    rw [partialDerivTBarCn1_def, dirDeriv_comp_equivFinOneGraphArg, hzb,
      partialDerivC3_zero_one_zero_eq, Function.comp_apply]
  have ht1 : partialDerivTBarCn1 1 (Θ ∘ equivFinOneGraphArg) =
      (partialDerivC3 0 0 1 Θ) ∘ equivFinOneGraphArg := by
    ext y
    rw [partialDerivTBarCn1_def, dirDeriv_comp_equivFinOneGraphArg, hwb,
      partialDerivC3_zero_zero_one_eq, Function.comp_apply]
  ext i μ
  fin_cases i <;> fin_cases μ
  · change partialDerivTBarCn1 0 (Θ ∘ equivFinOneGraphArg) x =
      partialDerivC3 0 1 0 Θ (equivFinOneGraphArg x)
    rw [ht0, Function.comp_apply]
  · change partialDerivTBarCn1 1 (Θ ∘ equivFinOneGraphArg) x =
      partialDerivC3 0 0 1 Θ (equivFinOneGraphArg x)
    rw [ht1, Function.comp_apply]
  · change partialDerivZCn1 0 (partialDerivTBarCn1 0 (Θ ∘ equivFinOneGraphArg)) x =
      partialDerivC3 1 1 0 Θ (equivFinOneGraphArg x)
    rw [ht0, partialDerivZCn1_def, dirDeriv_comp_equivFinOneGraphArg, hz,
      partialDerivC3_one_one_zero_eq, partialDerivC3_zero_one_zero_eq]
  · change partialDerivZCn1 0 (partialDerivTBarCn1 1 (Θ ∘ equivFinOneGraphArg)) x =
      partialDerivC3 1 0 1 Θ (equivFinOneGraphArg x)
    rw [ht1, partialDerivZCn1_def, dirDeriv_comp_equivFinOneGraphArg, hz,
      partialDerivC3_one_zero_one_eq, partialDerivC3_zero_zero_one_eq]

/-- Under `equivFinOneGraphArg`, `leviDetCn1 1` coincides identically with `leviDetC2`. -/
@[simp]
theorem leviDetCn1_one_comp_equivFinOneGraphArg (Θ : ℂ × ℂ × ℂ → ℂ)
    (x : (Fin 1 → ℂ) × (Fin 2 → ℂ)) :
    leviDetCn1 1 (Θ ∘ equivFinOneGraphArg) x = leviDetC2 Θ (equivFinOneGraphArg x) := by
  rw [leviDetCn1_def, leviMatrixCn1_one_comp_equivFinOneGraphArg, ← leviDetC2_def]

/-- Under `equivFinOneGraphArg`, `IsLeviNondegenerateCn1At 1` coincides with
`IsLeviNondegenerateC2At`. -/
theorem isLeviNondegenerateCn1At_one_comp_equivFinOneGraphArg_iff (Θ : ℂ × ℂ × ℂ → ℂ)
    (x : (Fin 1 → ℂ) × (Fin 2 → ℂ)) :
    IsLeviNondegenerateCn1At 1 (Θ ∘ equivFinOneGraphArg) x ↔
      IsLeviNondegenerateC2At Θ (equivFinOneGraphArg x) := by
  rw [isLeviNondegenerateCn1At_iff, isLeviNondegenerateC2At_iff,
    leviDetCn1_one_comp_equivFinOneGraphArg]

end EquivFinOneGraphArg

end

end TauCeti
