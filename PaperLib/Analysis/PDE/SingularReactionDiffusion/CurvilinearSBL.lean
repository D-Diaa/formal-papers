/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.Analysis.PDE.SingularReactionDiffusion.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Admissible Real-Analytic Curvilinear Quadrilateral Meshes and Spectral Boundary Layer Spaces

Formalizes Melenk and Schwab's curvilinear quadrilateral mesh conditions `(M1)`--`(M3)` (1998,
Section 3.1, Definition 3.1), the two-regime conforming Spectral Boundary Layer ($hp$-FEM) space
$\mathcal{S}_0^p(\Delta_{\mathrm{BL}}(\lambda, p))$, and standard Lean axioms algebraic and exact
polynomial reproduction properties:

1. **Reference square, vertices, edges, and tensor-product bivariate polynomials $Q_p$**:
   `refUnitSquare2D`, `refOpenSquare2D`, `refQuadCorners2D`, `refQuadEdge2D`, `evalBivarPoly`,
   `MemTensorQp2D`, `bivarPDerivX`, `bivarPDerivY`, `planarJacMatrix`, `planarInvJacGrad`, and
   `sblSplitCoord`.
2. **Admissible real-analytic curvilinear quadrilateral meshes**:
   `IsAdmissibleCurvilinearQuadMesh2D` capturing real-analytic bounded planar domains, smooth
   real-analytic injective element maps with $|\det D M_i| \ge c_{\det} > 0$, interior disjointness
   inside $\Omega$, exact coverage $\overline{\Omega} = \bigcup_i M_i([0, 1]^2)$, boundary
   dichotomy, and full shared-corner / affine shared-edge compatibility `(M2)`.
3. **Two-regime conforming SBL space and theorems (under standard Lean axioms)**:
   `IsConformingSBLZeroRep2D`, vector-space closure (`zero_isConformingSBLZeroRep2D`,
   `isConformingSBLZeroRep2D_add`, `isConformingSBLZeroRep2D_smul`), and exact $Q_{p_0}$ polynomial
   reproduction with zero $W^{1,\infty}$ error across all $p \ge p_0$
   (`exact_qp_reproduction_curvilinear_sbl`).

## Main definitions

* `PaperLib.PDE.refUnitSquare2D`, `PaperLib.PDE.refOpenSquare2D`, `PaperLib.PDE.refQuadCorners2D`,
  `PaperLib.PDE.refQuadEdge2D`
* `PaperLib.PDE.evalBivarPoly`, `PaperLib.PDE.MemTensorQp2D`, `PaperLib.PDE.bivarPDerivX`,
  `PaperLib.PDE.bivarPDerivY`
* `PaperLib.PDE.planarJacMatrix`, `PaperLib.PDE.planarInvJacGrad`, `PaperLib.PDE.sblSplitCoord`
* `PaperLib.PDE.IsAdmissibleCurvilinearQuadMesh2D`, `PaperLib.PDE.IsConformingSBLZeroRep2D`

## Main results

* `PaperLib.PDE.zero_isConformingSBLZeroRep2D`, `PaperLib.PDE.isConformingSBLZeroRep2D_add`,
  `PaperLib.PDE.isConformingSBLZeroRep2D_smul`, `PaperLib.PDE.exact_qp_reproduction_curvilinear_sbl`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602` (Section 3.1, Definition 3.1).
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.

## Tags

singular perturbation, reaction-diffusion, hp-FEM, curvilinear mesh, spectral boundary layer
-/

public section

noncomputable section

namespace PaperLib.PDE

open MvPolynomial Set
open scoped ContDiff

/-! ### 1. Reference Square Geometry, Tensor Polynomials $Q_p$, and Planar Jacobians -/

/-- Closed reference square $\widehat{S} = [0, 1]^2 \subset \mathbb{R}^2$. -/
@[expose]
def refUnitSquare2D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

lemma refUnitSquare2D_def : refUnitSquare2D = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := rfl

@[simp] lemma mem_refUnitSquare2D {pt : ℝ × ℝ} :
    pt ∈ refUnitSquare2D ↔ pt.1 ∈ Icc (0 : ℝ) 1 ∧ pt.2 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Open reference square $(0, 1)^2 \subset \mathbb{R}^2$. -/
@[expose]
def refOpenSquare2D : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

lemma refOpenSquare2D_def : refOpenSquare2D = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := rfl

@[simp] lemma mem_refOpenSquare2D {pt : ℝ × ℝ} :
    pt ∈ refOpenSquare2D ↔ pt.1 ∈ Ioo (0 : ℝ) 1 ∧ pt.2 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- Four corner vertices $\{0, 1\}^2$ of the reference square $\widehat{S}$. -/
@[expose]
def refQuadCorners2D : Set (ℝ × ℝ) := ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)

lemma refQuadCorners2D_def : refQuadCorners2D = ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ) := rfl

@[simp] lemma mem_refQuadCorners2D {pt : ℝ × ℝ} :
    pt ∈ refQuadCorners2D ↔ (pt.1 = 0 ∨ pt.1 = 1) ∧ (pt.2 = 0 ∨ pt.2 = 1) := by
  simp [refQuadCorners2D]

/-- Four oriented boundary edges $\gamma_e : [0, 1] \to \partial\widehat{S}$ of the reference
square: $\gamma_0(s) = (0, s)$, $\gamma_1(s) = (1, s)$, $\gamma_2(s) = (s, 0)$, and
$\gamma_3(s) = (s, 1)$. -/
@[expose]
def refQuadEdge2D : Fin 4 → ℝ → ℝ × ℝ
  | ⟨0, _⟩, s => (0, s)
  | ⟨1, _⟩, s => (1, s)
  | ⟨2, _⟩, s => (s, 0)
  | ⟨3, _⟩, s => (s, 1)

@[simp] lemma refQuadEdge2D_zero (s : ℝ) : refQuadEdge2D 0 s = (0, s) := rfl

@[simp] lemma refQuadEdge2D_one (s : ℝ) : refQuadEdge2D 1 s = (1, s) := rfl

@[simp] lemma refQuadEdge2D_two (s : ℝ) : refQuadEdge2D 2 s = (s, 0) := rfl

@[simp] lemma refQuadEdge2D_three (s : ℝ) : refQuadEdge2D 3 s = (s, 1) := rfl

lemma refQuadEdge2D_mem_refUnitSquare2D (e : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    refQuadEdge2D e s ∈ refUnitSquare2D := by
  rcases hs with ⟨hs0, hs1⟩
  fin_cases e <;> simp [hs0, hs1]

/-- Pointwise evaluation of a bivariate polynomial $q \in \mathbb{R}[X_0, X_1]$ at $(x, y)$. -/
@[expose]
def evalBivarPoly (q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  MvPolynomial.eval ![x, y] q

lemma evalBivarPoly_def (q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    evalBivarPoly q x y = MvPolynomial.eval ![x, y] q := rfl

/-- Membership in the tensor-product polynomial space $Q_p$ (coordinate degree $\le p$ in each
variable separately). -/
@[expose]
def MemTensorQp2D (p : ℕ) (q : MvPolynomial (Fin 2) ℝ) : Prop :=
  q.degreeOf 0 ≤ p ∧ q.degreeOf 1 ≤ p

/-- Characterization of membership in $Q_p$ via coordinate degree bounds in $X_0$ and $X_1$. -/
lemma memTensorQp2D_iff {p : ℕ} {q : MvPolynomial (Fin 2) ℝ} :
    MemTensorQp2D p q ↔ q.degreeOf 0 ≤ p ∧ q.degreeOf 1 ≤ p := Iff.rfl

/-- Algebraic partial derivative $\partial_x q$ of $q \in \mathbb{R}[X_0, X_1]$. -/
@[expose]
def bivarPDerivX (q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.pderiv 0 q

lemma bivarPDerivX_def (q : MvPolynomial (Fin 2) ℝ) :
    bivarPDerivX q = MvPolynomial.pderiv 0 q := rfl

/-- Algebraic partial derivative $\partial_y q$ of $q \in \mathbb{R}[X_0, X_1]$. -/
@[expose]
def bivarPDerivY (q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.pderiv 1 q

lemma bivarPDerivY_def (q : MvPolynomial (Fin 2) ℝ) :
    bivarPDerivY q = MvPolynomial.pderiv 1 q := rfl

section BivarPolyAPI

variable (c : ℝ) (q q₁ q₂ : MvPolynomial (Fin 2) ℝ) (x y : ℝ)

@[simp] lemma evalBivarPoly_zero : evalBivarPoly 0 x y = 0 := by simp [evalBivarPoly]

@[simp] lemma evalBivarPoly_add :
    evalBivarPoly (q₁ + q₂) x y = evalBivarPoly q₁ x y + evalBivarPoly q₂ x y := by
  simp [evalBivarPoly]

@[simp] lemma evalBivarPoly_sub :
    evalBivarPoly (q₁ - q₂) x y = evalBivarPoly q₁ x y - evalBivarPoly q₂ x y := by
  simp [evalBivarPoly]

@[simp] lemma evalBivarPoly_smul :
    evalBivarPoly (c • q) x y = c * evalBivarPoly q x y := by
  simp [evalBivarPoly, smul_eq_C_mul]

@[simp] lemma bivarPDerivX_zero : bivarPDerivX 0 = 0 := by simp [bivarPDerivX]

@[simp] lemma bivarPDerivY_zero : bivarPDerivY 0 = 0 := by simp [bivarPDerivY]

/-- The zero polynomial belongs to $Q_p$ for every degree $p \in \mathbb{N}$. -/
@[simp] lemma memTensorQp2D_zero (p : ℕ) : MemTensorQp2D p 0 := ⟨by simp, by simp⟩

lemma memTensorQp2D_mono {p₁ p₂ : ℕ} (hle : p₁ ≤ p₂) {q : MvPolynomial (Fin 2) ℝ}
    (hq : MemTensorQp2D p₁ q) : MemTensorQp2D p₂ q :=
  ⟨hq.1.trans hle, hq.2.trans hle⟩

lemma memTensorQp2D_add {p : ℕ} {q₁ q₂ : MvPolynomial (Fin 2) ℝ}
    (h₁ : MemTensorQp2D p q₁) (h₂ : MemTensorQp2D p q₂) : MemTensorQp2D p (q₁ + q₂) :=
  ⟨(degreeOf_add_le 0 _ _).trans (max_le h₁.1 h₂.1),
    (degreeOf_add_le 1 _ _).trans (max_le h₁.2 h₂.2)⟩

lemma memTensorQp2D_smul {p : ℕ} (c : ℝ) {q : MvPolynomial (Fin 2) ℝ}
    (hq : MemTensorQp2D p q) : MemTensorQp2D p (c • q) := by
  rw [MemTensorQp2D, smul_eq_C_mul]
  exact ⟨(degreeOf_mul_le 0 _ _).trans (by simpa using hq.1),
    (degreeOf_mul_le 1 _ _).trans (by simpa using hq.2)⟩

private lemma hasDerivAt_evalBivarPoly_fst (q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    HasDerivAt (fun t ↦ evalBivarPoly q t y) (evalBivarPoly (bivarPDerivX q) x y) x := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa [evalBivarPoly, bivarPDerivX] using hasDerivAt_const x a
  | add p₁ p₂ ih₁ ih₂ =>
    simpa [evalBivarPoly, bivarPDerivX, map_add] using ih₁.fun_add ih₂
  | mul_X p i ih =>
    fin_cases i
    · have hprod : HasDerivAt (fun t ↦ evalBivarPoly p t y * t) _ x :=
        ih.fun_mul (hasDerivAt_id x)
      simpa [evalBivarPoly, bivarPDerivX] using
        hprod.congr_deriv (by simp [evalBivarPoly, bivarPDerivX]; ring)
    · have hprod : HasDerivAt (fun t ↦ evalBivarPoly p t y * y) _ x := ih.mul_const y
      simpa [evalBivarPoly, bivarPDerivX] using
        hprod.congr_deriv (by simp [evalBivarPoly, bivarPDerivX]; ring)

private lemma hasDerivAt_evalBivarPoly_snd (q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    HasDerivAt (fun t ↦ evalBivarPoly q x t) (evalBivarPoly (bivarPDerivY q) x y) y := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa [evalBivarPoly, bivarPDerivY] using hasDerivAt_const y a
  | add p₁ p₂ ih₁ ih₂ =>
    simpa [evalBivarPoly, bivarPDerivY, map_add] using ih₁.fun_add ih₂
  | mul_X p i ih =>
    fin_cases i
    · have hprod : HasDerivAt (fun t ↦ evalBivarPoly p x t * x) _ y := ih.mul_const x
      simpa [evalBivarPoly, bivarPDerivY] using
        hprod.congr_deriv (by simp [evalBivarPoly, bivarPDerivY]; ring)
    · have hprod : HasDerivAt (fun t ↦ evalBivarPoly p x t * t) _ y :=
        ih.fun_mul (hasDerivAt_id y)
      simpa [evalBivarPoly, bivarPDerivY] using
        hprod.congr_deriv (by simp [evalBivarPoly, bivarPDerivY]; ring)

lemma planarPartialX_evalBivarPoly :
    planarPartialX (fun pt ↦ evalBivarPoly q pt.1 pt.2) x y =
      evalBivarPoly (bivarPDerivX q) x y :=
  (hasDerivAt_evalBivarPoly_fst q x y).deriv

lemma planarPartialY_evalBivarPoly :
    planarPartialY (fun pt ↦ evalBivarPoly q pt.1 pt.2) x y =
      evalBivarPoly (bivarPDerivY q) x y :=
  (hasDerivAt_evalBivarPoly_snd q x y).deriv

end BivarPolyAPI

/-- Planar $2 \times 2$ Jacobian matrix $D M(x, y)$ of $M : \mathbb{R}^2 \to \mathbb{R}^2$. -/
@[expose]
def planarJacMatrix (M : ℝ × ℝ → ℝ × ℝ) (pt : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then
      if c = 0 then planarPartialX (Prod.fst ∘ M) pt.1 pt.2
      else planarPartialY (Prod.fst ∘ M) pt.1 pt.2
    else
      if c = 0 then planarPartialX (Prod.snd ∘ M) pt.1 pt.2
      else planarPartialY (Prod.snd ∘ M) pt.1 pt.2

lemma planarJacMatrix_def (M : ℝ × ℝ → ℝ × ℝ) (pt : ℝ × ℝ) :
    planarJacMatrix M pt = Matrix.of fun r c ↦
      if r = 0 then
        if c = 0 then planarPartialX (Prod.fst ∘ M) pt.1 pt.2
        else planarPartialY (Prod.fst ∘ M) pt.1 pt.2
      else
        if c = 0 then planarPartialX (Prod.snd ∘ M) pt.1 pt.2
        else planarPartialY (Prod.snd ∘ M) pt.1 pt.2 := rfl

@[simp] lemma planarJacMatrix_zero_zero (M : ℝ × ℝ → ℝ × ℝ) (pt : ℝ × ℝ) :
    planarJacMatrix M pt 0 0 = planarPartialX (Prod.fst ∘ M) pt.1 pt.2 := rfl

@[simp] lemma planarJacMatrix_zero_one (M : ℝ × ℝ → ℝ × ℝ) (pt : ℝ × ℝ) :
    planarJacMatrix M pt 0 1 = planarPartialY (Prod.fst ∘ M) pt.1 pt.2 := rfl

@[simp] lemma planarJacMatrix_one_zero (M : ℝ × ℝ → ℝ × ℝ) (pt : ℝ × ℝ) :
    planarJacMatrix M pt 1 0 = planarPartialX (Prod.snd ∘ M) pt.1 pt.2 := rfl

@[simp] lemma planarJacMatrix_one_one (M : ℝ × ℝ → ℝ × ℝ) (pt : ℝ × ℝ) :
    planarJacMatrix M pt 1 1 = planarPartialY (Prod.snd ∘ M) pt.1 pt.2 := rfl

/-- Physical-gradient action $J_{\mathrm{inv}}^T (g_x, g_y)^T$ for an inverse Jacobian matrix
$J_{\mathrm{inv}}$. -/
@[expose]
def planarInvJacGrad (Jinv : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : ℝ) : ℝ × ℝ :=
  (Jinv 0 0 * gx + Jinv 1 0 * gy, Jinv 0 1 * gx + Jinv 1 1 * gy)

lemma planarInvJacGrad_def (Jinv : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : ℝ) :
    planarInvJacGrad Jinv gx gy =
      (Jinv 0 0 * gx + Jinv 1 0 * gy, Jinv 0 1 * gx + Jinv 1 1 * gy) := rfl

@[simp] lemma planarInvJacGrad_fst (Jinv : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : ℝ) :
    (planarInvJacGrad Jinv gx gy).1 = Jinv 0 0 * gx + Jinv 1 0 * gy := rfl

@[simp] lemma planarInvJacGrad_snd (Jinv : Matrix (Fin 2) (Fin 2) ℝ) (gx gy : ℝ) :
    (planarInvJacGrad Jinv gx gy).2 = Jinv 0 1 * gx + Jinv 1 1 * gy := rfl

@[simp] lemma planarInvJacGrad_zero (Jinv : Matrix (Fin 2) (Fin 2) ℝ) :
    planarInvJacGrad Jinv 0 0 = (0, 0) := by
  simp [planarInvJacGrad]

/-- Spectral Boundary Layer splitting coordinate $\xi = \min(\lambda p \varepsilon, 1/2)$. -/
@[expose]
def sblSplitCoord (lam : ℝ) (p : ℕ) (ε : ℝ) : ℝ :=
  min (lam * (p : ℝ) * ε) (1 / 2)

lemma sblSplitCoord_def (lam : ℝ) (p : ℕ) (ε : ℝ) :
    sblSplitCoord lam p ε = min (lam * (p : ℝ) * ε) (1 / 2) := rfl

/-! ### 2. Admissible Curvilinear Quadrilateral Meshes and Two-Regime SBL Space -/

/-- **Melenk--Schwab admissible curvilinear quadrilateral mesh** of a real-analytic bounded planar
domain $\Omega \subset \mathbb{R}^2$ with $n$ boundary elements and $n_{\mathrm{int}}$ interior
elements. -/
@[expose]
def IsAdmissibleCurvilinearQuadMesh2D (n n_int : ℕ) (Ω : Set (ℝ × ℝ))
    (elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ) : Prop :=
  IsAnalyticBoundedDomain2D Ω ∧
  (∃ C_M > 0, ∃ γ_M > 0, ∃ c_det > 0,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (elemMap i)) ∧
    (∀ i, InjOn (elemMap i) refUnitSquare2D) ∧
    (∀ i (α₁ α₂ : ℕ), ∀ pt ∈ refUnitSquare2D,
      |planarIteratedPartial α₁ α₂ (Prod.fst ∘ elemMap i) pt.1 pt.2| ≤
        C_M * ((α₁.factorial * α₂.factorial : ℕ) : ℝ) * γ_M ^ (α₁ + α₂) ∧
      |planarIteratedPartial α₁ α₂ (Prod.snd ∘ elemMap i) pt.1 pt.2| ≤
        C_M * ((α₁.factorial * α₂.factorial : ℕ) : ℝ) * γ_M ^ (α₁ + α₂)) ∧
    (∀ i, ∀ pt ∈ refUnitSquare2D, c_det ≤ |(planarJacMatrix (elemMap i) pt).det|)) ∧
  (∀ i, elemMap i '' refOpenSquare2D ⊆ Ω) ∧
  (∀ i₁ i₂, i₁ ≠ i₂ →
    Disjoint (elemMap i₁ '' refOpenSquare2D) (elemMap i₂ '' refOpenSquare2D)) ∧
  closure Ω = (⋃ i, elemMap i '' refUnitSquare2D) ∧
  (∀ k : Fin n,
    (elemMap (Fin.castAdd n_int k) '' refUnitSquare2D) ∩ frontier Ω =
      elemMap (Fin.castAdd n_int k) '' ({0} ×ˢ Icc (0 : ℝ) 1)) ∧
  (∀ j : Fin n_int,
    Disjoint (elemMap (Fin.natAdd n j) '' refUnitSquare2D) (frontier Ω)) ∧
  (∀ i₁ i₂, i₁ ≠ i₂ →
    let S₁ := elemMap i₁ '' refUnitSquare2D
    let S₂ := elemMap i₂ '' refUnitSquare2D
    S₁ ∩ S₂ = ∅ ∨
    (∃ c₁ ∈ refQuadCorners2D, ∃ c₂ ∈ refQuadCorners2D,
      elemMap i₁ c₁ = elemMap i₂ c₂ ∧ S₁ ∩ S₂ = {elemMap i₁ c₁}) ∨
    (∃ e₁ e₂ : Fin 4,
      S₁ ∩ S₂ = elemMap i₁ '' (refQuadEdge2D e₁ '' Icc (0 : ℝ) 1) ∧
      ((∀ s ∈ Icc (0 : ℝ) 1, elemMap i₁ (refQuadEdge2D e₁ s) = elemMap i₂ (refQuadEdge2D e₂ s)) ∨
       (∀ s ∈ Icc (0 : ℝ) 1,
         elemMap i₁ (refQuadEdge2D e₁ s) = elemMap i₂ (refQuadEdge2D e₂ (1 - s)))))) ∧
  (∀ k₁ k₂ : Fin n, ∀ pt₁ ∈ refUnitSquare2D, ∀ pt₂ ∈ refUnitSquare2D,
    elemMap (Fin.castAdd n_int k₁) pt₁ = elemMap (Fin.castAdd n_int k₂) pt₂ →
      pt₁.1 = pt₂.1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
        elemMap (Fin.castAdd n_int k₁) (x, pt₁.2) = elemMap (Fin.castAdd n_int k₂) (x, pt₂.2)) ∧
  (∀ (k : Fin n) (j : Fin n_int), ∀ pt₁ ∈ refUnitSquare2D, ∀ pt₂ ∈ refUnitSquare2D,
    elemMap (Fin.castAdd n_int k) pt₁ = elemMap (Fin.natAdd n j) pt₂ → pt₁.1 = 1)

lemma isAdmissibleCurvilinearQuadMesh2D_iff {n n_int : ℕ} {Ω : Set (ℝ × ℝ)}
    {elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ} :
    IsAdmissibleCurvilinearQuadMesh2D n n_int Ω elemMap ↔
      IsAnalyticBoundedDomain2D Ω ∧
      (∃ C_M > 0, ∃ γ_M > 0, ∃ c_det > 0,
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (elemMap i)) ∧
        (∀ i, InjOn (elemMap i) refUnitSquare2D) ∧
        (∀ i (α₁ α₂ : ℕ), ∀ pt ∈ refUnitSquare2D,
          |planarIteratedPartial α₁ α₂ (Prod.fst ∘ elemMap i) pt.1 pt.2| ≤
            C_M * ((α₁.factorial * α₂.factorial : ℕ) : ℝ) * γ_M ^ (α₁ + α₂) ∧
          |planarIteratedPartial α₁ α₂ (Prod.snd ∘ elemMap i) pt.1 pt.2| ≤
            C_M * ((α₁.factorial * α₂.factorial : ℕ) : ℝ) * γ_M ^ (α₁ + α₂)) ∧
        (∀ i, ∀ pt ∈ refUnitSquare2D, c_det ≤ |(planarJacMatrix (elemMap i) pt).det|)) ∧
      (∀ i, elemMap i '' refOpenSquare2D ⊆ Ω) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ →
        Disjoint (elemMap i₁ '' refOpenSquare2D) (elemMap i₂ '' refOpenSquare2D)) ∧
      closure Ω = (⋃ i, elemMap i '' refUnitSquare2D) ∧
      (∀ k : Fin n,
        (elemMap (Fin.castAdd n_int k) '' refUnitSquare2D) ∩ frontier Ω =
          elemMap (Fin.castAdd n_int k) '' ({0} ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ j : Fin n_int,
        Disjoint (elemMap (Fin.natAdd n j) '' refUnitSquare2D) (frontier Ω)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ →
        let S₁ := elemMap i₁ '' refUnitSquare2D
        let S₂ := elemMap i₂ '' refUnitSquare2D
        S₁ ∩ S₂ = ∅ ∨
        (∃ c₁ ∈ refQuadCorners2D, ∃ c₂ ∈ refQuadCorners2D,
          elemMap i₁ c₁ = elemMap i₂ c₂ ∧ S₁ ∩ S₂ = {elemMap i₁ c₁}) ∨
        (∃ e₁ e₂ : Fin 4,
          S₁ ∩ S₂ = elemMap i₁ '' (refQuadEdge2D e₁ '' Icc (0 : ℝ) 1) ∧
          ((∀ s ∈ Icc (0 : ℝ) 1,
              elemMap i₁ (refQuadEdge2D e₁ s) = elemMap i₂ (refQuadEdge2D e₂ s)) ∨
           (∀ s ∈ Icc (0 : ℝ) 1,
              elemMap i₁ (refQuadEdge2D e₁ s) = elemMap i₂ (refQuadEdge2D e₂ (1 - s)))))) ∧
      (∀ k₁ k₂ : Fin n, ∀ pt₁ ∈ refUnitSquare2D, ∀ pt₂ ∈ refUnitSquare2D,
        elemMap (Fin.castAdd n_int k₁) pt₁ = elemMap (Fin.castAdd n_int k₂) pt₂ →
          pt₁.1 = pt₂.1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
            elemMap (Fin.castAdd n_int k₁) (x, pt₁.2) = elemMap (Fin.castAdd n_int k₂) (x, pt₂.2)) ∧
      (∀ (k : Fin n) (j : Fin n_int), ∀ pt₁ ∈ refUnitSquare2D, ∀ pt₂ ∈ refUnitSquare2D,
        elemMap (Fin.castAdd n_int k) pt₁ = elemMap (Fin.natAdd n j) pt₂ → pt₁.1 = 1) := Iff.rfl

/-- Membership predicate for the two-regime globally $C^0$-conforming Spectral Boundary Layer space
$\mathcal{S}_0^p(\Delta_{\mathrm{BL}}(\lambda, p))$ with homogeneous Dirichlet boundary conditions
on $\partial\Omega$. -/
@[expose]
def IsConformingSBLZeroRep2D {n n_int : ℕ}
    (elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ) (lam : ℝ) (p : ℕ) (ε : ℝ)
    (qNeed qReg : Fin n → MvPolynomial (Fin 2) ℝ)
    (qInt : Fin n_int → MvPolynomial (Fin 2) ℝ)
    (u_h : ℝ × ℝ → ℝ) : Prop :=
  let ξ := sblSplitCoord lam p ε
  (∀ k, MemTensorQp2D p (qNeed k)) ∧
  (∀ k, MemTensorQp2D p (qReg k)) ∧
  (∀ j, MemTensorQp2D p (qInt j)) ∧
  (1 / 2 ≤ lam * (p : ℝ) * ε → ∀ k, qNeed k = qReg k) ∧
  (∀ k y, evalBivarPoly (qNeed k) ξ y = evalBivarPoly (qReg k) ξ y) ∧
  (∀ k y, evalBivarPoly (qNeed k) 0 y = 0) ∧
  (∀ k, ∀ pt ∈ Icc (0 : ℝ) ξ ×ˢ Icc (0 : ℝ) 1,
    u_h (elemMap (Fin.castAdd n_int k) pt) = evalBivarPoly (qNeed k) pt.1 pt.2) ∧
  (∀ k, ∀ pt ∈ Icc ξ 1 ×ˢ Icc (0 : ℝ) 1,
    u_h (elemMap (Fin.castAdd n_int k) pt) = evalBivarPoly (qReg k) pt.1 pt.2) ∧
  (∀ j, ∀ pt ∈ refUnitSquare2D,
    u_h (elemMap (Fin.natAdd n j) pt) = evalBivarPoly (qInt j) pt.1 pt.2)

lemma isConformingSBLZeroRep2D_iff {n n_int : ℕ}
    {elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ} {lam : ℝ} {p : ℕ} {ε : ℝ}
    {qNeed qReg : Fin n → MvPolynomial (Fin 2) ℝ}
    {qInt : Fin n_int → MvPolynomial (Fin 2) ℝ} {u_h : ℝ × ℝ → ℝ} :
    IsConformingSBLZeroRep2D elemMap lam p ε qNeed qReg qInt u_h ↔
      let ξ := sblSplitCoord lam p ε
      (∀ k, MemTensorQp2D p (qNeed k)) ∧ (∀ k, MemTensorQp2D p (qReg k)) ∧
      (∀ j, MemTensorQp2D p (qInt j)) ∧
      (1 / 2 ≤ lam * (p : ℝ) * ε → ∀ k, qNeed k = qReg k) ∧
      (∀ k y, evalBivarPoly (qNeed k) ξ y = evalBivarPoly (qReg k) ξ y) ∧
      (∀ k y, evalBivarPoly (qNeed k) 0 y = 0) ∧
      (∀ k, ∀ pt ∈ Icc (0 : ℝ) ξ ×ˢ Icc (0 : ℝ) 1,
        u_h (elemMap (Fin.castAdd n_int k) pt) = evalBivarPoly (qNeed k) pt.1 pt.2) ∧
      (∀ k, ∀ pt ∈ Icc ξ 1 ×ˢ Icc (0 : ℝ) 1,
        u_h (elemMap (Fin.castAdd n_int k) pt) = evalBivarPoly (qReg k) pt.1 pt.2) ∧
      (∀ j, ∀ pt ∈ refUnitSquare2D,
        u_h (elemMap (Fin.natAdd n j) pt) = evalBivarPoly (qInt j) pt.1 pt.2) := Iff.rfl

/-! ### 3. Closure and Exact $Q_{p_0}$ Polynomial Reproduction (under standard Lean axioms)-/

/-- The zero representation belongs to $\mathcal{S}_0^p(\Delta_{\mathrm{BL}}(\lambda, p))$ for all
parameters $\lambda, p, \varepsilon$. -/
theorem zero_isConformingSBLZeroRep2D {n n_int : ℕ}
    (elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ) (lam : ℝ) (p : ℕ) (ε : ℝ) :
    IsConformingSBLZeroRep2D elemMap lam p ε (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨fun _ ↦ memTensorQp2D_zero p, fun _ ↦ memTensorQp2D_zero p, fun _ ↦ memTensorQp2D_zero p,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ evalBivarPoly_zero 0 _,
    fun _ _ _ ↦ (evalBivarPoly_zero _ _).symm,
    fun _ _ _ ↦ (evalBivarPoly_zero _ _).symm,
    fun _ _ _ ↦ (evalBivarPoly_zero _ _).symm⟩

/-- $\mathcal{S}_0^p(\Delta_{\mathrm{BL}}(\lambda, p))$ is closed under addition. -/
theorem isConformingSBLZeroRep2D_add {n n_int : ℕ}
    {elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ} {lam : ℝ} {p : ℕ} {ε : ℝ}
    {qN₁ qR₁ qN₂ qR₂ : Fin n → MvPolynomial (Fin 2) ℝ}
    {qI₁ qI₂ : Fin n_int → MvPolynomial (Fin 2) ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (h₁ : IsConformingSBLZeroRep2D elemMap lam p ε qN₁ qR₁ qI₁ u₁)
    (h₂ : IsConformingSBLZeroRep2D elemMap lam p ε qN₂ qR₂ qI₂ u₂) :
    IsConformingSBLZeroRep2D elemMap lam p ε (qN₁ + qN₂) (qR₁ + qR₂) (qI₁ + qI₂) (u₁ + u₂) := by
  rcases h₁ with ⟨hN₁, hR₁, hI₁, hreg₁, hxi₁, h0₁, huN₁, huR₁, huI₁⟩
  rcases h₂ with ⟨hN₂, hR₂, hI₂, hreg₂, hxi₂, h0₂, huN₂, huR₂, huI₂⟩
  refine ⟨fun k ↦ memTensorQp2D_add (hN₁ k) (hN₂ k),
    fun k ↦ memTensorQp2D_add (hR₁ k) (hR₂ k),
    fun j ↦ memTensorQp2D_add (hI₁ j) (hI₂ j),
    fun hge k ↦ by simp [hreg₁ hge k, hreg₂ hge k],
    fun k y ↦ by simp [hxi₁ k y, hxi₂ k y],
    fun k y ↦ by simp [h0₁ k y, h0₂ k y],
    fun k pt hpt ↦ by simp [huN₁ k pt hpt, huN₂ k pt hpt],
    fun k pt hpt ↦ by simp [huR₁ k pt hpt, huR₂ k pt hpt],
    fun j pt hpt ↦ by simp [huI₁ j pt hpt, huI₂ j pt hpt]⟩

/-- $\mathcal{S}_0^p(\Delta_{\mathrm{BL}}(\lambda, p))$ is closed under real scalar
multiplication. -/
theorem isConformingSBLZeroRep2D_smul {n n_int : ℕ}
    {elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ} {lam : ℝ} {p : ℕ} {ε : ℝ} (c : ℝ)
    {qN qR : Fin n → MvPolynomial (Fin 2) ℝ} {qI : Fin n_int → MvPolynomial (Fin 2) ℝ}
    {u : ℝ × ℝ → ℝ}
    (h : IsConformingSBLZeroRep2D elemMap lam p ε qN qR qI u) :
    IsConformingSBLZeroRep2D elemMap lam p ε (c • qN) (c • qR) (c • qI) (c • u) := by
  rcases h with ⟨hN, hR, hI, hreg, hxi, h0, huN, huR, huI⟩
  refine ⟨fun k ↦ memTensorQp2D_smul c (hN k),
    fun k ↦ memTensorQp2D_smul c (hR k),
    fun j ↦ memTensorQp2D_smul c (hI j),
    fun hge k ↦ by simp [hreg hge k],
    fun k y ↦ by simp [hxi k y],
    fun k y ↦ by simp [h0 k y],
    fun k pt hpt ↦ by simp [huN k pt hpt],
    fun k pt hpt ↦ by simp [huR k pt hpt],
    fun j pt hpt ↦ by simp [huI j pt hpt]⟩

/-- **Exact $Q_{p_0}$ polynomial reproduction on $\Delta_{\mathrm{BL}}(\lambda, p)$ (under standard
  Lean axioms)**:
any coarse $C^0$-compatible piecewise-$Q_{p_0}$ function $u_{\mathrm{poly}}$ vanishing on the
boundary edges $x = 0$ belongs to $\mathcal{S}_0^p(\Delta_{\mathrm{BL}}(\lambda, p))$ for every
$p \ge p_0$, $\lambda > 0$, and $\varepsilon > 0$, with identically zero pointwise error on
$[0, 1]^2$ and identically zero physical-gradient pullback error on $(0, 1)^2$ across all needle,
regular, and interior elements. -/
theorem exact_qp_reproduction_curvilinear_sbl {n n_int p₀ p : ℕ} (hpp₀ : p₀ ≤ p)
    (elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (qCoarse : Fin (n + n_int) → MvPolynomial (Fin 2) ℝ) (u_poly : ℝ × ℝ → ℝ)
    (hdeg : ∀ i, MemTensorQp2D p₀ (qCoarse i))
    (hbdy0 : ∀ k : Fin n, ∀ y : ℝ, evalBivarPoly (qCoarse (Fin.castAdd n_int k)) 0 y = 0)
    (hrealize : ∀ i, ∀ pt ∈ refUnitSquare2D,
      u_poly (elemMap i pt) = evalBivarPoly (qCoarse i) pt.1 pt.2) :
    ∃ (qNeed qReg : Fin n → MvPolynomial (Fin 2) ℝ) (qInt : Fin n_int → MvPolynomial (Fin 2) ℝ),
      IsConformingSBLZeroRep2D elemMap lam p ε qNeed qReg qInt u_poly ∧
      (∀ k, ∀ pt ∈ refUnitSquare2D,
        |(u_poly ∘ elemMap (Fin.castAdd n_int k)) pt - evalBivarPoly (qNeed k) pt.1 pt.2| = 0 ∧
        |(u_poly ∘ elemMap (Fin.castAdd n_int k)) pt - evalBivarPoly (qReg k) pt.1 pt.2| = 0) ∧
      (∀ j, ∀ pt ∈ refUnitSquare2D,
        |(u_poly ∘ elemMap (Fin.natAdd n j)) pt - evalBivarPoly (qInt j) pt.1 pt.2| = 0) ∧
      (∀ k, ∀ pt ∈ refOpenSquare2D,
        planarInvJacGrad (planarJacMatrix (elemMap (Fin.castAdd n_int k)) pt)⁻¹
          (planarPartialX (u_poly ∘ elemMap (Fin.castAdd n_int k)) pt.1 pt.2 -
            evalBivarPoly (bivarPDerivX (qNeed k)) pt.1 pt.2)
          (planarPartialY (u_poly ∘ elemMap (Fin.castAdd n_int k)) pt.1 pt.2 -
            evalBivarPoly (bivarPDerivY (qNeed k)) pt.1 pt.2) = (0, 0) ∧
        planarInvJacGrad (planarJacMatrix (elemMap (Fin.castAdd n_int k)) pt)⁻¹
          (planarPartialX (u_poly ∘ elemMap (Fin.castAdd n_int k)) pt.1 pt.2 -
            evalBivarPoly (bivarPDerivX (qReg k)) pt.1 pt.2)
          (planarPartialY (u_poly ∘ elemMap (Fin.castAdd n_int k)) pt.1 pt.2 -
            evalBivarPoly (bivarPDerivY (qReg k)) pt.1 pt.2) = (0, 0)) ∧
      (∀ j, ∀ pt ∈ refOpenSquare2D,
        planarInvJacGrad (planarJacMatrix (elemMap (Fin.natAdd n j)) pt)⁻¹
          (planarPartialX (u_poly ∘ elemMap (Fin.natAdd n j)) pt.1 pt.2 -
            evalBivarPoly (bivarPDerivX (qInt j)) pt.1 pt.2)
          (planarPartialY (u_poly ∘ elemMap (Fin.natAdd n j)) pt.1 pt.2 -
            evalBivarPoly (bivarPDerivY (qInt j)) pt.1 pt.2) = (0, 0)) := by
  let ξ := sblSplitCoord lam p ε
  have hξ0 : 0 ≤ ξ := le_min (by positivity) (by norm_num)
  have hξ1 : ξ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hgrad : ∀ i, ∀ pt ∈ refOpenSquare2D,
      planarInvJacGrad (planarJacMatrix (elemMap i) pt)⁻¹
        (planarPartialX (u_poly ∘ elemMap i) pt.1 pt.2 -
          evalBivarPoly (bivarPDerivX (qCoarse i)) pt.1 pt.2)
        (planarPartialY (u_poly ∘ elemMap i) pt.1 pt.2 -
          evalBivarPoly (bivarPDerivY (qCoarse i)) pt.1 pt.2) = (0, 0) := by
    intro i pt hin
    have hopen : IsOpen refOpenSquare2D := isOpen_Ioo.prod isOpen_Ioo
    have heq_nhd : (u_poly ∘ elemMap i) =ᶠ[nhds pt]
        fun q ↦ evalBivarPoly (qCoarse i) q.1 q.2 :=
      Filter.eventually_of_mem (hopen.mem_nhds hin) fun q hq ↦
        hrealize i q ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp heq_nhd
    have hpx : planarPartialX (u_poly ∘ elemMap i) pt.1 pt.2 =
        evalBivarPoly (bivarPDerivX (qCoarse i)) pt.1 pt.2 := by
      rw [planarPartialX_def, ← planarPartialX_evalBivarPoly, planarPartialX_def]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.ball_mem_nhds pt.1 hr] with s hs
      exact hball (s, pt.2) (by rw [Metric.mem_ball, Prod.dist_eq]; simpa using hs)
    have hpy : planarPartialY (u_poly ∘ elemMap i) pt.1 pt.2 =
        evalBivarPoly (bivarPDerivY (qCoarse i)) pt.1 pt.2 := by
      rw [planarPartialY_def, ← planarPartialY_evalBivarPoly, planarPartialY_def]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.ball_mem_nhds pt.2 hr] with t ht
      exact hball (pt.1, t) (by rw [Metric.mem_ball, Prod.dist_eq]; simpa using ht)
    simp [hpx, hpy]
  refine ⟨fun k ↦ qCoarse (Fin.castAdd n_int k),
    fun k ↦ qCoarse (Fin.castAdd n_int k),
    fun j ↦ qCoarse (Fin.natAdd n j), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun k ↦ memTensorQp2D_mono hpp₀ (hdeg _),
      fun k ↦ memTensorQp2D_mono hpp₀ (hdeg _),
      fun j ↦ memTensorQp2D_mono hpp₀ (hdeg _),
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, hbdy0,
      fun k pt hpt ↦ hrealize _ pt ⟨⟨hpt.1.1, hpt.1.2.trans hξ1⟩, hpt.2⟩,
      fun k pt hpt ↦ hrealize _ pt ⟨⟨hξ0.trans hpt.1.1, hpt.1.2⟩, hpt.2⟩,
      fun j pt hpt ↦ hrealize _ pt hpt⟩
  · exact fun k pt hpt ↦ by simp [Function.comp_apply, hrealize _ pt hpt]
  · exact fun j pt hpt ↦ by simp [Function.comp_apply, hrealize _ pt hpt]
  · exact fun k pt hin ↦ ⟨hgrad _ pt hin, hgrad _ pt hin⟩
  · exact fun j pt hin ↦ hgrad _ pt hin

end PaperLib.PDE
