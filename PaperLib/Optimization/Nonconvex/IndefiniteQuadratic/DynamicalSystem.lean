/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.IndefiniteQuadratic.Basic
public import PaperLib.Optimization.GameTheory.StrongPseudomonotonicity
public import PaperLib.Optimization.SteepestDescent.RootConvergence
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import PaperLib.Analysis.ODE.NagumoViability
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# DC Dynamical Systems, Implicit Regularized Maps, and Strongly Pseudomonotone Operators

This module develops:

1. **Explicit projected-gradient DC maps, iterations, and continuous dynamical systems**:
   - `PaperLib.Optimization.explicitDCAStep` and `PaperLib.Optimization.explicitDCASeq`:
     explicit DCA iteration `x^{k+1} = P_C(x^k - ρ⁻¹ • (Q x^k + q))` on `EuclideanSpace ℝ ι`.
   - `PaperLib.Optimization.explicitDCAField`, `PaperLib.Optimization.explicitDCATraj`: vector
     field `x ↦ η⁻¹ • (explicitDCAStep Q q C ρ x - x)`, global Lipschitz continuity, global $C^1$
     trajectory existence and uniqueness
     (`PaperLib.Optimization.eq_explicitDCATraj_of_hasDerivAt`), and forward flow invariance in
     `C` (`PaperLib.Optimization.explicitDCATraj_mem_of_mem`) for general (not necessarily
     symmetric) matrices `Q`.
2. **Regularized auxiliary quadratic subproblems and implicit DC dynamical systems**:
   - `PaperLib.Optimization.auxQuadObj`: auxiliary objective
     `x ↦ quadProgObjective Q q x + (ρ / 2) * ‖x - u‖ ^ 2`.
   - `PaperLib.Optimization.existsUnique_isMinOn_auxQuadObj`: unique global minimizer existence
     on nonempty closed convex sets whenever `-(Matrix.isHermitian_symPart Q).minEigenvalue < ρ`
     (and for symmetric `Q` when `-hQ.minEigenvalue < ρ`).
   - `PaperLib.Optimization.implicitDCAStep` and `PaperLib.Optimization.implicitDCASeq`:
     well-defined implicit DCA operator `F_C` with Lipschitz constant
     `ρ / (ρ + (Matrix.isHermitian_symPart Q).minEigenvalue)`
     (`PaperLib.Optimization.lipschitzWith_implicitDCAStep`).
   - `PaperLib.Optimization.implicitDCAField` and `PaperLib.Optimization.implicitDCATraj`:
     global $C^1$ trajectory existence, uniqueness, and forward flow invariance in `C`
     (`PaperLib.Optimization.implicitDCATraj_mem_of_mem`).
3. **Existential strong pseudomonotonicity and 1D affine classification**:
   - `PaperLib.Optimization.IsExStronglyPseudomonotoneOperatorOn`: existential strong
     pseudomonotonicity (`∃ γ > 0, PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn K γ F`)
     on subsets of real inner product spaces, positive scalar cone closure, pseudomonotonicity
     implication, and complete classification `(α + β > 0) ∨ (α - β > 0)` for 1D affine maps on
     `[-1, 1]`.
4. **Root-test characterization of R-linear convergence**:
   - `PaperLib.Optimization.convergesRLinearlyTo_iff_rpow_eventually_le`: characterization of
     `Optimization.ConvergesRLinearlyTo x xBar` via `∃ r < 1, ∀ᶠ k, ‖x k - xBar‖ ^ (1 / k) ≤ r`.

## Main definitions

- `PaperLib.Optimization.explicitDCAStep`, `PaperLib.Optimization.explicitDCASeq`,
  `PaperLib.Optimization.explicitDCAField`, `PaperLib.Optimization.explicitDCATraj`: explicit
  projected-gradient DCA step, iteration sequence, vector field, and global $C^1$ trajectory.
- `PaperLib.Optimization.auxQuadObj`, `PaperLib.Optimization.implicitDCAStep`,
  `PaperLib.Optimization.implicitDCASeq`, `PaperLib.Optimization.implicitDCAField`,
  `PaperLib.Optimization.implicitDCATraj`: auxiliary regularized quadratic objective, implicit
  DCA operator, iteration sequence, vector field, and global $C^1$ trajectory.
- `PaperLib.Optimization.IsExStronglyPseudomonotoneOperatorOn`: existential strong
  pseudomonotonicity predicate built on
  `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn`.

## Main results

- `PaperLib.Optimization.lipschitzWith_explicitDCAStep`,
  `PaperLib.Optimization.lipschitzWith_explicitDCAField`,
  `PaperLib.Optimization.hasDerivAt_explicitDCATraj`,
  `PaperLib.Optimization.eq_explicitDCATraj_of_hasDerivAt`,
  `PaperLib.Optimization.explicitDCATraj_mem_of_mem`: global Lipschitz continuity, uniqueness,
  and forward flow invariance for the explicit DCA system.
- `PaperLib.Optimization.existsUnique_isMinOn_auxQuadObj`,
  `PaperLib.Optimization.lipschitzWith_implicitDCAStep`,
  `PaperLib.Optimization.lipschitzWith_implicitDCAField`,
  `PaperLib.Optimization.hasDerivAt_implicitDCATraj`,
  `PaperLib.Optimization.eq_implicitDCATraj_of_hasDerivAt`,
  `PaperLib.Optimization.implicitDCATraj_mem_of_mem`: well-posedness, global Lipschitz
  continuity, uniqueness, and forward flow invariance for the implicit DCA system.
- `PaperLib.Optimization.IsExStronglyPseudomonotoneOperatorOn.smul`,
  `PaperLib.Optimization.IsExStronglyPseudomonotoneOperatorOn.isPseudoMonotoneOperatorOn`,
  `PaperLib.Optimization.isExStronglyPseudomonotone_affine_Icc_iff`: positive cone closure,
  pseudomonotonicity, and 1D affine classification for strongly pseudomonotone operators.
- `PaperLib.Optimization.convergesRLinearlyTo_iff_rpow_eventually_le`: root-test characterization
  of `Optimization.ConvergesRLinearlyTo`.

## References

- Hoai An Le Thi and Tao Pham Dinh, *Solving a Class of Linearly Constrained Indefinite
  Quadratic Problems by D.C. Algorithms*, Journal of Global Optimization, 1997,
  DOI `10.1023/a:1008288411710`.
- Tao Pham Dinh and Hoai An Le Thi, *Convex analysis approach to d.c. programming: Theory,
  Algorithm and Applications*, Acta Mathematica Vietnamica, 1997.
- Hoai An Le Thi and Tao Pham Dinh, *The DC (Difference of Convex Functions) Programming and
  DCA Revisited with DC Models of Real World Nonconvex Optimization Problems*, Annals of
  Operations Research, 2005, DOI `10.1007/s10479-004-5022-1`.
- Francisco Facchinei and Jong-Shi Pang, *Finite-Dimensional Variational Inequalities and
  Complementarity Problems*, Springer, 2004, DOI `10.1007/b97544`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix NNReal
open Optimization

namespace PaperLib.Optimization

section PrivateInnerHelpers

private lemma inner_toEuclideanLin_comm_of_isHermitian' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanLin M x, y⟫_ℝ = ⟪Matrix.toEuclideanLin M y, x⟫_ℝ := by
  have hsymm := Matrix.isHermitian_iff_isSymm.mp hM
  have h1 := quadProgObjective_sub_eq hsymm 0 x y
  have h2 := quadProgObjective_sub_eq hsymm 0 y x
  have h3 : ⟪y - x, Matrix.toEuclideanLin M (y - x)⟫_ℝ =
      ⟪x - y, Matrix.toEuclideanLin M (x - y)⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  simp only [quadProgObjective_apply, add_zero, inner_zero_left, inner_sub_right] at h1 h2
  have hxx := real_inner_comm x (Matrix.toEuclideanLin M x)
  have hyy := real_inner_comm y (Matrix.toEuclideanLin M y)
  linarith

end PrivateInnerHelpers

/-! ### 1. Explicit Projected-Gradient DCA Map and Dynamical System -/

section ExplicitDCA

/-- Explicit projected-gradient DCA iteration map
`x ↦ metricProj C (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q))`. -/
@[expose] noncomputable def explicitDCAStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  metricProj C (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q))

lemma explicitDCAStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    explicitDCAStep Q q C ρ x = metricProj C (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q)) :=
  rfl

/-- For nonempty closed convex `C`, `explicitDCAStep Q q C ρ x` belongs to `C`. -/
theorem explicitDCAStep_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (ρ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    explicitDCAStep Q q C ρ x ∈ C :=
  metricProj_mem hne hclosed hconv _

/-- Explicit DCA iteration sequence `x^{k+1} = explicitDCAStep Q q C ρ x^k` starting at `x0`. -/
@[expose] noncomputable def explicitDCASeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x0 : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x0
  | k + 1 => explicitDCAStep Q q C ρ (explicitDCASeq Q q C ρ x0 k)

@[simp]
lemma explicitDCASeq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x0 : EuclideanSpace ℝ ι) :
    explicitDCASeq Q q C ρ x0 0 = x0 :=
  rfl

@[simp]
lemma explicitDCASeq_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x0 : EuclideanSpace ℝ ι) (k : ℕ) :
    explicitDCASeq Q q C ρ x0 (k + 1) =
      explicitDCAStep Q q C ρ (explicitDCASeq Q q C ρ x0 k) :=
  rfl

/-- Every iterate of `explicitDCASeq` remains in `C` when `C` is nonempty closed convex and
`x0 ∈ C`. -/
theorem explicitDCASeq_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (ρ : ℝ)
    {x0 : EuclideanSpace ℝ ι} (hx0 : x0 ∈ C) (k : ℕ) :
    explicitDCASeq Q q C ρ x0 k ∈ C := by
  induction k with
  | zero => exact hx0
  | succ k _ => exact explicitDCAStep_mem Q q hne hclosed hconv ρ _

/-- The explicit DCA map `explicitDCAStep Q q C ρ` is globally Lipschitz. -/
theorem lipschitzWith_explicitDCAStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (explicitDCAStep Q q C ρ) := by
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.id - ρ⁻¹ • Matrix.toEuclideanLin Q
  have hLcont : Continuous L := L.continuous_of_finiteDimensional
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := ⟨L, hLcont⟩
  refine ⟨‖T‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hproj := (lipschitzWith_one_metricProj C).dist_le_mul
    (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q)) (y - ρ⁻¹ • (Matrix.toEuclideanLin Q y + q))
  have hdiff :
      (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q)) -
          (y - ρ⁻¹ • (Matrix.toEuclideanLin Q y + q)) =
        T (x - y) := by
    change _ = L (x - y)
    simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub, smul_add]
    abel
  have hTx : dist (T (x - y)) (T 0) ≤ ‖T‖₊ * dist (x - y) 0 := T.lipschitzWith.dist_le_mul (x - y) 0
  rw [map_zero, dist_zero_right, dist_zero_right, ← dist_eq_norm x y] at hTx
  have hproj' : dist (explicitDCAStep Q q C ρ x) (explicitDCAStep Q q C ρ y) ≤ ‖T (x - y)‖ := by
    have h1 := hproj
    rw [dist_eq_norm (x - _), hdiff] at h1
    simpa [explicitDCAStep_def] using h1
  exact hproj'.trans (by simpa [dist_eq_norm] using hTx)

/-- Vector field `x ↦ η⁻¹ • (explicitDCAStep Q q C ρ x - x)` for the explicit DCA dynamical
system. -/
@[expose] noncomputable def explicitDCAField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  η⁻¹ • (explicitDCAStep Q q C ρ x - x)

lemma explicitDCAField_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    (x : EuclideanSpace ℝ ι) :
    explicitDCAField Q q C ρ η x = η⁻¹ • (explicitDCAStep Q q C ρ x - x) :=
  rfl

/-- Global Lipschitz continuity of `explicitDCAField Q q C ρ η` for any matrix `Q` and set `C`. -/
theorem lipschitzWith_explicitDCAField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (explicitDCAField Q q C ρ η) := by
  obtain ⟨K₀, hK₀⟩ := lipschitzWith_explicitDCAStep Q q C ρ
  exact ⟨‖η⁻¹‖₊ * (K₀ + 1), (lipschitzWith_smul η⁻¹).comp (hK₀.sub LipschitzWith.id)⟩

/-- Global $C^1$ trajectory of the explicit DCA dynamical system starting at `x0`. -/
noncomputable def explicitDCATraj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    (x0 : EuclideanSpace ℝ ι) : ℝ → EuclideanSpace ℝ ι :=
  ODE.globalSolution (explicitDCAField Q q C ρ η)
    (lipschitzWith_explicitDCAField Q q C ρ η).choose_spec x0

@[simp]
theorem explicitDCATraj_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    (x0 : EuclideanSpace ℝ ι) :
    explicitDCATraj Q q C ρ η x0 0 = x0 :=
  ODE.globalSolution_zero _ _ x0

/-- `explicitDCATraj` is continuous on `ℝ`. -/
theorem continuous_explicitDCATraj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    (x0 : EuclideanSpace ℝ ι) :
    Continuous (explicitDCATraj Q q C ρ η x0) :=
  ODE.continuous_globalSolution_apply _ _ x0

/-- `explicitDCATraj` satisfies the explicit DCA differential equation at every `t ∈ ℝ`. -/
theorem hasDerivAt_explicitDCATraj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    (x0 : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (explicitDCATraj Q q C ρ η x0)
      (explicitDCAField Q q C ρ η (explicitDCATraj Q q C ρ η x0 t)) t :=
  ODE.hasDerivAt_globalSolution _ _ x0 t

/-- `explicitDCATraj` is continuously differentiable (`ContDiff ℝ 1`) on all of `ℝ`. -/
theorem contDiff_one_explicitDCATraj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    (x0 : EuclideanSpace ℝ ι) :
    ContDiff ℝ 1 (explicitDCATraj Q q C ρ η x0) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun t ↦
    (hasDerivAt_explicitDCATraj Q q C ρ η x0 t).hasFDerivAt.differentiableAt, ?_⟩
  let S : EuclideanSpace ℝ ι →L[ℝ] (ℝ →L[ℝ] EuclideanSpace ℝ ι) :=
    ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ ι) (1 : ℝ →L[ℝ] ℝ)
  have hfderiv :
      fderiv ℝ (explicitDCATraj Q q C ρ η x0) =
        fun t ↦ S (explicitDCAField Q q C ρ η
          (explicitDCATraj Q q C ρ η x0 t)) := by
    funext t
    exact (hasDerivAt_explicitDCATraj Q q C ρ η x0 t).hasFDerivAt.fderiv
  rw [hfderiv]
  exact S.continuous.comp
    ((lipschitzWith_explicitDCAField Q q C ρ η).choose_spec.continuous.comp
      (continuous_explicitDCATraj Q q C ρ η x0))

/-- Uniqueness of global solutions of the explicit DCA initial value problem on `ℝ`. -/
theorem eq_explicitDCATraj_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    {x0 : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ0 : γ 0 = x0)
    (hγ : ∀ t : ℝ, HasDerivAt γ (explicitDCAField Q q C ρ η (γ t)) t) :
    γ = explicitDCATraj Q q C ρ η x0 := by
  subst hγ0
  exact ODE.eq_globalSolution (explicitDCAField Q q C ρ η)
    (lipschitzWith_explicitDCAField Q q C ρ η).choose_spec hγ

/-- **Forward flow invariance of `C` for the explicit DCA dynamical system**: for any `x0 ∈ C`,
`ρ : ℝ`, and `η > 0`, `explicitDCATraj ... t ∈ C` for all `t ≥ 0`. -/
theorem explicitDCATraj_mem_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (ρ : ℝ) {η : ℝ} (hη : 0 < η)
    {x0 : EuclideanSpace ℝ ι} (hx0 : x0 ∈ C) {t : ℝ} (ht : 0 ≤ t) :
    explicitDCATraj Q q C ρ η x0 t ∈ C := by
  have htan : ∀ x ∈ C, explicitDCAField Q q C ρ η x ∈ tangentConeAt ℝ≥0 C x := by
    intro x hx
    rw [explicitDCAField_def]
    exact ODE.smul_mem_tangentConeAt
      (ODE.sub_mem_tangentConeAt_of_convex hconv hx
        (explicitDCAStep_mem Q q hne hclosed hconv ρ x))
      ⟨η⁻¹, inv_nonneg.mpr hη.le⟩
  exact ODE.nagumo_viability hclosed
    (lipschitzWith_explicitDCAField Q q C ρ η).choose_spec htan
    (by simpa [explicitDCATraj_zero] using hx0)
    (fun s _ ↦ hasDerivAt_explicitDCATraj Q q C ρ η x0 s)
    t ⟨ht, le_rfl⟩

end ExplicitDCA

/-! ### 2. Auxiliary Regularized QP and Implicit DCA Dynamical System -/

section ImplicitDCA

/-- Auxiliary quadratically regularized objective
`x ↦ quadProgObjective Q q x + (ρ / 2) * ‖x - u‖ ^ 2` for the implicit DCA subproblem. -/
@[expose] noncomputable def auxQuadObj {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (ρ : ℝ) (u x : EuclideanSpace ℝ ι) : ℝ :=
  quadProgObjective Q q x + (ρ / 2 : ℝ) * ‖x - u‖ ^ 2

@[grind =]
lemma auxQuadObj_apply {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (ρ : ℝ) (u x : EuclideanSpace ℝ ι) :
    auxQuadObj Q q ρ u x = quadProgObjective Q q x + (ρ / 2 : ℝ) * ‖x - u‖ ^ 2 :=
  rfl

/-- Exact second-order increment formula for `auxQuadObj Q q ρ u` in terms of
`Matrix.symPart Q`. -/
theorem auxQuadObj_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (ρ : ℝ) (u x y : EuclideanSpace ℝ ι) :
    auxQuadObj Q q ρ u y - auxQuadObj Q q ρ u x =
      ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x + q + ρ • (x - u), y - x⟫_ℝ +
        (1 / 2 : ℝ) *
          ⟪Matrix.toEuclideanLin (Matrix.symPart Q) (y - x) + ρ • (y - x), y - x⟫_ℝ := by
  have hQsym := Matrix.isHermitian_symPart Q
  have hsym := inner_toEuclideanLin_comm_of_isHermitian' hQsym x y
  have hqx : ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ =
      ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x, x⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_symPart]
  have hqy : ⟪y, Matrix.toEuclideanLin Q y⟫_ℝ =
      ⟪Matrix.toEuclideanLin (Matrix.symPart Q) y, y⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_symPart]
  have hux : ⟪u, x⟫_ℝ = ⟪x, u⟫_ℝ := real_inner_comm x u
  have huy : ⟪u, y⟫_ℝ = ⟪y, u⟫_ℝ := real_inner_comm y u
  have hxy : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
  simp only [auxQuadObj_apply, quadProgObjective_apply, hqx, hqy, ← real_inner_self_eq_norm_sq]
  simp only [map_sub, inner_add_left, inner_sub_left, inner_sub_right, inner_smul_left,
    starRingEnd_apply, star_trivial, hsym, hux, huy, hxy]
  ring

private lemma existsUnique_vi_auxQuad {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (u : EuclideanSpace ℝ ι) :
    ∃! xStar : EuclideanSpace ℝ ι,
      _root_.GameTheory.IsVariationalInequalitySol C
        (fun x ↦ Matrix.toEuclideanLin (Matrix.symPart Q) x + q + ρ • (x - u)) xStar := by
  set μ : ℝ := ρ + (Matrix.isHermitian_symPart Q).minEigenvalue
  have hμ : 0 < μ := by dsimp [μ]; linarith
  let G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x ↦ Matrix.toEuclideanLin (Matrix.symPart Q) x + q + ρ • (x - u)
  have hG_sm : _root_.GameTheory.IsStronglyMonotoneOperatorOn C μ G := by
    intro x _ y _
    have hdiff :
        G x - G y =
          Matrix.toEuclideanLin (Matrix.symPart Q) (x - y) + ρ • (x - y) := by
      simp only [G, map_sub, smul_sub]
      abel
    rw [hdiff]
    exact symPart_add_smul_inner_ge Q ρ (x - y)
  let L0Lin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanLin (Matrix.symPart Q) + ρ • LinearMap.id
  let L0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    ⟨L0Lin, L0Lin.continuous_of_finiteDimensional⟩
  have hG_lip : ∀ x ∈ C, ∀ y ∈ C, ‖G x - G y‖ ≤ max μ ‖L0‖ * ‖x - y‖ := by
    intro x _ y _
    have hsub : G x - G y = L0 (x - y) := by
      change G x - G y = L0Lin (x - y)
      simp only [G, L0Lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
        smul_sub]
      abel
    rw [hsub]
    exact (L0.le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (le_max_right μ ‖L0‖) (norm_nonneg _))
  exact _root_.GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hne hclosed.isComplete hconv hμ (le_max_left μ ‖L0‖) hG_sm hG_lip

/-- **Unique global minimizer of the auxiliary regularized quadratic program (9)**: for any nonempty
closed convex set `C`, any matrix `Q` on a nonempty finite index type `ι`, and any `ρ` exceeding
`-(Matrix.isHermitian_symPart Q).minEigenvalue` (in particular, for symmetric `Q` whenever
`-hQ.minEigenvalue < ρ`), the subproblem `min { auxQuadObj Q q ρ u x | x ∈ C }` has a unique
global minimizer for every `u`. -/
theorem existsUnique_isMinOn_auxQuadObj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (u : EuclideanSpace ℝ ι) :
    ∃! xStar : EuclideanSpace ℝ ι, xStar ∈ C ∧ IsMinOn (auxQuadObj Q q ρ u) C xStar := by
  have hμ : 0 < ρ + (Matrix.isHermitian_symPart Q).minEigenvalue := by linarith
  obtain ⟨xStar, hxStar_vi, -⟩ := existsUnique_vi_auxQuad Q q hne hclosed hconv hρ u
  have hQuad_pos :
      ∀ v : EuclideanSpace ℝ ι,
        v ≠ 0 → 0 < ⟪Matrix.toEuclideanLin (Matrix.symPart Q) v + ρ • v, v⟫_ℝ := fun v hv ↦
    lt_of_lt_of_le (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hv)))
      (symPart_add_smul_inner_ge Q ρ v)
  refine ⟨xStar, ⟨hxStar_vi.mem, fun y hy ↦ ?_⟩, fun z ⟨hzC, hz_min⟩ ↦ ?_⟩
  · have hinc := auxQuadObj_sub_eq Q q ρ u xStar y
    have hvi := hxStar_vi.inner_nonneg hy
    have hquad_nn :
        0 ≤ ⟪Matrix.toEuclideanLin (Matrix.symPart Q) (y - xStar) + ρ • (y - xStar),
          y - xStar⟫_ℝ :=
      le_trans (mul_nonneg hμ.le (sq_nonneg _)) (symPart_add_smul_inner_ge Q ρ (y - xStar))
    have hdiff_nn : 0 ≤ auxQuadObj Q q ρ u y - auxQuadObj Q q ρ u xStar := by linarith
    exact sub_nonneg.mp hdiff_nn
  · by_contra hne_z
    have hinc := auxQuadObj_sub_eq Q q ρ u xStar z
    have hvi := hxStar_vi.inner_nonneg hzC
    have hquad_lt := hQuad_pos (z - xStar) (sub_ne_zero.mpr hne_z)
    have hmin_z : auxQuadObj Q q ρ u z ≤ auxQuadObj Q q ρ u xStar := hz_min hxStar_vi.mem
    linarith

/-- Symmetric specialization of `existsUnique_isMinOn_auxQuadObj` under
`-hQ.minEigenvalue < ρ`. -/
theorem existsUnique_isMinOn_auxQuadObj_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ : -hQ.minEigenvalue < ρ) (u : EuclideanSpace ℝ ι) :
    ∃! xStar : EuclideanSpace ℝ ι, xStar ∈ C ∧ IsMinOn (auxQuadObj Q q ρ u) C xStar := by
  have hsym_eq : Matrix.symPart Q = Q := symPart_eq_self_of_isHermitian hQ
  have heig : (Matrix.isHermitian_symPart Q).minEigenvalue = hQ.minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr hsym_eq (Matrix.isHermitian_symPart Q) hQ
  have hρ' : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ := by linarith
  exact existsUnique_isMinOn_auxQuadObj Q q hne hclosed hconv hρ' u

/-- Implicit DCA solution operator `F_C(u)`, defined as the unique global minimizer of
`auxQuadObj Q q ρ u` over `C` when `ι` is nonempty, `C` is nonempty closed convex, and
`-(Matrix.isHermitian_symPart Q).minEigenvalue < ρ` (defaulting to `0` otherwise). -/
@[expose] noncomputable def implicitDCAStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical
  exact
    if h : Nonempty ι ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C then
      let _ : Nonempty ι := h.1
      if _ : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ then
        Classical.epsilon fun x ↦ x ∈ C ∧ IsMinOn (auxQuadObj Q q ρ u) C x
      else 0
    else 0

lemma implicitDCAStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (u : EuclideanSpace ℝ ι) :
    implicitDCAStep Q q C ρ u =
      (by
        classical
        exact
          if h : Nonempty ι ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C then
            let _ : Nonempty ι := h.1
            if _ : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ then
              Classical.epsilon fun x ↦ x ∈ C ∧ IsMinOn (auxQuadObj Q q ρ u) C x
            else 0
          else 0) :=
  rfl

/-- Characterization of `implicitDCAStep Q q C ρ u` as the unique global minimizer of
`auxQuadObj Q q ρ u` over `C`. -/
theorem implicitDCAStep_mem_and_isMinOn {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (u : EuclideanSpace ℝ ι) :
    implicitDCAStep Q q C ρ u ∈ C ∧
      IsMinOn (auxQuadObj Q q ρ u) C (implicitDCAStep Q q C ρ u) := by
  classical
  rw [implicitDCAStep_def]
  split_ifs with h1
  · exact Classical.epsilon_spec
      (existsUnique_isMinOn_auxQuadObj Q q hne hclosed hconv hρ u).exists
  · exact absurd ⟨‹Nonempty ι›, hne, hclosed, hconv⟩ h1

/-- `implicitDCAStep Q q C ρ u` belongs to `C`. -/
theorem implicitDCAStep_mem {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (u : EuclideanSpace ℝ ι) :
    implicitDCAStep Q q C ρ u ∈ C :=
  (implicitDCAStep_mem_and_isMinOn Q q hne hclosed hconv hρ u).1

/-- Any minimizer of `auxQuadObj Q q ρ u` on `C` equals `implicitDCAStep Q q C ρ u`. -/
theorem eq_implicitDCAStep_of_isMinOn {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    {u x : EuclideanSpace ℝ ι} (hx : x ∈ C) (hmin : IsMinOn (auxQuadObj Q q ρ u) C x) :
    x = implicitDCAStep Q q C ρ u :=
  (existsUnique_isMinOn_auxQuadObj Q q hne hclosed hconv hρ u).unique ⟨hx, hmin⟩
    (implicitDCAStep_mem_and_isMinOn Q q hne hclosed hconv hρ u)

/-- Variational inequality satisfied by `x = implicitDCAStep Q q C ρ u` for all `y ∈ C`. -/
theorem inner_implicitDCAStep_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (u : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} (hy : y ∈ C) :
    0 ≤ ⟪Matrix.toEuclideanLin (Matrix.symPart Q) (implicitDCAStep Q q C ρ u) + q +
      ρ • (implicitDCAStep Q q C ρ u - u), y - implicitDCAStep Q q C ρ u⟫_ℝ := by
  obtain ⟨xStar, hxStar_vi, _⟩ := existsUnique_vi_auxQuad Q q hne hclosed hconv hρ u
  have hmin : IsMinOn (auxQuadObj Q q ρ u) C xStar := by
    intro z hz
    have hinc := auxQuadObj_sub_eq Q q ρ u xStar z
    have hvi := hxStar_vi.inner_nonneg hz
    have hμ : 0 < ρ + (Matrix.isHermitian_symPart Q).minEigenvalue := by linarith
    have hquad_nn :
        0 ≤ ⟪Matrix.toEuclideanLin (Matrix.symPart Q) (z - xStar) + ρ • (z - xStar),
          z - xStar⟫_ℝ :=
      le_trans (mul_nonneg hμ.le (sq_nonneg _)) (symPart_add_smul_inner_ge Q ρ (z - xStar))
    have hdiff_nn : 0 ≤ auxQuadObj Q q ρ u z - auxQuadObj Q q ρ u xStar := by linarith
    exact sub_nonneg.mp hdiff_nn
  have heq : xStar = implicitDCAStep Q q C ρ u :=
    eq_implicitDCAStep_of_isMinOn Q q hne hclosed hconv hρ hxStar_vi.mem hmin
  rw [← heq]
  exact hxStar_vi.inner_nonneg hy

/-- **Global Lipschitz continuity of the implicit DCA map `F_C`**:
for any nonempty closed convex `C` and `-(Matrix.isHermitian_symPart Q).minEigenvalue < ρ` with
`0 < ρ`, `implicitDCAStep Q q C ρ` is globally Lipschitz with positive constant
`ℓ = ρ / (ρ + (Matrix.isHermitian_symPart Q).minEigenvalue)`. -/
theorem lipschitzWith_implicitDCAStep {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ) :
    let μ : ℝ := ρ + (Matrix.isHermitian_symPart Q).minEigenvalue
    0 < ρ / μ ∧ LipschitzWith (Real.toNNReal (ρ / μ)) (implicitDCAStep Q q C ρ) := by
  intro μ
  have hμ : 0 < μ := by dsimp [μ]; linarith
  have hdiv_pos : 0 < ρ / μ := div_pos hρ_pos hμ
  refine ⟨hdiv_pos, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ hdiv_pos.le, dist_eq_norm, dist_eq_norm]
  let x₁ := implicitDCAStep Q q C ρ u₁
  let x₂ := implicitDCAStep Q q C ρ u₂
  have hx₁C : x₁ ∈ C := implicitDCAStep_mem Q q hne hclosed hconv hρ_eig u₁
  have hx₂C : x₂ ∈ C := implicitDCAStep_mem Q q hne hclosed hconv hρ_eig u₂
  have hvi₁ :
      0 ≤ ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x₁ + q + ρ • (x₁ - u₁), x₂ - x₁⟫_ℝ :=
    inner_implicitDCAStep_nonneg Q q hne hclosed hconv hρ_eig u₁ hx₂C
  have hvi₂ :
      0 ≤ ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x₂ + q + ρ • (x₂ - u₂), x₁ - x₂⟫_ℝ :=
    inner_implicitDCAStep_nonneg Q q hne hclosed hconv hρ_eig u₂ hx₁C
  have hneg : x₁ - x₂ = -(x₂ - x₁) := by abel
  have hvi₁' :
      ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x₁ + q + ρ • (x₁ - u₁), x₁ - x₂⟫_ℝ ≤ 0 := by
    rw [hneg, inner_neg_right]
    linarith
  have hquad_le :
      ⟪Matrix.toEuclideanLin (Matrix.symPart Q) (x₁ - x₂) + ρ • (x₁ - x₂), x₁ - x₂⟫_ℝ ≤
        ρ * ⟪u₁ - u₂, x₁ - x₂⟫_ℝ := by
    have hsplit :
        ⟪Matrix.toEuclideanLin (Matrix.symPart Q) (x₁ - x₂) + ρ • (x₁ - x₂), x₁ - x₂⟫_ℝ =
          ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x₁ + q + ρ • (x₁ - u₁), x₁ - x₂⟫_ℝ +
            ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x₂ + q + ρ • (x₂ - u₂), x₁ - x₂⟫_ℝ -
              2 * ⟪Matrix.toEuclideanLin (Matrix.symPart Q) x₂ + q + ρ • (x₂ - u₂),
                x₁ - x₂⟫_ℝ +
              ρ * ⟪u₁ - u₂, x₁ - x₂⟫_ℝ := by
      simp only [map_sub, smul_sub, inner_add_left, inner_sub_left, inner_smul_left,
        starRingEnd_apply, star_trivial]
      ring
    linarith
  have hlow := symPart_add_smul_inner_ge Q ρ (x₁ - x₂)
  have hcs : ⟪u₁ - u₂, x₁ - x₂⟫_ℝ ≤ ‖u₁ - u₂‖ * ‖x₁ - x₂‖ :=
    real_inner_le_norm (u₁ - u₂) (x₁ - x₂)
  have hmul_cs : ρ * ⟪u₁ - u₂, x₁ - x₂⟫_ℝ ≤ ρ * (‖u₁ - u₂‖ * ‖x₁ - x₂‖) :=
    mul_le_mul_of_nonneg_left hcs hρ_pos.le
  by_cases hx : x₁ = x₂
  · have hx' : implicitDCAStep Q q C ρ u₁ = implicitDCAStep Q q C ρ u₂ := hx
    rw [hx', sub_self, norm_zero]
    exact mul_nonneg hdiv_pos.le (norm_nonneg _)
  · have hnorm_pos : 0 < ‖x₁ - x₂‖ := norm_sub_pos_iff.mpr hx
    have hlin : μ * ‖x₁ - x₂‖ ≤ ρ * ‖u₁ - u₂‖ := by dsimp [μ]; nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀' hμ]
    exact hlin

/-- Implicit DCA sequence `x^{k+1} = implicitDCAStep Q q C ρ x^k` starting at `x0`. -/
@[expose] noncomputable def implicitDCASeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x0 : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x0
  | k + 1 => implicitDCAStep Q q C ρ (implicitDCASeq Q q C ρ x0 k)

@[simp]
lemma implicitDCASeq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x0 : EuclideanSpace ℝ ι) :
    implicitDCASeq Q q C ρ x0 0 = x0 :=
  rfl

@[simp]
lemma implicitDCASeq_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x0 : EuclideanSpace ℝ ι) (k : ℕ) :
    implicitDCASeq Q q C ρ x0 (k + 1) =
      implicitDCAStep Q q C ρ (implicitDCASeq Q q C ρ x0 k) :=
  rfl

/-- Every iterate of `implicitDCASeq` remains in `C` when `C` is nonempty closed convex,
`-(Matrix.isHermitian_symPart Q).minEigenvalue < ρ`, and `x0 ∈ C`. -/
theorem implicitDCASeq_mem {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    {x0 : EuclideanSpace ℝ ι} (hx0 : x0 ∈ C) (k : ℕ) :
    implicitDCASeq Q q C ρ x0 k ∈ C := by
  induction k with
  | zero => exact hx0
  | succ k _ => exact implicitDCAStep_mem Q q hne hclosed hconv hρ_eig _

/-- Vector field `x ↦ η⁻¹ • (implicitDCAStep Q q C ρ x - x)` for the implicit DCA dynamical
system. -/
@[expose] noncomputable def implicitDCAField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  η⁻¹ • (implicitDCAStep Q q C ρ x - x)

lemma implicitDCAField_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ η : ℝ)
    (x : EuclideanSpace ℝ ι) :
    implicitDCAField Q q C ρ η x = η⁻¹ • (implicitDCAStep Q q C ρ x - x) :=
  rfl

/-- Global Lipschitz continuity of `implicitDCAField Q q C ρ η`. -/
theorem lipschitzWith_implicitDCAField {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ) (η : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (implicitDCAField Q q C ρ η) := by
  obtain ⟨_, hK₀⟩ := lipschitzWith_implicitDCAStep Q q hne hclosed hconv hρ_pos hρ_eig
  exact ⟨_, (lipschitzWith_smul η⁻¹).comp (hK₀.sub LipschitzWith.id)⟩

/-- Global $C^1$ trajectory of the implicit DCA dynamical system starting at `x0`. -/
noncomputable def implicitDCATraj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (η : ℝ) (x0 : EuclideanSpace ℝ ι) : ℝ → EuclideanSpace ℝ ι :=
  ODE.globalSolution (implicitDCAField Q q C ρ η)
    (lipschitzWith_implicitDCAField Q q hne hclosed hconv hρ_pos hρ_eig η).choose_spec x0

@[simp]
theorem implicitDCATraj_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (η : ℝ) (x0 : EuclideanSpace ℝ ι) :
    implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0 0 = x0 :=
  ODE.globalSolution_zero _ _ x0

/-- `implicitDCATraj` is continuous on `ℝ`. -/
theorem continuous_implicitDCATraj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (η : ℝ) (x0 : EuclideanSpace ℝ ι) :
    Continuous (implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0) :=
  ODE.continuous_globalSolution_apply _ _ x0

/-- `implicitDCATraj` satisfies the implicit DCA differential equation at every `t ∈ ℝ`. -/
theorem hasDerivAt_implicitDCATraj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (η : ℝ) (x0 : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0)
      (implicitDCAField Q q C ρ η
        (implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0 t)) t :=
  ODE.hasDerivAt_globalSolution _ _ x0 t

/-- `implicitDCATraj` is continuously differentiable (`ContDiff ℝ 1`) on all of `ℝ`. -/
theorem contDiff_one_implicitDCATraj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (η : ℝ) (x0 : EuclideanSpace ℝ ι) :
    ContDiff ℝ 1 (implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun t ↦
    (hasDerivAt_implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0
      t).hasFDerivAt.differentiableAt, ?_⟩
  let S : EuclideanSpace ℝ ι →L[ℝ] (ℝ →L[ℝ] EuclideanSpace ℝ ι) :=
    ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ ι) (1 : ℝ →L[ℝ] ℝ)
  have hfderiv :
      fderiv ℝ (implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0) =
        fun t ↦ S (implicitDCAField Q q C ρ η
          (implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0 t)) := by
    funext t
    exact (hasDerivAt_implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0 t).hasFDerivAt.fderiv
  rw [hfderiv]
  exact S.continuous.comp
    ((lipschitzWith_implicitDCAField Q q hne hclosed hconv hρ_pos
        hρ_eig η).choose_spec.continuous.comp
      (continuous_implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0))

/-- Uniqueness of global solutions of the implicit DCA initial value problem on `ℝ`. -/
theorem eq_implicitDCATraj_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    (η : ℝ) {x0 : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ0 : γ 0 = x0)
    (hγ : ∀ t : ℝ, HasDerivAt γ (implicitDCAField Q q C ρ η (γ t)) t) :
    γ = implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0 := by
  subst hγ0
  exact ODE.eq_globalSolution (implicitDCAField Q q C ρ η)
    (lipschitzWith_implicitDCAField Q q hne hclosed hconv hρ_pos hρ_eig η).choose_spec hγ

/-- **Forward flow invariance of `C` for the implicit DCA dynamical system**: for any `x0 ∈ C`,
`ρ > max 0 (-(Matrix.isHermitian_symPart Q).minEigenvalue)`, and `η > 0`,
`implicitDCATraj ... t ∈ C` for all `t ≥ 0`. -/
theorem implicitDCATraj_mem_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ)
    {η : ℝ} (hη : 0 < η) {x0 : EuclideanSpace ℝ ι} (hx0 : x0 ∈ C)
    {t : ℝ} (ht : 0 ≤ t) :
    implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0 t ∈ C := by
  have htan : ∀ x ∈ C, implicitDCAField Q q C ρ η x ∈ tangentConeAt ℝ≥0 C x := by
    intro x hx
    rw [implicitDCAField_def]
    exact ODE.smul_mem_tangentConeAt
      (ODE.sub_mem_tangentConeAt_of_convex hconv hx
        (implicitDCAStep_mem Q q hne hclosed hconv hρ_eig x))
      ⟨η⁻¹, inv_nonneg.mpr hη.le⟩
  exact ODE.nagumo_viability hclosed
    (lipschitzWith_implicitDCAField Q q hne hclosed hconv hρ_pos hρ_eig η).choose_spec htan
    (by simpa [implicitDCATraj_zero] using hx0)
    (fun s _ ↦ hasDerivAt_implicitDCATraj Q q hne hclosed hconv hρ_pos hρ_eig η x0 s)
    t ⟨ht, le_rfl⟩

end ImplicitDCA

/-! ### 3. Existential Strong Pseudomonotonicity and 1D Affine Cone Characterization -/

section StronglyPseudomonotone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `F : E → E` is strongly pseudomonotone on `K : Set E` if there exists `γ > 0`
such that `PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn K γ F`. -/
@[expose] def IsExStronglyPseudomonotoneOperatorOn (K : Set E) (F : E → E) : Prop :=
  ∃ γ > 0, PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn K γ F

@[grind =]
lemma isExStronglyPseudomonotoneOperatorOn_iff {K : Set E} {F : E → E} :
    IsExStronglyPseudomonotoneOperatorOn K F ↔
      ∃ γ > 0, PaperLib.GameTheory.IsStronglyPseudoMonotoneOperatorOn K γ F :=
  Iff.rfl

/-- Positive scalar cone closure for `IsExStronglyPseudomonotoneOperatorOn`. -/
theorem IsExStronglyPseudomonotoneOperatorOn.smul {K : Set E} {F : E → E}
    (h : IsExStronglyPseudomonotoneOperatorOn K F) {lam : ℝ} (hlam : 0 < lam) :
    IsExStronglyPseudomonotoneOperatorOn K (fun x ↦ lam • F x) := by
  rcases h with ⟨γ, hγ, hsp⟩
  exact ⟨lam * γ, mul_pos hlam hγ, hsp.smul hlam.le⟩

/-- Every strongly pseudomonotone operator is pseudomonotone. -/
theorem IsExStronglyPseudomonotoneOperatorOn.isPseudoMonotoneOperatorOn {K : Set E} {F : E → E}
    (h : IsExStronglyPseudomonotoneOperatorOn K F) :
    _root_.GameTheory.IsPseudoMonotoneOperatorOn K F := by
  rcases h with ⟨γ, hγ, hsp⟩
  exact hsp.isPseudoMonotoneOperatorOn hγ.le

/-- **Complete characterization of strong pseudomonotonicity for 1D affine operators on `[-1, 1]`**:
the operator `x ↦ α * x + β` is strongly pseudomonotone on `Set.Icc (-1 : ℝ) 1` if and only if
`α + β > 0 ∨ α - β > 0`. -/
theorem isExStronglyPseudomonotone_affine_Icc_iff (α β : ℝ) :
    IsExStronglyPseudomonotoneOperatorOn (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ α * x + β) ↔
      α + β > 0 ∨ α - β > 0 := by
  simp only [isExStronglyPseudomonotoneOperatorOn_iff,
    PaperLib.GameTheory.isStronglyPseudoMonotoneOperatorOn_iff,
    RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨γ, hγ, hsp⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hab_le, has_le⟩
    have hα_le : α ≤ 0 := by linarith
    rcases eq_or_lt_of_le hα_le with rfl | hα_neg
    · have hβ_zero : β = 0 := by linarith
      subst hβ_zero
      have hbad := hsp 0 (by norm_num) 1 (by norm_num) (by norm_num)
      linarith
    · by_cases hab_zero : α + β = 0
      · have hbad := hsp 1 (by norm_num) (-1) (by norm_num) (by nlinarith)
        nlinarith
      · have hab_lt : α + β < 0 := lt_of_le_of_ne hab_le hab_zero
        set x₀ : ℝ := -β / α
        have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rw [le_div_iff_of_neg hα_neg]; linarith
          · rw [div_le_iff_of_neg hα_neg]; linarith
        have hax₀ : α * x₀ + β = 0 := by
          dsimp [x₀]
          rw [mul_div_cancel₀ _ hα_neg.ne, neg_add_cancel]
        have hdiff : 0 < 1 - x₀ := by
          have hsub_eq : 1 - x₀ = (α + β) / α := by
            dsimp [x₀]
            field_simp [hα_neg.ne]
            ring
          rw [hsub_eq]
          exact div_pos_of_neg_of_neg hab_lt hα_neg
        have hbad := hsp x₀ hx₀_mem 1 (by norm_num) (by rw [hax₀, mul_zero])
        have hy_neg : (1 - x₀) * (α * 1 + β) < 0 := mul_neg_of_pos_of_neg hdiff (by linarith)
        have hrhs_pos : 0 < γ * (1 - x₀) ^ 2 := mul_pos hγ (sq_pos_of_pos hdiff)
        linarith
  · intro hcone
    by_cases hα_pos : 0 < α
    · refine ⟨α, hα_pos, fun x _ y _ hxy ↦ ?_⟩
      nlinarith
    · push Not at hα_pos
      rcases hcone with hab_pos | has_pos
      · refine ⟨(α + β) / 2, half_pos hab_pos, fun x hx y hy hxy ↦ ?_⟩
        have hx_pos : 0 < α * x + β := by nlinarith [hx.1, hx.2]
        have hupper : (α + β) / 2 * (y - x) ≤ α * y + β := by nlinarith [hx.1, hy.1, hy.2]
        nlinarith
      · refine ⟨(α - β) / 2, half_pos has_pos, fun x hx y hy hxy ↦ ?_⟩
        have hx_neg : α * x + β < 0 := by nlinarith [hx.1, hx.2]
        have hlower : α * y + β ≤ (α - β) / 2 * (y - x) := by nlinarith [hx.1, hx.2, hy.1]
        nlinarith

end StronglyPseudomonotone

/-! ### 4. R-Linear Convergence Root-Test Characterization -/

section RLinearConvergence

/-- Root-test equivalence for $R$-linear convergence: `Optimization.ConvergesRLinearlyTo x xBar`
holds if and only if there exists `r < 1` such that `‖x k - xBar‖ ^ (1 / (k : ℝ)) ≤ r`
eventually as `k → ∞` (equivalently, `limsup_{k → ∞} ‖x k - xBar‖ ^ (1 / k) < 1`). -/
theorem convergesRLinearlyTo_iff_rpow_eventually_le {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (xBar : E) :
    ConvergesRLinearlyTo x xBar ↔
      ∃ r < (1 : ℝ), ∀ᶠ k : ℕ in atTop, ‖x k - xBar‖ ^ (1 / (k : ℝ)) ≤ r := by
  constructor
  · intro hx
    have hlt : rootConvergenceFactor x xBar < 1 :=
      convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one.mp hx
    have htop : rootConvergenceFactor x xBar ≠ ⊤ := ne_top_of_lt hlt
    let ρ : ℝ := (rootConvergenceFactor x xBar).toReal
    have hρ1 : ρ < 1 := by
      simpa [ρ] using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt
    let r : ℝ := (ρ + 1) / 2
    have hr0 : 0 < r := by
      have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
      dsimp [r]
      linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hlt_r : rootConvergenceFactor x xBar < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr (by dsimp [r]; linarith)
    refine ⟨r, hr1, ?_⟩
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_r] with k hk
    rw [← dist_eq_norm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr0).mp hk).le
  · rintro ⟨r, hr1, hev⟩
    let μ : ℝ := max r (1 / 2 : ℝ)
    have hμ0 : 0 < μ := lt_of_lt_of_le (by norm_num) (le_max_right r _)
    have hμ1 : μ < 1 := max_lt hr1 (by norm_num)
    refine convergesRLinearlyTo_of_eventually_le hμ0 hμ1 (C := 1) ?_
    filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hroot : ‖x k - xBar‖ ^ (1 / (k : ℝ)) ≤ μ := hk.trans (le_max_left r _)
    have hpow : (‖x k - xBar‖ ^ (1 / (k : ℝ))) ^ k ≤ μ ^ k :=
      pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hroot k
    have hcancel : (‖x k - xBar‖ ^ (1 / (k : ℝ))) ^ k = ‖x k - xBar‖ := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    rw [dist_eq_norm, one_mul, ← hcancel]
    exact hpow

end RLinearConvergence

end PaperLib.Optimization
