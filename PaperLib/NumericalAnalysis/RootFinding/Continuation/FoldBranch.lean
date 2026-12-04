module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Fredholm.Adjoint

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Fredholm.FiniteRank

/-!
# Banach-Space Fold Bifurcation, Bordered Desingularization, and Turning-Point Multiplicity

Analytical and operator-theoretic theory of codimension-one fold (saddle-node / turning-point)
bifurcations for nonlinear parameter-dependent equations $F(u, \lambda) = 0$ on real Banach and
Hilbert spaces $E$ and $Y$:
1. Fold-point predicate `PaperLib.Bifurcation.IsFoldPointAt`, Hilbert-space adjoint-kernel
   characterization `PaperLib.Bifurcation.isFoldPointAt_hilbert_iff`, existence and uniqueness of
   kernel and cokernel dual functionals
   `PaperLib.Bifurcation.IsFoldPointAt.exists_ker_and_coker_functionals`, and higher-order fold
   curve predicate `PaperLib.Bifurcation.IsFoldOfOrder`;
2. Invertibility of Keller's bordered desingularization operator
   `PaperLib.Bifurcation.isInvertible_kellerBorderedOp` and the Banach-space fold continuation and
   Hessian expansion theorem `PaperLib.Bifurcation.exists_banach_fold_branch` with explicit
   quadratic jets and uniform $O(|s|^3)$ Taylor remainder bounds;
3. Simple quadratic fold predicate `PaperLib.Bifurcation.IsSimpleQuadraticFoldAt`, equivalence
   with nonvanishing quadratic fold curvature $C_2 \ne 0$, and subcritical and supercritical local
   solution-multiplicity theorems (`0`, `1`, `2` solutions across the turning point);
4. Concrete infinite-dimensional $\ell^2(\mathbb{N})$ quadratic fold benchmarks and cubic order-$3$
   fold sharpness witnesses.

## Main declarations
- `PaperLib.Bifurcation.IsFoldPointAt`, `PaperLib.Bifurcation.isFoldPointAt_def`,
  `PaperLib.Bifurcation.isFoldPointAt_iff`, `PaperLib.Bifurcation.IsFoldPointAt.differentiableAt`,
  `PaperLib.Bifurcation.isFoldPointAt_hilbert_iff`,
  `PaperLib.Bifurcation.IsFoldPointAt.exists_ker_and_coker_functionals`,
  `PaperLib.Bifurcation.IsFoldPointAt.ker_eq_range_of_range_le_ker`.
- `PaperLib.Bifurcation.IsFoldOfOrder`, `PaperLib.Bifurcation.isFoldOfOrder_def`,
  `PaperLib.Bifurcation.isFoldOfOrder_iff`, `PaperLib.Bifurcation.IsFoldOfOrder.contDiffAt`,
  `PaperLib.Bifurcation.isFoldOfOrder_two_iff`,
  `PaperLib.Bifurcation.IsFoldOfOrder.eq_of_isFoldOfOrder`.
- `PaperLib.Bifurcation.kellerBorderedOp`, `PaperLib.Bifurcation.isInvertible_kellerBorderedOp`,
  `PaperLib.Bifurcation.exists_banach_fold_branch`.
- `PaperLib.Bifurcation.IsSimpleQuadraticFoldAt`,
  `PaperLib.Bifurcation.isSimpleQuadraticFoldAt_def`,
  `PaperLib.Bifurcation.isSimpleQuadraticFoldAt_iff`,
  `PaperLib.Bifurcation.IsSimpleQuadraticFoldAt.contDiffAt`,
  `PaperLib.Bifurcation.isSimpleQuadraticFoldAt_iff_notMem_range`,
  `PaperLib.Bifurcation.isSimpleQuadraticFoldAt_iff_c2_ne_zero`,
  `PaperLib.Bifurcation.exists_supercritical_fold_multiplicity`,
  `PaperLib.Bifurcation.exists_subcritical_fold_multiplicity`.
- `PaperLib.Bifurcation.l2FoldMap`, `PaperLib.Bifurcation.isFoldPointAt_l2FoldMap`,
  `PaperLib.Bifurcation.isSimpleQuadraticFoldAt_l2FoldMap_iff`,
  `PaperLib.Bifurcation.isSimpleQuadraticFoldAt_l2FoldMap_half`,
  `PaperLib.Bifurcation.isSimpleQuadraticFoldAt_l2FoldMap_one`,
  `PaperLib.Bifurcation.isFoldOfOrder_three_cube`,
  `PaperLib.Bifurcation.not_isFoldOfOrder_two_cube`.

## References
- M. G. Crandall and P. H. Rabinowitz, *Bifurcation from simple eigenvalues*, J. Funct. Anal. 8
  (1971), 321–340, doi:10.1016/0022-1236(71)90015-2.
- E. L. Allgower and K. Georg, *Introduction to Numerical Continuation Methods*, Classics in
  Applied Mathematics 45, SIAM, Philadelphia, PA, 2003, doi:10.1137/1.9780898719154.
- J. M. Ortega and W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*, Classics in Applied Mathematics 30, SIAM, Philadelphia, PA, 2000,
  doi:10.1137/1.9780898719468.
-/

public section

open Filter Set
open scoped ContDiff InnerProduct InnerProductSpace Topology

namespace PaperLib.Bifurcation

/-! ### 1. Fold Point Definitions, Dual Functionals, and Hilbert Characterization -/

section FoldPointDefs
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A point $(u_0, \lambda_0) \in E \times \mathbb{R}$ is a **fold point** (turning point) of
$F : E \times \mathbb{R} \to Y$ if $F(u_0, \lambda_0) = 0$, $F$ is Fréchet differentiable at
$(u_0, \lambda_0)$, the spatial Fréchet derivative $L_0 = D_u F(u_0, \lambda_0)$ is Fredholm of
index $0$ with one-dimensional kernel, and the parameter derivative
$\partial_\lambda F(u_0, \lambda_0)$ is transversal to $\mathrm{ran}\, L_0$. -/
def IsFoldPointAt (F : E × ℝ → Y) (u₀ : E) (lam₀ : ℝ) : Prop :=
  F (u₀, lam₀) = 0 ∧
    DifferentiableAt ℝ F (u₀, lam₀) ∧
    (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).IsFredholm ∧
    (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).index = 0 ∧
    Module.finrank ℝ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = 1 ∧
    deriv (fun lam ↦ F (u₀, lam)) lam₀ ∉ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range

/-- Definitional unfolding of `PaperLib.Bifurcation.IsFoldPointAt`. -/
theorem isFoldPointAt_def (F : E × ℝ → Y) (u₀ : E) (lam₀ : ℝ) :
    IsFoldPointAt F u₀ lam₀ =
      (F (u₀, lam₀) = 0 ∧
        DifferentiableAt ℝ F (u₀, lam₀) ∧
        (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).IsFredholm ∧
        (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).index = 0 ∧
        Module.finrank ℝ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = 1 ∧
        deriv (fun lam ↦ F (u₀, lam)) lam₀ ∉ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range) := by rfl

@[grind =] theorem isFoldPointAt_iff {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ} :
    IsFoldPointAt F u₀ lam₀ ↔
      F (u₀, lam₀) = 0 ∧
        DifferentiableAt ℝ F (u₀, lam₀) ∧
        (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).IsFredholm ∧
        (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).index = 0 ∧
        Module.finrank ℝ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = 1 ∧
        deriv (fun lam ↦ F (u₀, lam)) lam₀ ∉ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range := Iff.rfl

namespace IsFoldPointAt
variable {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ}

/-- At a fold point, $F(u_0, \lambda_0) = 0$. -/
theorem apply_eq_zero (h : IsFoldPointAt F u₀ lam₀) : F (u₀, lam₀) = 0 := h.1

/-- At a fold point, $F$ is Fréchet differentiable at $(u_0, \lambda_0)$. -/
theorem differentiableAt (h : IsFoldPointAt F u₀ lam₀) : DifferentiableAt ℝ F (u₀, lam₀) := h.2.1

/-- At a fold point, $D_u F(u_0, \lambda_0)$ is Fredholm. -/
theorem isFredholm (h : IsFoldPointAt F u₀ lam₀) :
    (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).IsFredholm := h.2.2.1

/-- At a fold point, $D_u F(u_0, \lambda_0)$ has Fredholm index $0$. -/
theorem index_eq_zero (h : IsFoldPointAt F u₀ lam₀) :
    (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).index = 0 := h.2.2.2.1

/-- At a fold point, $\ker D_u F(u_0, \lambda_0)$ has dimension $1$. -/
theorem finrank_ker_eq_one (h : IsFoldPointAt F u₀ lam₀) :
    Module.finrank ℝ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = 1 := h.2.2.2.2.1

/-- At a fold point, $\partial_\lambda F(u_0, \lambda_0)$ lies outside
$\mathrm{ran}\, D_u F(u_0, \lambda_0)$. -/
theorem deriv_notMem_range (h : IsFoldPointAt F u₀ lam₀) :
    deriv (fun lam ↦ F (u₀, lam)) lam₀ ∉ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range := h.2.2.2.2.2

/-- At a fold point, the cokernel $Y / \mathrm{ran}\, D_u F(u_0, \lambda_0)$ has dimension $1$. -/
theorem finrank_quotient_range_eq_one (h : IsFoldPointAt F u₀ lam₀) :
    Module.finrank ℝ (Y ⧸ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range) = 1 := by
  have hidx := (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).index_eq_finrank_sub
  rw [h.index_eq_zero, h.finrank_ker_eq_one] at hidx
  omega

/-- Every vector $y \in Y$ decomposes modulo $\mathrm{ran}\, D_u F(u_0, \lambda_0)$ along
$\partial_\lambda F(u_0, \lambda_0)$ at a fold point. -/
theorem exists_sub_smul_mem_range (h : IsFoldPointAt F u₀ lam₀) (y : Y) :
    ∃ c : ℝ, y - c • deriv (fun lam ↦ F (u₀, lam)) lam₀ ∈
      (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range := by
  set L₀ := fderiv ℝ (fun u ↦ F (u, lam₀)) u₀
  set y₁ := deriv (fun lam ↦ F (u₀, lam)) lam₀
  have hq₁ : Submodule.Quotient.mk (p := L₀.range) y₁ ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero]
    exact h.deriv_notMem_range
  have hspan := (finrank_eq_one_iff_of_ne_zero'
    (Submodule.Quotient.mk (p := L₀.range) y₁) hq₁).mp h.finrank_quotient_range_eq_one
  obtain ⟨c, hc⟩ := hspan (Submodule.Quotient.mk (p := L₀.range) y)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hc,
    sub_self]

/-- At a fold point, any continuous linear functional $\psi^* \in Y^*$ annihilating
$\mathrm{ran}\, L_0$ and normalized by $\psi^*(\partial_\lambda F(u_0, \lambda_0)) = 1$ has kernel
equal to $\mathrm{ran}\, L_0$. -/
theorem ker_eq_range_of_range_le_ker (h : IsFoldPointAt F u₀ lam₀) {ψStar : Y →L[ℝ] ℝ}
    (hψ_ker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range ≤ ψStar.ker)
    (hψ_val : ψStar (deriv (fun lam ↦ F (u₀, lam)) lam₀) = 1) :
    ψStar.ker = (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range := by
  refine le_antisymm (fun y hy ↦ ?_) hψ_ker
  obtain ⟨c, hc⟩ := h.exists_sub_smul_mem_range y
  have h0 : ψStar (y - c • deriv (fun lam ↦ F (u₀, lam)) lam₀) = 0 := hψ_ker hc
  have hy0 : ψStar y = 0 := hy
  rw [map_sub, map_smul, hy0, hψ_val, smul_eq_mul, mul_one, zero_sub, neg_eq_zero] at h0
  simpa [h0] using hc

/-- Existence of a nonzero kernel generator $\varphi \in E$, a normalizing domain functional
$\varphi_0 \in E^*$ with $\varphi_0(\varphi) = 1$, and a unique cokernel functional
$\psi^* \in Y^*$ annihilating $\mathrm{ran}\, L_0$ with
$\psi^*(\partial_\lambda F(u_0, \lambda_0)) = 1$. -/
theorem exists_ker_and_coker_functionals (h : IsFoldPointAt F u₀ lam₀) :
    (∃ φ : E, φ ≠ 0 ∧ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = Submodule.span ℝ {φ} ∧
      ∃ φ₀ : E →L[ℝ] ℝ, φ₀ φ = 1) ∧
    ∃! ψStar : Y →L[ℝ] ℝ,
      (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range ≤ ψStar.ker ∧
        ψStar (deriv (fun lam ↦ F (u₀, lam)) lam₀) = 1 := by
  set L₀ := fderiv ℝ (fun u ↦ F (u, lam₀)) u₀
  set y₁ := deriv (fun lam ↦ F (u₀, lam)) lam₀
  constructor
  · obtain ⟨v, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp h.finrank_ker_eq_one
    have hφ : (v : E) ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ (v : E) (norm_ne_zero_iff.mpr hφ)
    refine ⟨(v : E), hφ, ?_, (‖(v : E)‖⁻¹ : ℝ) • g,
      by simp [hg, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ)]⟩
    ext x
    simp only [Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hv_span ⟨x, hx⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · rintro ⟨c, rfl⟩
      exact L₀.ker.smul_mem c v.2
  · obtain ⟨f, u, hfu, huW⟩ := geometric_hahn_banach_point_closed L₀.range.convex
      h.isFredholm.isClosed_range h.deriv_notMem_range
    have hu_neg : u < 0 := by simpa using huW 0 L₀.range.zero_mem
    have hf_ker : L₀.range ≤ f.ker := by
      intro w hw
      change f w = 0
      by_contra hfw
      have hmem : ((u - 1) / f w) • w ∈ L₀.range := L₀.range.smul_mem _ hw
      have hlt := huW _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw] at hlt
      linarith
    have hfy₁ : f y₁ ≠ 0 := (hfu.trans hu_neg).ne
    let ψStar : Y →L[ℝ] ℝ := (f y₁)⁻¹ • f
    refine ⟨ψStar, ⟨fun w hw ↦ ?_, by simp [ψStar, inv_mul_cancel₀ hfy₁]⟩,
      fun ψ' ⟨hker', hval'⟩ ↦ ?_⟩
    · change (f y₁)⁻¹ * f w = 0
      rw [show f w = 0 from hf_ker hw, mul_zero]
    · ext y
      obtain ⟨c, hc⟩ := h.exists_sub_smul_mem_range y
      have h1 : ψ' (y - c • y₁) = 0 := hker' hc
      have h2 : ψStar (y - c • y₁) = 0 := by
        change (f y₁)⁻¹ * f (y - c • y₁) = 0
        rw [show f (y - c • y₁) = 0 from hf_ker hc, mul_zero]
      rw [map_sub, map_smul, hval', smul_eq_mul, mul_one, sub_eq_zero] at h1
      rw [map_sub, map_smul, show ψStar y₁ = 1 by simp [ψStar, inv_mul_cancel₀ hfy₁],
        smul_eq_mul, mul_one, sub_eq_zero] at h2
      exact h1.trans h2.symm

end IsFoldPointAt
end FoldPointDefs

section HilbertFoldPoint
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Hilbert-space fold characterization**: on real Hilbert spaces $E$ and $Y$, assuming $F$ is
Fréchet differentiable at $(u_0, \lambda_0)$ and $\mathrm{ran}\, D_u F(u_0, \lambda_0)$ is closed,
$(u_0, \lambda_0)$ is a fold point of $F$ if and only if $F(u_0, \lambda_0) = 0$,
$\dim \ker L_0 = 1$, $\dim \ker L_0^\dagger = 1$, and
$\partial_\lambda F(u_0, \lambda_0) \notin \mathrm{ran}\, L_0$. -/
theorem isFoldPointAt_hilbert_iff {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ}
    (hFd : DifferentiableAt ℝ F (u₀, lam₀))
    (hcl : IsClosed ((fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range : Set Y)) :
    IsFoldPointAt F u₀ lam₀ ↔
      F (u₀, lam₀) = 0 ∧
        Module.finrank ℝ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = 1 ∧
        Module.finrank ℝ ((fderiv ℝ (fun u ↦ F (u, lam₀)) u₀)†).ker = 1 ∧
        deriv (fun lam ↦ F (u₀, lam)) lam₀ ∉ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range := by
  set L₀ := fderiv ℝ (fun u ↦ F (u, lam₀)) u₀
  have hcoker_eq : Module.finrank ℝ (Y ⧸ L₀.range) = Module.finrank ℝ (L₀†).ker :=
    (L₀.cokerEquivKerAdjoint hcl).toLinearEquiv.finrank_eq
  constructor
  · intro h
    exact ⟨h.apply_eq_zero, h.finrank_ker_eq_one,
      hcoker_eq.symm.trans h.finrank_quotient_range_eq_one, h.deriv_notMem_range⟩
  · rintro ⟨h0, hker, hadj, htrans⟩
    have hfin_ker : FiniteDimensional ℝ L₀.ker :=
      FiniteDimensional.of_finrank_pos (by omega)
    have hfin_adj : FiniteDimensional ℝ (L₀†).ker :=
      FiniteDimensional.of_finrank_pos (by omega)
    have hfin_coker : FiniteDimensional ℝ (Y ⧸ L₀.range) :=
      (L₀.cokerEquivKerAdjoint hcl).symm.toLinearEquiv.finiteDimensional
    have hfred : L₀.IsFredholm := .of_finite_ker_coker L₀ hfin_ker hfin_coker
    have hidx : L₀.index = 0 := by
      rw [L₀.index_eq_finrank_sub, hker, hcoker_eq, hadj]
      rfl
    exact ⟨h0, hFd, hfred, hidx, hker, htrans⟩

end HilbertFoldPoint

section FoldOrder
/-- A scalar parameter curve $\lambda(s)$ has a **fold of order $m$** ($m \ge 2$) at $s = 0$ if
$\lambda$ is $C^m$ at $0$, $\lambda^{(j)}(0) = 0$ for all $1 \le j < m$, and
$\lambda^{(m)}(0) \ne 0$. -/
def IsFoldOfOrder (m : ℕ) (lamCurve : ℝ → ℝ) : Prop :=
  2 ≤ m ∧ ContDiffAt ℝ m lamCurve 0 ∧
    (∀ j, 1 ≤ j → j < m → iteratedDeriv j lamCurve 0 = 0) ∧
    iteratedDeriv m lamCurve 0 ≠ 0

/-- Definitional unfolding of `PaperLib.Bifurcation.IsFoldOfOrder`. -/
theorem isFoldOfOrder_def (m : ℕ) (lamCurve : ℝ → ℝ) :
    IsFoldOfOrder m lamCurve =
      (2 ≤ m ∧ ContDiffAt ℝ m lamCurve 0 ∧
        (∀ j, 1 ≤ j → j < m → iteratedDeriv j lamCurve 0 = 0) ∧
        iteratedDeriv m lamCurve 0 ≠ 0) := by rfl

@[grind =] theorem isFoldOfOrder_iff {m : ℕ} {lamCurve : ℝ → ℝ} :
    IsFoldOfOrder m lamCurve ↔
      2 ≤ m ∧ ContDiffAt ℝ m lamCurve 0 ∧
        (∀ j, 1 ≤ j → j < m → iteratedDeriv j lamCurve 0 = 0) ∧
        iteratedDeriv m lamCurve 0 ≠ 0 := Iff.rfl

/-- At a fold of order $m$, the parameter curve $\lambda(s)$ is $C^m$ at $s = 0$. -/
theorem IsFoldOfOrder.contDiffAt {m : ℕ} {lamCurve : ℝ → ℝ} (h : IsFoldOfOrder m lamCurve) :
    ContDiffAt ℝ m lamCurve 0 := h.2.1

/-- A curve $\lambda(s)$ has a fold of order $2$ at $s = 0$ if and only if $\lambda$ is $C^2$ at
$0$, $\lambda'(0) = 0$, and $\lambda''(0) \ne 0$. -/
theorem isFoldOfOrder_two_iff {lamCurve : ℝ → ℝ} :
    IsFoldOfOrder 2 lamCurve ↔
      ContDiffAt ℝ 2 lamCurve 0 ∧ deriv lamCurve 0 = 0 ∧ iteratedDeriv 2 lamCurve 0 ≠ 0 := by
  rw [isFoldOfOrder_iff]
  refine ⟨fun ⟨_, hcd, hj, h2⟩ ↦ ⟨by simpa using hcd, by simpa using hj 1 le_rfl one_lt_two, h2⟩,
    fun ⟨hcd, hd, h2⟩ ↦ ⟨le_rfl, by simpa using hcd, fun j hj1 hj2 ↦ ?_, h2⟩⟩
  obtain rfl : j = 1 := by omega
  simpa using hd

/-- The fold order $m$ of a curve $\lambda(s)$ at $s = 0$ is unique when it exists. -/
theorem IsFoldOfOrder.eq_of_isFoldOfOrder {m₁ m₂ : ℕ} {lamCurve : ℝ → ℝ}
    (h₁ : IsFoldOfOrder m₁ lamCurve) (h₂ : IsFoldOfOrder m₂ lamCurve) : m₁ = m₂ := by
  have hm₁ : 2 ≤ m₁ := h₁.1
  have hm₂ : 2 ≤ m₂ := h₂.1
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd (h₂.2.2.1 m₁ (by omega) hlt) h₁.2.2.2
  · rfl
  · exact absurd (h₁.2.2.1 m₂ (by omega) hgt) h₂.2.2.2

end FoldOrder

/-! ### 2. Banach-Space Fold Continuation and Hessian Expansion -/

section KellerBorderedOperator
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Keller's bordered linear operator** $(v, \mu) \mapsto (L_0 v + \mu y_1, \varphi_0(v))$ on
$E \times \mathbb{R} \to Y \times \mathbb{R}$. -/
noncomputable def kellerBorderedOp (L₀ : E →L[ℝ] Y) (y₁ : Y) (φ₀ : E →L[ℝ] ℝ) :
    (E × ℝ) →L[ℝ] Y × ℝ :=
  (L₀.coprod (ContinuousLinearMap.toSpanSingleton ℝ y₁)).prod
    (φ₀.comp (ContinuousLinearMap.fst ℝ E ℝ))

/-- Definitional formula for `PaperLib.Bifurcation.kellerBorderedOp`. -/
theorem kellerBorderedOp_def (L₀ : E →L[ℝ] Y) (y₁ : Y) (φ₀ : E →L[ℝ] ℝ) :
    kellerBorderedOp L₀ y₁ φ₀ =
      (L₀.coprod (ContinuousLinearMap.toSpanSingleton ℝ y₁)).prod
        (φ₀.comp (ContinuousLinearMap.fst ℝ E ℝ)) := by rfl

@[simp, grind =] theorem kellerBorderedOp_apply (L₀ : E →L[ℝ] Y) (y₁ : Y) (φ₀ : E →L[ℝ] ℝ)
    (p : E × ℝ) : kellerBorderedOp L₀ y₁ φ₀ p = (L₀ p.1 + p.2 • y₁, φ₀ p.1) := by
  simp [kellerBorderedOp]

variable [CompleteSpace E] [CompleteSpace Y] in
/-- **Invertibility of Keller's bordered operator**: on real Banach spaces $E$ and $Y$, if
$L_0 : E \to Y$ is Fredholm of index $0$ with $\ker L_0 = \mathbb{R} \varphi$ ($\varphi \ne 0$),
$\varphi_0(\varphi) = 1$, and $y_1 \notin \mathrm{ran}\, L_0$, then `kellerBorderedOp L₀ y₁ φ₀`
is bijective and invertible as a continuous linear map. -/
theorem isInvertible_kellerBorderedOp {L₀ : E →L[ℝ] Y} {y₁ : Y} {φ : E} {φ₀ : E →L[ℝ] ℝ}
    (hIdx : L₀.index = 0) (hy₁ : y₁ ∉ L₀.range) (hφ : φ ≠ 0)
    (hker : L₀.ker = Submodule.span ℝ {φ}) (hφ₀ : φ₀ φ = 1) :
    (kellerBorderedOp L₀ y₁ φ₀).IsInvertible := by
  have hcoker : Module.finrank ℝ (Y ⧸ L₀.range) = 1 := by
    have h := L₀.index_eq_finrank_sub
    rw [hIdx, hker, finrank_span_singleton hφ] at h
    omega
  have hφ_ker : L₀ φ = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self φ)
  refine ⟨ContinuousLinearEquiv.ofBijective (kellerBorderedOp L₀ y₁ φ₀) ?_ ?_, rfl⟩
  · ext ⟨v, μ⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, kellerBorderedOp_apply,
      Submodule.mem_bot, Prod.mk_eq_zero]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hv, hμ⟩ ↦ by simp [hv, hμ]⟩
    have hμ : μ = 0 := by
      by_contra hμ_ne
      apply hy₁
      refine ⟨-(μ⁻¹ • v), ?_⟩
      have hLv : L₀ v = -(μ • y₁) := eq_neg_of_add_eq_zero_left h1
      change L₀ (-(μ⁻¹ • v)) = y₁
      rw [map_neg, map_smul, hLv, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
    subst hμ
    rw [zero_smul, add_zero] at h1
    have hv_span : v ∈ Submodule.span ℝ {φ} := hker ▸ h1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    rw [map_smul, hφ₀, smul_eq_mul, mul_one] at h2
    simp [h2]
  · rw [LinearMap.range_eq_top]
    rintro ⟨y, r⟩
    have hq₁ : Submodule.Quotient.mk (p := L₀.range) y₁ ≠ 0 := by
      rw [ne_eq, Submodule.Quotient.mk_eq_zero]
      exact hy₁
    obtain ⟨μ, hμ⟩ := (finrank_eq_one_iff_of_ne_zero'
      (Submodule.Quotient.mk (p := L₀.range) y₁) hq₁).mp hcoker
        (Submodule.Quotient.mk (p := L₀.range) y)
    have hy_sub : y - μ • y₁ ∈ L₀.range := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
        hμ, sub_self]
    obtain ⟨u, hu⟩ := hy_sub
    have hu' : L₀ u = y - μ • y₁ := hu
    refine ⟨(u + (r - φ₀ u) • φ, μ), ?_⟩
    change kellerBorderedOp L₀ y₁ φ₀ (u + (r - φ₀ u) • φ, μ) = (y, r)
    rw [kellerBorderedOp_apply]
    ext
    · dsimp only
      rw [map_add, map_smul, hφ_ker, smul_zero, add_zero, hu', sub_add_cancel]
    · dsimp only
      rw [map_add, map_smul, hφ₀, smul_eq_mul, mul_one, add_sub_cancel]

end KellerBorderedOperator

section BanachFoldBranch

private lemma fderiv_prod_apply {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ}
    (hFd : DifferentiableAt ℝ F (u₀, lam₀)) (v : E) (μ : ℝ) :
    fderiv ℝ F (u₀, lam₀) (v, μ) =
      fderiv ℝ (fun u ↦ F (u, lam₀)) u₀ v + μ • deriv (fun lam ↦ F (u₀, lam)) lam₀ := by
  have hu : HasFDerivAt (fun u ↦ F (u, lam₀))
      ((fderiv ℝ F (u₀, lam₀)).comp (ContinuousLinearMap.inl ℝ E ℝ)) u₀ :=
    hFd.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const lam₀ u₀))
  have hlam : HasDerivAt (fun lam ↦ F (u₀, lam)) (fderiv ℝ F (u₀, lam₀) (0, 1)) lam₀ := by
    simpa [Function.comp_def] using hFd.hasFDerivAt.comp_hasDerivAt lam₀
      ((hasDerivAt_const lam₀ u₀).prodMk (hasDerivAt_id lam₀))
  rw [hu.fderiv, hlam.deriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ← map_smul, ← map_add]
  congr 1
  ext <;> simp

private lemma fderiv_fderiv_slice_fst_apply {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ}
    (hF2 : ContDiffAt ℝ 2 F (u₀, lam₀)) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ v w =
      fderiv ℝ (fderiv ℝ F) (u₀, lam₀) (v, 0) (w, 0) := by
  let ι : E → E × ℝ := fun u ↦ (u, lam₀)
  have hι : ContDiff ℝ ⊤ ι := contDiff_id.prodMk contDiff_const
  have hι_fd : ∀ u, fderiv ℝ ι u = ContinuousLinearMap.inl ℝ E ℝ := fun u ↦
    ((hasFDerivAt_id u).prodMk (hasFDerivAt_const lam₀ u)).fderiv
  have hι_fd2 : fderiv ℝ (fderiv ℝ ι) u₀ = 0 := by
    rw [funext hι_fd, fderiv_const_apply]
  have hc := TauCeti.fderiv_fderiv_comp_apply (f := F) (φ := ι) (b := u₀)
    (by simpa [ι] using hF2) (hι.contDiffAt.of_le le_top) v w
  simpa [Function.comp_def, ι, hι_fd, hι_fd2] using hc

private lemma norm_sub_taylor_two_le_on_Icc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} {ε : ℝ} (hε : 0 < ε) (hg : ContDiffOn ℝ 3 g (Ioo (-ε) ε)) :
    ∃ M ≥ (0 : ℝ), ∀ s ∈ Icc (-ε / 2) (ε / 2),
      ‖g s - (g 0 + s • deriv g 0 + s ^ 2 • ((1 / 2 : ℝ) • iteratedDeriv 2 g 0))‖ ≤
        M * |s| ^ 3 := by
  let P : ℝ → G := fun s ↦ g 0 + s • deriv g 0 + s ^ 2 • ((1 / 2 : ℝ) • iteratedDeriv 2 g 0)
  let R : ℝ → G := fun s ↦ g s - P s
  have hP_d1 : ∀ s, HasDerivAt P (deriv g 0 + s • iteratedDeriv 2 g 0) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ g 0 + t • deriv g 0) (deriv g 0) s := by
      simpa using ((hasDerivAt_id s).smul_const (deriv g 0)).const_add (g 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 • ((1 / 2 : ℝ) • iteratedDeriv 2 g 0))
        ((2 * s) • ((1 / 2 : ℝ) • iteratedDeriv 2 g 0)) s := by
      simpa [pow_one] using (hasDerivAt_pow 2 s).smul_const ((1 / 2 : ℝ) • iteratedDeriv 2 g 0)
    refine (h1.add h2).congr_deriv ?_
    rw [smul_smul, show (2 * s) * (1 / 2 : ℝ) = s by ring]
  have hP_deriv : deriv P = fun s ↦ deriv g 0 + s • iteratedDeriv 2 g 0 :=
    funext fun s ↦ (hP_d1 s).deriv
  have hP_d2 : ∀ s, HasDerivAt (deriv P) (iteratedDeriv 2 g 0) s := fun s ↦ by
    rw [hP_deriv]
    simpa using ((hasDerivAt_id s).smul_const (iteratedDeriv 2 g 0)).const_add (deriv g 0)
  have hR_c3 : ContDiffOn ℝ 3 R (Ioo (-ε) ε) :=
    hg.sub (by fun_prop : ContDiff ℝ 3 P).contDiffOn
  have hIoo0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hsub : Icc (-ε / 2) (ε / 2) ⊆ Ioo (-ε) ε :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hR0 : R 0 = 0 := by simp [R, P]
  have hdR_ev : ∀ s ∈ Ioo (-ε) ε, deriv R s = deriv g s - deriv P s := fun s hs ↦ by
    have hsub_d :=
      ((hg.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt.sub
        ((hP_d1 s).congr_deriv (hP_d1 s).deriv.symm)
    exact hsub_d.deriv
  have hdR0 : deriv R 0 = 0 := by
    rw [hdR_ev 0 hIoo0, hP_deriv]
    simp
  have hg1 : ContDiffOn ℝ 2 (deriv g) (Ioo (-ε) ε) :=
    hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hddR_ev : ∀ s ∈ Ioo (-ε) ε, deriv (deriv R) s = deriv (deriv g) s - iteratedDeriv 2 g 0 := by
    intro s hs
    have hev : deriv R =ᶠ[𝓝 s] (deriv g - deriv P) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs) hdR_ev
    rw [hev.deriv_eq]
    exact (((hg1.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt.sub
      (hP_d2 s)).deriv
  have hddR0 : deriv (deriv R) 0 = 0 := by
    rw [hddR_ev 0 hIoo0, iteratedDeriv_succ, iteratedDeriv_one, sub_self]
  have hR1 : ContDiffOn ℝ 2 (deriv R) (Ioo (-ε) ε) :=
    hR_c3.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hR2 : ContDiffOn ℝ 1 (deriv (deriv R)) (Ioo (-ε) ε) :=
    hR1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hR3_cont : ContinuousOn (deriv (deriv (deriv R))) (Icc (-ε / 2) (ε / 2)) :=
    (hR2.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hR3_cont
  let M : ℝ := max B 0
  refine ⟨M, le_max_right B 0, fun s hs ↦ ?_⟩
  let J : Set ℝ := Icc (-|s|) |s|
  have hJ_sub : J ⊆ Icc (-ε / 2) (ε / 2) := by
    have habs : |s| ≤ ε / 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ_Ioo : J ⊆ Ioo (-ε) ε := hJ_sub.trans hsub
  have h0J : (0 : ℝ) ∈ J := ⟨neg_nonpos.mpr (abs_nonneg s), abs_nonneg s⟩
  have hsJ : s ∈ J := ⟨neg_abs_le s, le_abs_self s⟩
  have hstep2 : ∀ t ∈ J, ‖deriv (deriv R) t‖ ≤ M * |s| := by
    intro t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (deriv R))
      (fun z hz ↦ (hR2.contDiffAt (isOpen_Ioo.mem_nhds (hJ_Ioo hz))).differentiableAt one_ne_zero)
      (fun z hz ↦ (hB z (hJ_sub hz)).trans (le_max_left B 0)) (convex_Icc _ _) h0J ht
    rw [hddR0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (le_max_right B 0))
  have hstep1 : ∀ t ∈ J, ‖deriv R t‖ ≤ M * |s| ^ 2 := by
    intro t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv R)
      (fun z hz ↦ (hR1.contDiffAt (isOpen_Ioo.mem_nhds (hJ_Ioo hz))).differentiableAt (by norm_num))
      hstep2 (convex_Icc _ _) h0J ht
    rw [hdR0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    calc ‖deriv R t‖ ≤ M * |s| * |t| := hmvt
      _ ≤ M * |s| * |s| := mul_le_mul_of_nonneg_left (abs_le.mpr ht)
          (mul_nonneg (le_max_right B 0) (abs_nonneg s))
      _ = M * |s| ^ 2 := by ring
  have hmvt0 := Convex.norm_image_sub_le_of_norm_deriv_le (f := R)
    (fun z hz ↦ (hR_c3.contDiffAt (isOpen_Ioo.mem_nhds (hJ_Ioo hz))).differentiableAt (by norm_num))
    hstep1 (convex_Icc _ _) h0J hsJ
  rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt0
  calc ‖R s‖ ≤ M * |s| ^ 2 * |s| := hmvt0
    _ = M * |s| ^ 3 := by ring

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Core `C^2` Keller bordered continuation and Hessian jet theorem (`2 ≤ k`), supplying the local
branch `(uCurve, lamCurve)`, linear coordinate `φ₀ (uCurve s - u₀) = s`, and quadratic coefficients
`C₁`, `C₂`. -/
private lemma exists_banach_fold_jet {F : E × ℝ → Y} {Ω : Set (E × ℝ)} {u₀ : E} {lam₀ : ℝ}
    {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (u₀, lam₀) ∈ Ω) (hk : 2 ≤ k) (hF : ContDiffOn ℝ k F Ω)
    (hFold : IsFoldPointAt F u₀ lam₀) {φ : E} (hφ : φ ≠ 0)
    (hker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = Submodule.span ℝ {φ})
    {φ₀ : E →L[ℝ] ℝ} (hφ₀ : φ₀ φ = 1) {ψStar : Y →L[ℝ] ℝ}
    (hψ_ker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range ≤ ψStar.ker)
    (hψ_val : ψStar (deriv (fun lam ↦ F (u₀, lam)) lam₀) = 1) :
    ∃ ε > (0 : ℝ), ∃ W : Set (E × ℝ), IsOpen W ∧ (u₀, lam₀) ∈ W ∧ W ⊆ Ω ∧
      ∃ uCurve : ℝ → E, ∃ lamCurve : ℝ → ℝ,
        ContDiffOn ℝ k uCurve (Ioo (-ε) ε) ∧
        ContDiffOn ℝ k lamCurve (Ioo (-ε) ε) ∧
        (∀ s ∈ Ioo (-ε) ε, φ₀ (uCurve s - u₀) = s) ∧
        ∃ C₁ : E, φ₀ C₁ = 0 ∧ ∃ C₂ : ℝ,
          (∀ p ∈ W, (F p = 0 ↔ ∃ s ∈ Ioo (-ε) ε, p = (uCurve s, lamCurve s))) ∧
          InjOn (fun s ↦ (uCurve s, lamCurve s)) (Ioo (-ε) ε) ∧
          uCurve 0 = u₀ ∧ deriv uCurve 0 = φ ∧
          iteratedDeriv 2 uCurve 0 = (2 : ℝ) • C₁ ∧
          lamCurve 0 = lam₀ ∧ deriv lamCurve 0 = 0 ∧
          iteratedDeriv 2 lamCurve 0 = 2 * C₂ ∧
          C₂ = -(1 / 2 : ℝ) *
            ψStar (fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ) ∧
          fderiv ℝ (fun u ↦ F (u, lam₀)) u₀ C₁ = -(1 / 2 : ℝ) •
            (fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ +
              (2 * C₂) • deriv (fun lam ↦ F (u₀, lam)) lam₀) := by
  set L₀ := fderiv ℝ (fun u ↦ F (u, lam₀)) u₀
  set F_lam := deriv (fun lam ↦ F (u₀, lam)) lam₀
  have hn : ((k : ℕ∞) : ℕ∞ω) ≠ 0 := fun h0 ↦ absurd (WithTop.coe_inj.mp h0 ▸ hk) (by decide)
  have hk2 : (2 : ℕ∞ω) ≤ k := WithTop.coe_le_coe.mpr hk
  let G : ℝ × (E × ℝ) → Y × ℝ := fun q ↦ (F q.2, φ₀ (q.2.1 - u₀) - q.1)
  have hS : IsOpen (univ ×ˢ Ω : Set (ℝ × (E × ℝ))) := isOpen_univ.prod hΩ
  have hG_mem : ((0 : ℝ), (u₀, lam₀)) ∈ (univ ×ˢ Ω : Set (ℝ × (E × ℝ))) := ⟨trivial, hmem⟩
  have hG₁ : ContDiffOn ℝ k (fun q : ℝ × (E × ℝ) ↦ F q.2) (univ ×ˢ Ω) :=
    hF.comp (by fun_prop : ContDiff ℝ k fun q : ℝ × (E × ℝ) ↦ q.2).contDiffOn fun _ hq ↦ hq.2
  have hG : ContDiffOn ℝ k G (univ ×ˢ Ω) :=
    hG₁.prodMk (by fun_prop : ContDiff ℝ k fun q : ℝ × (E × ℝ) ↦ φ₀ (q.2.1 - u₀) - q.1).contDiffOn
  have hG0 : G (0, (u₀, lam₀)) = (0, 0) := by simp [G, hFold.apply_eq_zero]
  have hFAt : ContDiffAt ℝ k F (u₀, lam₀) := hF.contDiffAt (hΩ.mem_nhds hmem)
  have hGAt : ContDiffAt ℝ k G (0, (u₀, lam₀)) := hG.contDiffAt (hS.mem_nhds hG_mem)
  have hB_eq : fderiv ℝ G (0, (u₀, lam₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (E × ℝ) =
      kellerBorderedOp L₀ F_lam φ₀ := by
    have hslice : HasFDerivAt (fun p : E × ℝ ↦ G (0, p))
        (fderiv ℝ G (0, (u₀, lam₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (E × ℝ)) (u₀, lam₀) :=
      (hGAt.differentiableAt hn).hasFDerivAt.comp (u₀, lam₀)
        ((hasFDerivAt_const (0 : ℝ) (u₀, lam₀)).prodMk (hasFDerivAt_id (u₀, lam₀)))
    have hdirect : HasFDerivAt (fun p : E × ℝ ↦ (F p, φ₀ (p.1 - u₀) - (0 : ℝ)))
        ((fderiv ℝ F (u₀, lam₀)).prod (φ₀.comp (ContinuousLinearMap.fst ℝ E ℝ))) (u₀, lam₀) := by
      refine (hFAt.differentiableAt hn).hasFDerivAt.prodMk ?_
      simpa using (φ₀.hasFDerivAt.comp (u₀, lam₀)
        ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.sub_const u₀)).sub_const (0 : ℝ)
    rw [hslice.unique hdirect]
    apply ContinuousLinearMap.ext
    rintro ⟨v, μ⟩
    ext
    · exact fderiv_prod_apply (hFAt.differentiableAt hn) v μ
    · simp
  have hinv : (fderiv ℝ G (0, (u₀, lam₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (E × ℝ)).IsInvertible :=
    hB_eq ▸ isInvertible_kellerBorderedOp hFold.index_eq_zero
      hFold.deriv_notMem_range hφ hker hφ₀
  obtain ⟨U_s, hU_s, h0U_s, hγ_cd⟩ :=
    hG.exists_isOpen_contDiffOn_implicitFunction hS hG_mem hn hinv
  let γ : ℝ → E × ℝ := hGAt.implicitFunction hn hinv
  have hγ0 : γ 0 = (u₀, lam₀) := hGAt.implicitFunction_apply_self hn hinv
  have hev_iff : ∀ᶠ q : ℝ × (E × ℝ) in 𝓝 (0, (u₀, lam₀)), G q = (0, 0) ↔ γ q.1 = q.2 := by
    simpa [hG0] using hGAt.eventually_apply_eq_iff_implicitFunction hn hinv
  have hnhds : (univ ×ˢ Ω) ∩ {q : ℝ × (E × ℝ) | G q = (0, 0) ↔ γ q.1 = q.2} ∈
      𝓝 ((0 : ℝ), (u₀, lam₀)) := Filter.inter_mem (hS.mem_nhds hG_mem) hev_iff
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨A, hA, B_set, hB_nhds, hAB⟩ := hnhds
  obtain ⟨W₁, hW₁_sub_B, hW₁_open, hmem_W₁⟩ := mem_nhds_iff.mp hB_nhds
  have hW₁_sub_Ω : W₁ ⊆ Ω := fun p hp ↦ (@hAB (0, p) ⟨mem_of_mem_nhds hA, hW₁_sub_B hp⟩).1.2
  have hγ_cont : ContinuousAt γ 0 := (hGAt.contDiffAt_implicitFunction hn hinv).continuousAt
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hU_s.mem_nhds h0U_s) hA)
      (hγ_cont.preimage_mem_nhds (hW₁_open.mem_nhds (hγ0 ▸ hmem_W₁))))
  have hIoo_ball : Ioo (-ε) ε = Metric.ball (0 : ℝ) ε := by
    simpa using (Real.ball_eq_Ioo (0 : ℝ) ε).symm
  have hγ_Ioo : ContDiffOn ℝ k γ (Ioo (-ε) ε) :=
    hIoo_ball ▸ hγ_cd.mono fun s hs ↦ (hε_sub hs).1.1
  have hG_γ : ∀ s ∈ Ioo (-ε) ε, G (s, γ s) = (0, 0) := by
    intro s hs
    rw [hIoo_ball] at hs
    exact (@hAB (s, γ s) ⟨(hε_sub hs).1.2, hW₁_sub_B (hε_sub hs).2⟩).2.mpr rfl
  let uCurve : ℝ → E := fun s ↦ (γ s).1
  let lamCurve : ℝ → ℝ := fun s ↦ (γ s).2
  have hφ₀_coord : ∀ s ∈ Ioo (-ε) ε, φ₀ (uCurve s - u₀) = s := fun s hs ↦
    sub_eq_zero.mp (Prod.ext_iff.mp (hG_γ s hs)).2
  have hF_γ : ∀ s ∈ Ioo (-ε) ε, F (uCurve s, lamCurve s) = 0 := fun s hs ↦
    (Prod.ext_iff.mp (hG_γ s hs)).1
  let W : Set (E × ℝ) := W₁ ∩ {p : E × ℝ | φ₀ (p.1 - u₀) ∈ Ioo (-ε) ε}
  have hW_open : IsOpen W := hW₁_open.inter
    (isOpen_Ioo.preimage (φ₀.continuous.comp (continuous_fst.sub continuous_const)))
  have hmem_W : (u₀, lam₀) ∈ W := ⟨hmem_W₁, by simp [hε]⟩
  have hW_sub_Ω : W ⊆ Ω := inter_subset_left.trans hW₁_sub_Ω
  have hW_iff : ∀ p ∈ W, F p = 0 ↔ ∃ s ∈ Ioo (-ε) ε, p = (uCurve s, lamCurve s) := by
    intro p ⟨hpW₁, hp_coord⟩
    refine ⟨fun hFp ↦ ⟨φ₀ (p.1 - u₀), hp_coord, ?_⟩, ?_⟩
    · have hs_ball : φ₀ (p.1 - u₀) ∈ Metric.ball (0 : ℝ) ε := hIoo_ball ▸ hp_coord
      have hiff := (@hAB (φ₀ (p.1 - u₀), p) ⟨(hε_sub hs_ball).1.2, hW₁_sub_B hpW₁⟩).2
      exact (hiff.mp (by simp [G, hFp])).symm
    · rintro ⟨s, hs, rfl⟩
      exact hF_γ s hs
  have hinj : InjOn (fun s ↦ (uCurve s, lamCurve s)) (Ioo (-ε) ε) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hu_eq : uCurve s₁ = uCurve s₂ := congrArg Prod.fst heq
    rw [← hφ₀_coord s₁ hs₁, ← hφ₀_coord s₂ hs₂, hu_eq]
  have hIoo_nhds : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hγAt2 : ContDiffAt ℝ 2 γ 0 := (hγ_Ioo.contDiffAt hIoo_nhds).of_le hk2
  have huAt2 : ContDiffAt ℝ 2 uCurve 0 := hγAt2.fst
  have hlamAt2 : ContDiffAt ℝ 2 lamCurve 0 := hγAt2.snd
  have hu0 : uCurve 0 = u₀ := congrArg Prod.fst hγ0
  have hlam0 : lamCurve 0 = lam₀ := congrArg Prod.snd hγ0
  have hdγ_eq : deriv γ 0 = (deriv uCurve 0, deriv lamCurve 0) :=
    ((huAt2.differentiableAt (by norm_num)).hasDerivAt.prodMk
      (hlamAt2.differentiableAt (by norm_num)).hasDerivAt).deriv
  -- First jet via injectivity of Keller's bordered operator
  have hcoord_d1 : φ₀ (deriv uCurve 0) = 1 := by
    have hev : (fun s ↦ φ₀ (uCurve s - u₀)) =ᶠ[𝓝 (0 : ℝ)] id :=
      eventually_of_mem hIoo_nhds hφ₀_coord
    have hd : HasDerivAt (fun s ↦ φ₀ (uCurve s - u₀)) (φ₀ (deriv uCurve 0)) 0 :=
      φ₀.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((huAt2.differentiableAt (by norm_num)).hasDerivAt).sub_const u₀)
    simpa using hd.deriv.symm.trans hev.deriv_eq
  have hFγ_d1 : L₀ (deriv uCurve 0) + (deriv lamCurve 0) • F_lam = 0 := by
    have hev : (F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : Y) :=
      eventually_of_mem hIoo_nhds hF_γ
    have hF_γ0 : HasFDerivAt F (fderiv ℝ F (u₀, lam₀)) (γ 0) := by
      rw [hγ0]
      exact (hFAt.differentiableAt hn).hasFDerivAt
    have hd : HasDerivAt (F ∘ γ) (fderiv ℝ F (u₀, lam₀) (deriv γ 0)) 0 :=
      hF_γ0.comp_hasDerivAt 0 (hγAt2.differentiableAt (by norm_num)).hasDerivAt
    have hz : fderiv ℝ F (u₀, lam₀) (deriv γ 0) = 0 := by
      simpa using hd.deriv.symm.trans hev.deriv_eq
    rwa [hdγ_eq, fderiv_prod_apply (hFAt.differentiableAt hn)] at hz
  obtain ⟨eB, heB⟩ := isInvertible_kellerBorderedOp hFold.index_eq_zero
    hFold.deriv_notMem_range hφ hker hφ₀
  have hφ_ker : L₀ φ = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self φ)
  have hd1_pair : (deriv uCurve 0, deriv lamCurve 0) = (φ, 0) := by
    apply eB.injective
    have h_app : ∀ p : E × ℝ, eB p = kellerBorderedOp L₀ F_lam φ₀ p :=
      fun p ↦ DFunLike.congr_fun heB p
    rw [h_app, h_app, kellerBorderedOp_apply, kellerBorderedOp_apply]
    simp [hFγ_d1, hcoord_d1, hφ_ker, hφ₀]
  have hdu0 : deriv uCurve 0 = φ := congrArg Prod.fst hd1_pair
  have hdlam0 : deriv lamCurve 0 = 0 := congrArg Prod.snd hd1_pair
  -- Second jet of `uCurve` and `lamCurve`
  let C₁ : E := (1 / 2 : ℝ) • iteratedDeriv 2 uCurve 0
  let C₂ : ℝ := (1 / 2 : ℝ) * iteratedDeriv 2 lamCurve 0
  have hd2u_eq : iteratedDeriv 2 uCurve 0 = (2 : ℝ) • C₁ := by simp [C₁, smul_smul]
  have hd2lam_eq : iteratedDeriv 2 lamCurve 0 = 2 * C₂ := by dsimp [C₂]; ring
  have hφ₀_C₁ : φ₀ C₁ = 0 := by
    have hev_d1 : deriv (fun s ↦ φ₀ (uCurve s - u₀)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ φ₀ (deriv uCurve s) := by
      filter_upwards [(huAt2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with s hs
      exact (φ₀.hasFDerivAt.comp_hasDerivAt s
        ((hs.differentiableAt one_ne_zero).hasDerivAt.sub_const u₀)).deriv
    have hev_coord : (fun s ↦ φ₀ (uCurve s - u₀)) =ᶠ[𝓝 (0 : ℝ)] id :=
      eventually_of_mem hIoo_nhds hφ₀_coord
    have hev_const : deriv (fun s ↦ φ₀ (uCurve s - u₀)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      hev_coord.deriv.mono fun s hs ↦ by simpa using hs
    have hd2_coord : φ₀ (iteratedDeriv 2 uCurve 0) = 0 := by
      have hd_lin : HasDerivAt (fun s ↦ φ₀ (deriv uCurve s))
          (φ₀ (deriv (deriv uCurve) 0)) 0 :=
        φ₀.hasFDerivAt.comp_hasDerivAt 0
          (((huAt2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt)
      have hz := hd_lin.deriv.symm.trans (hev_d1.symm.trans hev_const).deriv_eq
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hz
    simp [C₁, hd2_coord]
  have hd2γ_eq : iteratedDeriv 2 γ 0 = ((2 : ℝ) • C₁, 2 * C₂) := by
    have hev_dγ : deriv γ =ᶠ[𝓝 (0 : ℝ)] fun s ↦ (deriv uCurve s, deriv lamCurve s) := by
      filter_upwards [(huAt2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp),
        (hlamAt2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with s hsu hslam
      exact ((hsu.differentiableAt one_ne_zero).hasDerivAt.prodMk
        (hslam.differentiableAt one_ne_zero).hasDerivAt).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dγ.deriv_eq]
    have hd2u_at :=
      ((huAt2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hd2lam_at :=
      ((hlamAt2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have h2u : deriv (deriv uCurve) 0 = (2 : ℝ) • C₁ := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2u_eq
    have h2lam : deriv (deriv lamCurve) 0 = 2 * C₂ := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2lam_eq
    rw [(hd2u_at.prodMk hd2lam_at).deriv, h2u, h2lam]
  have hcomp2 := TauCeti.iteratedDeriv_two_comp (f := F) (γ := γ) (t := 0)
    (hγ0 ▸ hFAt.of_le hk2) hγAt2
  have hzero_comp : (F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : Y) :=
    eventually_of_mem hIoo_nhds hF_γ
  rw [hzero_comp.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_const', deriv_const', hγ0, hdγ_eq, hdu0, hdlam0,
    ← fderiv_fderiv_slice_fst_apply (hFAt.of_le hk2) φ φ, hd2γ_eq,
    fderiv_prod_apply (hFAt.differentiableAt hn), map_smul] at hcomp2
  set H := fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ
  have hcomp2' : H + (2 : ℝ) • L₀ C₁ + (2 * C₂) • F_lam = 0 := by
    dsimp only at hcomp2
    rw [← add_assoc] at hcomp2
    exact hcomp2.symm
  have hC₂_formula : C₂ = -(1 / 2 : ℝ) * ψStar H := by
    have hψ_eq := congrArg ψStar hcomp2'
    have hψ_L₀ : ψStar (L₀ (iteratedDeriv 2 uCurve 0)) = 0 := hψ_ker ⟨_, rfl⟩
    simp only [C₁, map_zero, map_add, map_smul, hψ_L₀, hψ_val, smul_eq_mul] at hψ_eq
    linarith
  have hL₀_C₁ : L₀ C₁ = -(1 / 2 : ℝ) • (H + (2 * C₂) • F_lam) := by
    have h2 : (2 : ℝ) • L₀ C₁ = -(H + (2 * C₂) • F_lam) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hcomp2']
      abel
    calc L₀ C₁ = (1 / 2 : ℝ) • ((2 : ℝ) • L₀ C₁) := by rw [smul_smul]; norm_num
      _ = -(1 / 2 : ℝ) • (H + (2 * C₂) • F_lam) := by rw [h2, smul_neg, neg_smul]
  exact ⟨ε, hε, W, hW_open, hmem_W, hW_sub_Ω, uCurve, lamCurve, hγ_Ioo.fst, hγ_Ioo.snd,
    hφ₀_coord, C₁, hφ₀_C₁, C₂, hW_iff, hinj, hu0, hdu0, hd2u_eq, hlam0, hdlam0, hd2lam_eq,
    hC₂_formula, hL₀_C₁⟩

/-- **Banach-space fold continuation and Hessian expansion**: for a $C^k$ ($k \ge 3$) operator
$F : E \times \mathbb{R} \to Y$ on open $\Omega \subseteq E \times \mathbb{R}$ at a fold point
$(u_0, \lambda_0) \in \Omega$, Keller's bordered desingularization yields an open neighborhood
$W \subseteq \Omega$ of $(u_0, \lambda_0)$, $\varepsilon > 0$, injective $C^k$ solution curves
$(u(s), \lambda(s))$ parameterizing $F^{-1}(0) \cap W$, explicit Hessian formulas for $C_1 \in E$
($\varphi_0(C_1) = 0$) and $C_2 \in \mathbb{R}$, and uniform $O(|s|^3)$ Taylor remainder bounds on
$[-\varepsilon/2, \varepsilon/2]$. -/
theorem exists_banach_fold_branch {F : E × ℝ → Y} {Ω : Set (E × ℝ)} {u₀ : E} {lam₀ : ℝ}
    {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (u₀, lam₀) ∈ Ω) (hk : 3 ≤ k) (hF : ContDiffOn ℝ k F Ω)
    (hFold : IsFoldPointAt F u₀ lam₀) {φ : E} (hφ : φ ≠ 0)
    (hker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = Submodule.span ℝ {φ})
    {φ₀ : E →L[ℝ] ℝ} (hφ₀ : φ₀ φ = 1) {ψStar : Y →L[ℝ] ℝ}
    (hψ_ker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range ≤ ψStar.ker)
    (hψ_val : ψStar (deriv (fun lam ↦ F (u₀, lam)) lam₀) = 1) :
    ∃ ε > (0 : ℝ), ∃ W : Set (E × ℝ), IsOpen W ∧ (u₀, lam₀) ∈ W ∧ W ⊆ Ω ∧
      ∃ uCurve : ℝ → E, ∃ lamCurve : ℝ → ℝ,
        ContDiffOn ℝ k uCurve (Ioo (-ε) ε) ∧
        ContDiffOn ℝ k lamCurve (Ioo (-ε) ε) ∧
        ∃ C₁ : E, φ₀ C₁ = 0 ∧ ∃ C₂ : ℝ,
          (∀ p ∈ W, (F p = 0 ↔ ∃ s ∈ Ioo (-ε) ε, p = (uCurve s, lamCurve s))) ∧
          InjOn (fun s ↦ (uCurve s, lamCurve s)) (Ioo (-ε) ε) ∧
          uCurve 0 = u₀ ∧ deriv uCurve 0 = φ ∧
          iteratedDeriv 2 uCurve 0 = (2 : ℝ) • C₁ ∧
          lamCurve 0 = lam₀ ∧ deriv lamCurve 0 = 0 ∧
          iteratedDeriv 2 lamCurve 0 = 2 * C₂ ∧
          C₂ = -(1 / 2 : ℝ) *
            ψStar (fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ) ∧
          fderiv ℝ (fun u ↦ F (u, lam₀)) u₀ C₁ = -(1 / 2 : ℝ) •
            (fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ +
              (2 * C₂) • deriv (fun lam ↦ F (u₀, lam)) lam₀) ∧
          ∃ M ≥ (0 : ℝ), ∀ s ∈ Icc (-ε / 2) (ε / 2),
            ‖uCurve s - (u₀ + s • φ + s ^ 2 • C₁)‖ ≤ M * |s| ^ 3 ∧
              |lamCurve s - (lam₀ + C₂ * s ^ 2)| ≤ M * |s| ^ 3 := by
  obtain ⟨ε, hε, W, hW_open, hmem_W, hW_sub, uCurve, lamCurve, huC, hlamC, -, C₁, hφ₀_C₁, C₂,
    hW_iff, hinj, hu0, hdu0, hd2u, hlam0, hdlam0, hd2lam, hC₂, hL₀_C₁⟩ :=
    exists_banach_fold_jet hΩ hmem (le_trans (by norm_num) hk) hF hFold hφ hker hφ₀ hψ_ker hψ_val
  have hk3 : (3 : ℕ∞ω) ≤ k := WithTop.coe_le_coe.mpr hk
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := norm_sub_taylor_two_le_on_Icc hε (huC.of_le hk3)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := norm_sub_taylor_two_le_on_Icc hε (hlamC.of_le hk3)
  refine ⟨ε, hε, W, hW_open, hmem_W, hW_sub, uCurve, lamCurve, huC, hlamC, C₁, hφ₀_C₁, C₂, hW_iff,
    hinj, hu0, hdu0, hd2u, hlam0, hdlam0, hd2lam, hC₂, hL₀_C₁, max M₁ M₂, le_max_of_le_left hM₁_nn,
    fun s hs ↦ ⟨?_, ?_⟩⟩
  · have h1 := hM₁ s hs
    rw [hu0, hdu0, hd2u, smul_smul, smul_smul,
      show s ^ 2 * (1 / 2 : ℝ) * 2 = s ^ 2 by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) (by positivity))
  · have h2 := hM₂ s hs
    rw [hlam0, hdlam0, hd2lam, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs,
      show s ^ 2 * (1 / 2 * (2 * C₂)) = C₂ * s ^ 2 by ring] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) (by positivity))

end BanachFoldBranch

/-! ### 3. Simple Quadratic Fold Multiplicity -/

section SimpleQuadraticFoldDefs
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A point $(u_0, \lambda_0)$ is a **simple quadratic fold point** of
$F : E \times \mathbb{R} \to Y$ if it is a fold point, $F$ is $C^2$ at $(u_0, \lambda_0)$, and for
every nonzero $\varphi \in \ker D_u F(u_0, \lambda_0)$, the quadratic spatial Hessian
$D^2_u F(u_0, \lambda_0)(\varphi, \varphi)$ is outside $\mathrm{ran}\, D_u F(u_0, \lambda_0)$. -/
def IsSimpleQuadraticFoldAt (F : E × ℝ → Y) (u₀ : E) (lam₀ : ℝ) : Prop :=
  IsFoldPointAt F u₀ lam₀ ∧
    ContDiffAt ℝ 2 F (u₀, lam₀) ∧
    ∀ φ ∈ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker, φ ≠ 0 →
      fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ ∉
        (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range

/-- Definitional unfolding of `PaperLib.Bifurcation.IsSimpleQuadraticFoldAt`. -/
theorem isSimpleQuadraticFoldAt_def (F : E × ℝ → Y) (u₀ : E) (lam₀ : ℝ) :
    IsSimpleQuadraticFoldAt F u₀ lam₀ =
      (IsFoldPointAt F u₀ lam₀ ∧
        ContDiffAt ℝ 2 F (u₀, lam₀) ∧
        ∀ φ ∈ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker, φ ≠ 0 →
          fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ ∉
            (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range) := by rfl

@[grind =] theorem isSimpleQuadraticFoldAt_iff {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ} :
    IsSimpleQuadraticFoldAt F u₀ lam₀ ↔
      IsFoldPointAt F u₀ lam₀ ∧
        ContDiffAt ℝ 2 F (u₀, lam₀) ∧
        ∀ φ ∈ (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker, φ ≠ 0 →
          fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ ∉
            (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range := Iff.rfl

/-- Every simple quadratic fold point is a fold point. -/
theorem IsSimpleQuadraticFoldAt.isFoldPointAt {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ}
    (h : IsSimpleQuadraticFoldAt F u₀ lam₀) : IsFoldPointAt F u₀ lam₀ := h.1

/-- At a simple quadratic fold point, $F$ is $C^2$ at $(u_0, \lambda_0)$. -/
theorem IsSimpleQuadraticFoldAt.contDiffAt {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ}
    (h : IsSimpleQuadraticFoldAt F u₀ lam₀) : ContDiffAt ℝ 2 F (u₀, lam₀) := h.2.1

/-- Given a $C^2$ fold point $(u_0, \lambda_0)$ of $F$ and a nonzero generator $\varphi$ of
$\ker D_u F(u_0, \lambda_0)$, `IsSimpleQuadraticFoldAt F u₀ lam₀` holds if and only if
$D^2_u F(u_0, \lambda_0)(\varphi, \varphi) \notin \mathrm{ran}\, D_u F(u_0, \lambda_0)$. -/
theorem isSimpleQuadraticFoldAt_iff_notMem_range {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ}
    (hFold : IsFoldPointAt F u₀ lam₀) (hF2 : ContDiffAt ℝ 2 F (u₀, lam₀)) {φ : E} (hφ : φ ≠ 0)
    (hker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = Submodule.span ℝ {φ}) :
    IsSimpleQuadraticFoldAt F u₀ lam₀ ↔
      fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ ∉
        (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range := by
  rw [isSimpleQuadraticFoldAt_iff, and_iff_right hFold, and_iff_right hF2]
  refine ⟨fun h ↦ h φ (hker ▸ Submodule.mem_span_singleton_self φ) hφ,
    fun h φ' hφ'_ker hφ'_ne ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hker ▸ hφ'_ker)
  have hc : c ≠ 0 := fun hc0 ↦ hφ'_ne (by simp [hc0])
  rw [map_smul, map_smul, smul_apply, smul_smul]
  exact fun hmem ↦ h ((Submodule.smul_mem_iff _ (mul_ne_zero hc hc)).mp hmem)

/-- **Dual curvature criterion**: at a $C^2$ fold point $(u_0, \lambda_0)$ of $F$ with kernel
generator $\varphi$ and normalized cokernel functional $\psi^*$,
`IsSimpleQuadraticFoldAt F u₀ lam₀` holds if and only if the quadratic fold coefficient
$C_2 = -\frac{1}{2}\psi^*(D^2_u F(u_0, \lambda_0)(\varphi, \varphi))$ is nonzero. -/
theorem isSimpleQuadraticFoldAt_iff_c2_ne_zero {F : E × ℝ → Y} {u₀ : E} {lam₀ : ℝ}
    (hFold : IsFoldPointAt F u₀ lam₀) (hF2 : ContDiffAt ℝ 2 F (u₀, lam₀)) {φ : E} (hφ : φ ≠ 0)
    (hker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = Submodule.span ℝ {φ})
    {ψStar : Y →L[ℝ] ℝ} (hψ_ker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range ≤ ψStar.ker)
    (hψ_val : ψStar (deriv (fun lam ↦ F (u₀, lam)) lam₀) = 1) :
    IsSimpleQuadraticFoldAt F u₀ lam₀ ↔
      -(1 / 2 : ℝ) * ψStar (fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ) ≠ 0 := by
  rw [isSimpleQuadraticFoldAt_iff_notMem_range hFold hF2 hφ hker,
    ← hFold.ker_eq_range_of_range_le_ker hψ_ker hψ_val, mul_ne_zero_iff,
    and_iff_right (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  rfl

end SimpleQuadraticFoldDefs

section QuadraticFoldMultiplicity

private lemma exists_scalar_turning_point_pos {ψ : ℝ → ℝ} {lam₀ ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hψ : ContDiffOn ℝ 2 ψ (Ioo (-ε₁) ε₁)) (hψ0 : ψ 0 = lam₀) (hd0 : deriv ψ 0 = 0)
    (hdd : 0 < deriv (deriv ψ) 0) :
    ∃ ε ∈ Ioo 0 ε₁, (∀ s ∈ Icc (-ε) ε, s ≠ 0 → lam₀ < ψ s) ∧
      ∃ η_raw > (0 : ℝ), ∀ lam ∈ Ioo lam₀ (lam₀ + η_raw), ∃ s₁ ∈ Ioo (-ε) 0,
        ∃ s₂ ∈ Ioo 0 ε, {s ∈ Ioo (-ε) ε | ψ s = lam} = {s₁, s₂} := by
  have hψ1 : ContDiffOn ℝ 1 (deriv ψ) (Ioo (-ε₁) ε₁) :=
    hψ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (((hψ1.continuousOn_deriv_of_isOpen isOpen_Ioo
    le_rfl).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε₁⟩)).eventually (lt_mem_nhds hdd))
  let ε := min (ε₁ / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₁) (half_pos hδ)
  have hsub_Ioo : Icc (-ε) ε ⊆ Ioo (-ε₁) ε₁ := fun s hs ↦
    ⟨by linarith [hs.1, min_le_left (ε₁ / 2) (δ / 2)],
      by linarith [hs.2, min_le_left (ε₁ / 2) (δ / 2)]⟩
  have hd_mono : StrictMonoOn (deriv ψ) (Icc (-ε) ε) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hψ1.continuousOn.mono hsub_Ioo) fun s hs ↦ by
      have hs' := interior_subset hs
      apply hδ_ball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs'.1, min_le_right (ε₁ / 2) (δ / 2)],
        by linarith [hs'.2, min_le_right (ε₁ / 2) (δ / 2)]⟩
  have h0_Icc : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε_pos.le⟩
  have hcontL : ContinuousOn ψ (Icc (-ε) 0) :=
    hψ.continuousOn.mono fun s hs ↦ hsub_Ioo ⟨hs.1, by linarith [hs.2]⟩
  have hcontR : ContinuousOn ψ (Icc 0 ε) :=
    hψ.continuousOn.mono fun s hs ↦ hsub_Ioo ⟨by linarith [hs.1], hs.2⟩
  have hanti : StrictAntiOn ψ (Icc (-ε) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcontL fun s hs ↦ by
      rw [interior_Icc] at hs
      simpa [hd0] using hd_mono ⟨hs.1.le, by linarith [hs.2]⟩ h0_Icc hs.2
  have hmono : StrictMonoOn ψ (Icc 0 ε) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcontR fun s hs ↦ by
      rw [interior_Icc] at hs
      simpa [hd0] using hd_mono h0_Icc ⟨by linarith [hs.1], hs.2.le⟩ hs.1
  have hgt : ∀ s ∈ Icc (-ε) ε, s ≠ 0 → lam₀ < ψ s := fun s hs hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · simpa [hψ0] using hanti ⟨hs.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    · simpa [hψ0] using hmono ⟨le_rfl, hε_pos.le⟩ ⟨hgt'.le, hs.2⟩ hgt'
  let dL := ψ (-ε) - lam₀
  let dR := ψ ε - lam₀
  refine ⟨ε, ⟨hε_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁)⟩, hgt, min dL dR,
    lt_min (sub_pos.mpr (hgt (-ε) ⟨le_rfl, by linarith⟩ (by linarith)))
      (sub_pos.mpr (hgt ε ⟨by linarith, le_rfl⟩ (by linarith))), fun lam hlam ↦ ?_⟩
  obtain ⟨s₁, hs₁_Icc, hs₁_eq⟩ := intermediate_value_Icc' (by linarith : -ε ≤ 0) hcontL
    ⟨hψ0 ▸ hlam.1.le, by linarith [hlam.2, min_le_left dL dR]⟩
  obtain ⟨s₂, hs₂_Icc, hs₂_eq⟩ := intermediate_value_Icc hε_pos.le hcontR
    ⟨hψ0 ▸ hlam.1.le, by linarith [hlam.2, min_le_right dL dR]⟩
  have hs₁_Ioo : s₁ ∈ Ioo (-ε) 0 := ⟨lt_of_le_of_ne hs₁_Icc.1 fun h ↦ by
      linarith [show ψ (-ε) = lam from h ▸ hs₁_eq, hlam.2, min_le_left dL dR],
    lt_of_le_of_ne hs₁_Icc.2 fun h ↦ by linarith [show lam₀ = lam from hψ0 ▸ h ▸ hs₁_eq, hlam.1]⟩
  have hs₂_Ioo : s₂ ∈ Ioo 0 ε := ⟨lt_of_le_of_ne hs₂_Icc.1 fun h ↦ by
      linarith [show lam₀ = lam from hψ0 ▸ h.symm ▸ hs₂_eq, hlam.1],
    lt_of_le_of_ne hs₂_Icc.2 fun h ↦ by
      linarith [show ψ ε = lam from h ▸ hs₂_eq, hlam.2, min_le_right dL dR]⟩
  refine ⟨s₁, hs₁_Ioo, s₂, hs₂_Ioo, ?_⟩
  ext s
  simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hs_Ioo, hs_eq⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy s 0 with hlt | rfl | hgt'
    · exact Or.inl (hanti.injOn ⟨hs_Ioo.1.le, hlt.le⟩ hs₁_Icc (hs_eq.trans hs₁_eq.symm))
    · exact absurd (hψ0.symm.trans hs_eq) hlam.1.ne
    · exact Or.inr (hmono.injOn ⟨hgt'.le, hs_Ioo.2.le⟩ hs₂_Icc (hs_eq.trans hs₂_eq.symm))
  · rintro (rfl | rfl)
    · exact ⟨⟨hs₁_Ioo.1, by linarith [hs₁_Ioo.2]⟩, hs₁_eq⟩
    · exact ⟨⟨by linarith [hs₂_Ioo.1], hs₂_Ioo.2⟩, hs₂_eq⟩

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Supercritical (right-opening) quadratic fold multiplicity** ($C_2 > 0$): in a local open
product neighborhood $U_0 \times (\lambda_0 - \eta, \lambda_0 + \eta) \subseteq \Omega$, the
continued parameter curve satisfies `IsFoldOfOrder 2 lamCurve`, and $F(u, \lambda) = 0$ has zero
solutions in $U_0$ for $\lambda \in (\lambda_0 - \eta, \lambda_0)$, the unique solution $u_0$ at
$\lambda = \lambda_0$, and two distinct solutions in $U_0$ for
$\lambda \in (\lambda_0, \lambda_0 + \eta_0)$. -/
theorem exists_supercritical_fold_multiplicity {F : E × ℝ → Y} {Ω : Set (E × ℝ)} {u₀ : E}
    {lam₀ : ℝ} {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (u₀, lam₀) ∈ Ω) (hk : 2 ≤ k)
    (hF : ContDiffOn ℝ k F Ω) (hFold : IsFoldPointAt F u₀ lam₀) {φ : E} (hφ : φ ≠ 0)
    (hker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = Submodule.span ℝ {φ})
    {ψStar : Y →L[ℝ] ℝ} (hψ_ker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range ≤ ψStar.ker)
    (hψ_val : ψStar (deriv (fun lam ↦ F (u₀, lam)) lam₀) = 1)
    (hC₂ : 0 < -(1 / 2 : ℝ) * ψStar (fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ)) :
    ∃ U₀ : Set E, IsOpen U₀ ∧ u₀ ∈ U₀ ∧ ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      U₀ ×ˢ Ioo (lam₀ - η) (lam₀ + η) ⊆ Ω ∧
      ∃ uCurve : ℝ → E, ∃ lamCurve : ℝ → ℝ,
        ContDiffOn ℝ k uCurve (Ioo (-ε) ε) ∧
        ContDiffOn ℝ k lamCurve (Ioo (-ε) ε) ∧
        uCurve 0 = u₀ ∧ lamCurve 0 = lam₀ ∧ IsFoldOfOrder 2 lamCurve ∧
        (∀ s ∈ Ioo (-ε) ε, uCurve s ∈ U₀ ∧ lamCurve s ∈ Ioo (lam₀ - η) (lam₀ + η) ∧
          F (uCurve s, lamCurve s) = 0) ∧
        (∀ lam ∈ Ioo (lam₀ - η) lam₀, ∀ u ∈ U₀, F (u, lam) ≠ 0) ∧
        {u ∈ U₀ | F (u, lam₀) = 0} = {u₀} ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ lam ∈ Ioo lam₀ (lam₀ + η₀),
          ∃ u₁ ∈ U₀, ∃ u₂ ∈ U₀, u₁ ≠ u₂ ∧ {u ∈ U₀ | F (u, lam) = 0} = {u₁, u₂}) := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ φ (norm_ne_zero_iff.mpr hφ)
  let φ₀ : E →L[ℝ] ℝ := (‖φ‖⁻¹ : ℝ) • g
  have hφ₀ : φ₀ φ = 1 := by simp [φ₀, hg, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ)]
  obtain ⟨ε₀, hε₀, W, hW_open, hmem_W, hW_sub, uCurve, lamCurve, huC, hlamC, hcoord, -, -, C₂,
    hW_iff, -, hu0, -, -, hlam0, hdlam0, hd2lam, hC₂_eq, -⟩ :=
    exists_banach_fold_jet hΩ hmem hk hF hFold hφ hker hφ₀ hψ_ker hψ_val
  have hC₂_pos : 0 < C₂ := hC₂_eq ▸ hC₂
  have hW_nhds : W ∈ 𝓝 (u₀, lam₀) := hW_open.mem_nhds hmem_W
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
  obtain ⟨A_u, hA_u, B_lam, hB_lam, hAB_W⟩ := hW_nhds
  obtain ⟨U_base, hU_sub_A, hU_base_open, hu₀_base⟩ := mem_nhds_iff.mp hA_u
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp hB_lam
  have hIoo_η : Ioo (lam₀ - η) (lam₀ + η) = Metric.ball lam₀ η := (Real.ball_eq_Ioo lam₀ η).symm
  have hprod_W : U_base ×ˢ Ioo (lam₀ - η) (lam₀ + η) ⊆ W := fun ⟨u, lam⟩ ⟨hu, hlam⟩ ↦
    hAB_W ⟨hU_sub_A hu, hη_sub (hIoo_η ▸ hlam)⟩
  have hIoo₀ : Ioo (-ε₀) ε₀ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε₀
  have hu_cont : ContinuousAt uCurve 0 := (huC.continuousOn.continuousAt hIoo₀)
  have hlam_cont : ContinuousAt lamCurve 0 := (hlamC.continuousOn.continuousAt hIoo₀)
  obtain ⟨δ_c, hδ_c, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hu_cont.preimage_mem_nhds (hU_base_open.mem_nhds (hu0 ▸ hu₀_base)))
    (hlam_cont.preimage_mem_nhds (Ioo_mem_nhds (hlam0 ▸ sub_lt_self lam₀ hη)
      (hlam0 ▸ lt_add_of_pos_right lam₀ hη))))
  let ε₁ := min (ε₀ / 2) δ_c
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε₀) hδ_c
  have hε₁_sub₀ : Ioo (-ε₁) ε₁ ⊆ Ioo (-ε₀) ε₀ := fun s hs ↦
    ⟨by linarith [hs.1, min_le_left (ε₀ / 2) δ_c], by linarith [hs.2, min_le_left (ε₀ / 2) δ_c]⟩
  have hdd_pos : 0 < deriv (deriv lamCurve) 0 := by
    have h2 : deriv (deriv lamCurve) 0 = 2 * C₂ := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2lam
    linarith
  obtain ⟨ε, ⟨hε_pos, hε_lt₁⟩, hgt_lam₀, η_raw, hη_raw, htwo_raw⟩ :=
    exists_scalar_turning_point_pos hε₁_pos
      ((hlamC.mono hε₁_sub₀).of_le (WithTop.coe_le_coe.mpr hk)) hlam0 hdlam0 hdd_pos
  have hε_sub₁ : Ioo (-ε) ε ⊆ Ioo (-ε₁) ε₁ := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hε_sub₀ : Ioo (-ε) ε ⊆ Ioo (-ε₀) ε₀ := hε_sub₁.trans hε₁_sub₀
  let U₀ : Set E := U_base ∩ {u : E | φ₀ (u - u₀) ∈ Ioo (-ε) ε}
  have hU₀_open : IsOpen U₀ := hU_base_open.inter
    (isOpen_Ioo.preimage (φ₀.continuous.comp (continuous_id.sub continuous_const)))
  have hu₀_U₀ : u₀ ∈ U₀ := ⟨hu₀_base, by simp [hε_pos]⟩
  have hcurve_in : ∀ s ∈ Ioo (-ε) ε, uCurve s ∈ U₀ ∧ lamCurve s ∈ Ioo (lam₀ - η) (lam₀ + η) ∧
      F (uCurve s, lamCurve s) = 0 := by
    intro s hs
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ_c := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [(hε_sub₁ hs).1, min_le_right (ε₀ / 2) δ_c],
        by linarith [(hε_sub₁ hs).2, min_le_right (ε₀ / 2) δ_c]⟩
    have hu_in : uCurve s ∈ U₀ := ⟨(hδ_sub hs_ball).1, by
      change φ₀ (uCurve s - u₀) ∈ Ioo (-ε) ε
      rw [hcoord s (hε_sub₀ hs)]
      exact hs⟩
    have hlam_in : lamCurve s ∈ Ioo (lam₀ - η) (lam₀ + η) := by
      simpa [hlam0] using (hδ_sub hs_ball).2
    exact ⟨hu_in, hlam_in, (hW_iff _ (hprod_W ⟨hu_in.1, hlam_in⟩)).mpr ⟨s, hε_sub₀ hs, rfl⟩⟩
  have hsol_iff : ∀ lam ∈ Ioo (lam₀ - η) (lam₀ + η), ∀ u : E,
      (u ∈ U₀ ∧ F (u, lam) = 0) ↔ ∃ s ∈ Ioo (-ε) ε, u = uCurve s ∧ lamCurve s = lam := by
    intro lam hlam u
    refine ⟨fun ⟨huU₀, hFu⟩ ↦ ?_, ?_⟩
    · obtain ⟨s, hs₀, hp_eq⟩ := (hW_iff (u, lam) (hprod_W ⟨huU₀.1, hlam⟩)).mp hFu
      have hu_eq : u = uCurve s := congrArg Prod.fst hp_eq
      have hlam_eq : lam = lamCurve s := congrArg Prod.snd hp_eq
      have hs_in : s ∈ Ioo (-ε) ε := by
        have hmem_c : φ₀ (u - u₀) ∈ Ioo (-ε) ε := huU₀.2
        rwa [hu_eq, hcoord s hs₀] at hmem_c
      exact ⟨s, hs_in, hu_eq, hlam_eq.symm⟩
    · rintro ⟨s, hs, rfl, rfl⟩
      exact ⟨(hcurve_in s hs).1, (hcurve_in s hs).2.2⟩
  refine ⟨U₀, hU₀_open, hu₀_U₀, ε, hε_pos, η, hη,
    (prod_mono inter_subset_left Subset.rfl).trans (hprod_W.trans hW_sub), uCurve, lamCurve,
    huC.mono hε_sub₀, hlamC.mono hε_sub₀, hu0, hlam0,
    isFoldOfOrder_two_iff.mpr ⟨(hlamC.contDiffAt hIoo₀).of_le (WithTop.coe_le_coe.mpr hk), hdlam0,
      by linarith [hd2lam, hC₂_pos]⟩, hcurve_in, ?_, ?_, ?_⟩
  · intro lam hlam u huU₀ hFu
    obtain ⟨s, hs, -, rfl⟩ := (hsol_iff lam ⟨hlam.1, by linarith [hlam.2]⟩ u).mp ⟨huU₀, hFu⟩
    rcases eq_or_ne s 0 with rfl | hne
    · linarith [hlam.2]
    · linarith [hgt_lam₀ s ⟨hs.1.le, hs.2.le⟩ hne, hlam.2]
  · ext u
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    rw [hsol_iff lam₀ ⟨by linarith, by linarith⟩ u]
    refine ⟨?_, fun hu_eq ↦ ⟨0, ⟨by linarith, hε_pos⟩, hu_eq.trans hu0.symm, hlam0⟩⟩
    rintro ⟨s, hs, hu_s, hs_eq⟩
    rcases eq_or_ne s 0 with rfl | hne
    · exact hu_s.trans hu0
    · exact absurd hs_eq (hgt_lam₀ s ⟨hs.1.le, hs.2.le⟩ hne).ne'
  · refine ⟨min (η / 2) η_raw, ⟨lt_min (half_pos hη) hη_raw,
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)⟩, fun lam hlam ↦ ?_⟩
    obtain ⟨s₁, hs₁, s₂, hs₂, hset_s⟩ := htwo_raw lam
      ⟨hlam.1, by linarith [hlam.2, min_le_right (η / 2) η_raw]⟩
    have hs₁_Ioo : s₁ ∈ Ioo (-ε) ε := ⟨hs₁.1, by linarith [hs₁.2]⟩
    have hs₂_Ioo : s₂ ∈ Ioo (-ε) ε := ⟨by linarith [hs₂.1], hs₂.2⟩
    have hlam_η : lam ∈ Ioo (lam₀ - η) (lam₀ + η) :=
      ⟨by linarith [hlam.1], by linarith [hlam.2, min_le_left (η / 2) η_raw]⟩
    refine ⟨uCurve s₁, (hcurve_in s₁ hs₁_Ioo).1, uCurve s₂, (hcurve_in s₂ hs₂_Ioo).1,
      fun heq ↦ ?_, ?_⟩
    · have hs_eq : s₁ = s₂ := by
        rw [← hcoord s₁ (hε_sub₀ hs₁_Ioo), ← hcoord s₂ (hε_sub₀ hs₂_Ioo), heq]
      linarith [hs₁.2, hs₂.1]
    · ext u
      simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      rw [hsol_iff lam hlam_η u]
      refine ⟨?_, ?_⟩
      · rintro ⟨s, hs, hu_s, hs_lam⟩
        have hs_mem : s ∈ {t ∈ Ioo (-ε) ε | lamCurve t = lam} := ⟨hs, hs_lam⟩
        rw [hset_s] at hs_mem
        rcases hs_mem with rfl | rfl
        · exact Or.inl hu_s
        · exact Or.inr hu_s
      · rintro (hu_s | hu_s)
        · have hs₁_mem : s₁ ∈ {t ∈ Ioo (-ε) ε | lamCurve t = lam} := by rw [hset_s]; simp
          exact ⟨s₁, hs₁_Ioo, hu_s, hs₁_mem.2⟩
        · have hs₂_mem : s₂ ∈ {t ∈ Ioo (-ε) ε | lamCurve t = lam} := by rw [hset_s]; simp
          exact ⟨s₂, hs₂_Ioo, hu_s, hs₂_mem.2⟩

/-- **Subcritical (left-opening) quadratic fold multiplicity** ($C_2 < 0$): in a local open
product neighborhood $U_0 \times (\lambda_0 - \eta, \lambda_0 + \eta) \subseteq \Omega$, the
continued parameter curve satisfies `IsFoldOfOrder 2 lamCurve`, and $F(u, \lambda) = 0$ has zero
solutions in $U_0$ for $\lambda \in (\lambda_0, \lambda_0 + \eta)$, the unique solution $u_0$ at
$\lambda = \lambda_0$, and two distinct solutions in $U_0$ for
$\lambda \in (\lambda_0 - \eta_0, \lambda_0)$. -/
theorem exists_subcritical_fold_multiplicity {F : E × ℝ → Y} {Ω : Set (E × ℝ)} {u₀ : E}
    {lam₀ : ℝ} {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (u₀, lam₀) ∈ Ω) (hk : 2 ≤ k)
    (hF : ContDiffOn ℝ k F Ω) (hFold : IsFoldPointAt F u₀ lam₀) {φ : E} (hφ : φ ≠ 0)
    (hker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).ker = Submodule.span ℝ {φ})
    {ψStar : Y →L[ℝ] ℝ} (hψ_ker : (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range ≤ ψStar.ker)
    (hψ_val : ψStar (deriv (fun lam ↦ F (u₀, lam)) lam₀) = 1)
    (hC₂ : -(1 / 2 : ℝ) * ψStar (fderiv ℝ (fderiv ℝ (fun u ↦ F (u, lam₀))) u₀ φ φ) < 0) :
    ∃ U₀ : Set E, IsOpen U₀ ∧ u₀ ∈ U₀ ∧ ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      U₀ ×ˢ Ioo (lam₀ - η) (lam₀ + η) ⊆ Ω ∧
      ∃ uCurve : ℝ → E, ∃ lamCurve : ℝ → ℝ,
        ContDiffOn ℝ k uCurve (Ioo (-ε) ε) ∧
        ContDiffOn ℝ k lamCurve (Ioo (-ε) ε) ∧
        uCurve 0 = u₀ ∧ lamCurve 0 = lam₀ ∧ IsFoldOfOrder 2 lamCurve ∧
        (∀ s ∈ Ioo (-ε) ε, uCurve s ∈ U₀ ∧ lamCurve s ∈ Ioo (lam₀ - η) (lam₀ + η) ∧
          F (uCurve s, lamCurve s) = 0) ∧
        (∀ lam ∈ Ioo lam₀ (lam₀ + η), ∀ u ∈ U₀, F (u, lam) ≠ 0) ∧
        {u ∈ U₀ | F (u, lam₀) = 0} = {u₀} ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ lam ∈ Ioo (lam₀ - η₀) lam₀,
          ∃ u₁ ∈ U₀, ∃ u₂ ∈ U₀, u₁ ≠ u₂ ∧ {u ∈ U₀ | F (u, lam) = 0} = {u₁, u₂}) := by
  let ρ : E × ℝ → E × ℝ := fun p ↦ (p.1, 2 * lam₀ - p.2)
  have hρ_cd : ContDiff ℝ ⊤ ρ := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have hρ_base : ρ (u₀, lam₀) = (u₀, lam₀) := Prod.ext rfl (by ring)
  let F_flip : E × ℝ → Y := F ∘ ρ
  let Ω_flip : Set (E × ℝ) := ρ ⁻¹' Ω
  have hΩ_flip : IsOpen Ω_flip := hΩ.preimage hρ_cd.continuous
  have hmem_flip : (u₀, lam₀) ∈ Ω_flip := by simp [Ω_flip, hρ_base, hmem]
  have hF_flip : ContDiffOn ℝ k F_flip Ω_flip :=
    hF.comp (hρ_cd.contDiffOn.of_le le_top) fun _ hp ↦ hp
  have hslice_eq : (fun u ↦ F_flip (u, lam₀)) = fun u ↦ F (u, lam₀) := by
    ext u; dsimp [F_flip, ρ]; congr 2; ring
  have hderiv_flip : deriv (fun lam ↦ F_flip (u₀, lam)) lam₀ =
      -deriv (fun lam ↦ F (u₀, lam)) lam₀ := by
    have hcomp : (fun lam ↦ F_flip (u₀, lam)) = (fun μ ↦ F (u₀, μ)) ∘ fun lam ↦ 2 * lam₀ - lam :=
      rfl
    have hlin : HasDerivAt (fun lam : ℝ ↦ 2 * lam₀ - lam) (-1) lam₀ :=
      ((hasDerivAt_const lam₀ (2 * lam₀)).sub (hasDerivAt_id lam₀)).congr_deriv (by ring)
    have hF_d : DifferentiableAt ℝ (fun μ ↦ F (u₀, μ)) lam₀ := by
      have hFd := (hF.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt
        (fun h0 ↦ absurd (WithTop.coe_inj.mp h0 ▸ hk) (by decide))
      exact (hFd.hasFDerivAt.comp_hasDerivAt lam₀
        ((hasDerivAt_const lam₀ u₀).prodMk (hasDerivAt_id lam₀))).differentiableAt
    have hF_at : HasDerivAt (fun μ ↦ F (u₀, μ)) (deriv (fun lam ↦ F (u₀, lam)) lam₀)
        (2 * lam₀ - lam₀) := by
      rw [show 2 * lam₀ - lam₀ = lam₀ by ring]
      exact hF_d.hasDerivAt
    rw [hcomp, (HasDerivAt.scomp lam₀ hF_at hlin).deriv]
    simp
  have hFold_flip : IsFoldPointAt F_flip u₀ lam₀ := by
    refine ⟨by simp [F_flip, hρ_base, hFold.apply_eq_zero],
      (hρ_base ▸ hFold.differentiableAt).comp (u₀, lam₀)
        (hρ_cd.contDiffAt.differentiableAt (by simp)), ?_, ?_, ?_, ?_⟩
    · rw [hslice_eq]; exact hFold.isFredholm
    · rw [hslice_eq]; exact hFold.index_eq_zero
    · rw [hslice_eq]; exact hFold.finrank_ker_eq_one
    · rw [hslice_eq, hderiv_flip]
      exact fun hmem_r ↦ hFold.deriv_notMem_range
        (by simpa using (fderiv ℝ (fun u ↦ F (u, lam₀)) u₀).range.neg_mem hmem_r)
  have hker_flip : (fderiv ℝ (fun u ↦ F_flip (u, lam₀)) u₀).ker = Submodule.span ℝ {φ} := by
    rw [hslice_eq]; exact hker
  have hψ_ker_flip : (fderiv ℝ (fun u ↦ F_flip (u, lam₀)) u₀).range ≤ (-ψStar).ker := by
    rw [hslice_eq]
    intro y hy
    change -ψStar y = 0
    rw [show ψStar y = 0 from hψ_ker hy, neg_zero]
  have hψ_val_flip : (-ψStar) (deriv (fun lam ↦ F_flip (u₀, lam)) lam₀) = 1 := by
    rw [hderiv_flip, neg_apply, map_neg, neg_neg, hψ_val]
  have hC₂_flip : 0 < -(1 / 2 : ℝ) *
      (-ψStar) (fderiv ℝ (fderiv ℝ (fun u ↦ F_flip (u, lam₀))) u₀ φ φ) := by
    rw [hslice_eq, neg_apply]
    linarith
  obtain ⟨U₀, hU₀_open, hu₀_U₀, ε, hε, η, hη, hsub_flip, uCurve, lamCurve_flip, huC, hlamC_flip,
    hu0, hlam0_flip, horder_flip, hcurve_flip, hno_flip, huniq_flip, η₀, hη₀, htwo_flip⟩ :=
    exists_supercritical_fold_multiplicity hΩ_flip hmem_flip hk hF_flip hFold_flip hφ hker_flip
      hψ_ker_flip hψ_val_flip hC₂_flip
  let lamCurve : ℝ → ℝ := fun s ↦ 2 * lam₀ - lamCurve_flip s
  have hlamC : ContDiffOn ℝ k lamCurve (Ioo (-ε) ε) := contDiffOn_const.sub hlamC_flip
  have horder : IsFoldOfOrder 2 lamCurve := by
    rw [isFoldOfOrder_two_iff] at horder_flip ⊢
    have hcd : ContDiffAt ℝ 2 lamCurve 0 := contDiffAt_const.sub horder_flip.1
    have hd1 : deriv lamCurve 0 = -deriv lamCurve_flip 0 := by simp [lamCurve]
    have hd2 : iteratedDeriv 2 lamCurve 0 = -iteratedDeriv 2 lamCurve_flip 0 := by
      have hev : deriv lamCurve =ᶠ[𝓝 (0 : ℝ)] fun s ↦ -deriv lamCurve_flip s :=
        Eventually.of_forall fun s ↦ by simp [lamCurve]
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv.fun_neg,
        iteratedDeriv_succ, iteratedDeriv_one]
    exact ⟨hcd, by rw [hd1, horder_flip.2.1, neg_zero],
      by rw [hd2, neg_ne_zero]; exact horder_flip.2.2⟩
  refine ⟨U₀, hU₀_open, hu₀_U₀, ε, hε, η, hη, fun ⟨u, lam⟩ ⟨hu, hlam⟩ ↦ ?_, uCurve, lamCurve, huC,
    hlamC, hu0, by simp [lamCurve, hlam0_flip]; ring, horder, fun s hs ↦ ?_,
    fun lam hlam u huU₀ ↦ ?_, ?_, η₀, hη₀, fun lam hlam ↦ ?_⟩
  · dsimp only at hu hlam
    have h1 := @hsub_flip (u, 2 * lam₀ - lam) ⟨hu, by linarith [hlam.2], by linarith [hlam.1]⟩
    simpa [Ω_flip, ρ, show 2 * lam₀ - (2 * lam₀ - lam) = lam by ring] using h1
  · obtain ⟨hu_s, hlam_s, hF_s⟩ := hcurve_flip s hs
    exact ⟨hu_s, ⟨by linarith [hlam_s.2], by linarith [hlam_s.1]⟩,
      by simpa [F_flip, ρ, lamCurve] using hF_s⟩
  · have h1 := hno_flip (2 * lam₀ - lam) ⟨by linarith [hlam.2], by linarith [hlam.1]⟩ u huU₀
    simpa [F_flip, ρ, show 2 * lam₀ - (2 * lam₀ - lam) = lam by ring] using h1
  · simpa [F_flip, ρ, show 2 * lam₀ - lam₀ = lam₀ by ring] using huniq_flip
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne, hset⟩ :=
      htwo_flip (2 * lam₀ - lam) ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
    exact ⟨u₁, hu₁, u₂, hu₂, hne,
      by simpa [F_flip, ρ, show 2 * lam₀ - (2 * lam₀ - lam) = lam by ring] using hset⟩

end QuadraticFoldMultiplicity

/-! ### 4. Concrete Infinite-Dimensional and Higher-Order Fold Witnesses -/

section FoldWitnesses

/-- Concrete family of smooth nonlinear operators on the infinite-dimensional real Hilbert space
$\ell^2(\mathbb{N}) = \mathrm{lp}(\mathbb{N}, 2)$:
$F_a(u, \lambda) = (\lambda + a u_0^2) e_0 + (u - u_0 e_0)$, where $e_0 = \mathrm{single}(0, 1)$. -/
noncomputable def l2FoldMap (a : ℝ) (p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (p.2 + a * (p.1 0) ^ 2) • lp.single 2 0 (1 : ℝ) + (p.1 - (p.1 0) • lp.single 2 0 (1 : ℝ))

/-- Definitional formula for `PaperLib.Bifurcation.l2FoldMap`. -/
theorem l2FoldMap_def (a : ℝ) :
    l2FoldMap a = fun p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ ↦
      (p.2 + a * (p.1 0) ^ 2) • lp.single 2 0 (1 : ℝ) +
        (p.1 - (p.1 0) • lp.single 2 0 (1 : ℝ)) := by rfl

@[simp, grind =] theorem l2FoldMap_apply (a : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2) (lam : ℝ) :
    l2FoldMap a (u, lam) =
      (lam + a * (u 0) ^ 2) • lp.single 2 0 (1 : ℝ) + (u - (u 0) • lp.single 2 0 (1 : ℝ)) := by rfl

/-- Continuous linear coordinate functional $u \mapsto u_0 = \langle e_0, u \rangle$ on
$\ell^2(\mathbb{N})$. -/
noncomputable def l2CoordZeroCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
  innerSL ℝ (lp.single 2 0 (1 : ℝ))

@[simp, grind =] theorem l2CoordZeroCLM_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2CoordZeroCLM u = u 0 := by
  change ⟪lp.single 2 0 (1 : ℝ), u⟫_ℝ = u 0
  rw [lp.inner_single_left]
  simp

/-- `l2FoldMap a` is globally $C^\infty$ on $\ell^2(\mathbb{N}) \times \mathbb{R}$. -/
theorem contDiff_l2FoldMap (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (l2FoldMap a) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have heq : l2FoldMap a = fun p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ ↦
      (p.2 + a * (l2CoordZeroCLM p.1) ^ 2) • e₀ + (p.1 - (l2CoordZeroCLM p.1) • e₀) := by
    ext ⟨u, lam⟩ : 1
    simp [e₀]
  rw [heq]
  fun_prop

private lemma fderiv_l2FoldMap_zero (a : ℝ) :
    fderiv ℝ (fun u ↦ l2FoldMap a (u, 0)) 0 =
      ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
        (ContinuousLinearMap.toSpanSingleton ℝ
          (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)).comp l2CoordZeroCLM := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let Q : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.toSpanSingleton ℝ e₀).comp l2CoordZeroCLM
  have heq : (fun u ↦ l2FoldMap a (u, 0)) =
      fun u ↦ (a * (l2CoordZeroCLM u) ^ 2) • e₀ + Q u := by
    ext u : 1
    simp [Q, e₀]
  rw [heq]
  have hquad : HasFDerivAt (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      (a * (l2CoordZeroCLM u) ^ 2) • e₀)
      (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) 0 := by
    have hsq : HasFDerivAt (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ a * (l2CoordZeroCLM u) ^ 2)
        ((a * (2 * l2CoordZeroCLM 0)) • l2CoordZeroCLM) 0 := by
      have h1 := ((hasDerivAt_pow 2 (l2CoordZeroCLM 0)).comp_hasFDerivAt 0
        l2CoordZeroCLM.hasFDerivAt).const_mul a
      simpa [pow_one, smul_smul, mul_comm a] using h1
    simpa using hsq.smul_const e₀
  have hsum : HasFDerivAt (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      (a * (l2CoordZeroCLM u) ^ 2) • e₀ + Q u) (0 + Q) 0 :=
    hquad.add (Q.hasFDerivAt (x := 0))
  rw [hsum.fderiv, zero_add]

private lemma fderiv_l2FoldMap_zero_apply (a : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    fderiv ℝ (fun v ↦ l2FoldMap a (v, 0)) 0 u = u - (u 0) • lp.single 2 0 (1 : ℝ) := by
  rw [fderiv_l2FoldMap_zero]
  simp

private lemma ker_fderiv_l2FoldMap_zero (a : ℝ) :
    (fderiv ℝ (fun u ↦ l2FoldMap a (u, 0)) 0).ker =
      Submodule.span ℝ {(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)} := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_l2FoldMap_zero_apply, sub_eq_zero,
    Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨u 0, h.symm⟩, ?_⟩
  rintro ⟨c, rfl⟩
  simp

private lemma range_fderiv_l2FoldMap_zero (a : ℝ) :
    (fderiv ℝ (fun u ↦ l2FoldMap a (u, 0)) 0).range = l2CoordZeroCLM.ker := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_l2FoldMap_zero_apply, map_sub, map_smul,
      l2CoordZeroCLM_apply, l2CoordZeroCLM_apply]
    simp
  · have hy0 : y 0 = 0 := by rwa [← l2CoordZeroCLM_apply]
    refine ⟨y, ?_⟩
    rw [fderiv_l2FoldMap_zero_apply, hy0, zero_smul, sub_zero]

private lemma deriv_param_l2FoldMap_zero (a : ℝ) :
    deriv (fun lam ↦ l2FoldMap a (0, lam)) 0 =
      (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have heq : (fun lam : ℝ ↦ l2FoldMap a (0, lam)) = fun lam ↦ lam • e₀ := by
    ext lam : 1
    simp [e₀]
  rw [heq]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).deriv

/-- For every $a \in \mathbb{R}$, $(0, 0)$ is a fold point of `l2FoldMap a` on
$\ell^2(\mathbb{N})$. -/
theorem isFoldPointAt_l2FoldMap (a : ℝ) : IsFoldPointAt (l2FoldMap a) 0 0 := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u 0) h0
    simp [e₀] at this
  let K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    -((ContinuousLinearMap.toSpanSingleton ℝ e₀).comp l2CoordZeroCLM)
  have hK_fin : LinearMap.HasFiniteRange (K : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
    change LinearMap.HasFiniteRange
      ((-ContinuousLinearMap.toSpanSingleton ℝ e₀ : ℝ →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).comp
        (l2CoordZeroCLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ))
    exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  have hL_eq : fderiv ℝ (fun u ↦ l2FoldMap a (u, 0)) 0 =
      ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + K := by
    rw [fderiv_l2FoldMap_zero, sub_eq_add_neg]
  refine ⟨by simp, (contDiff_l2FoldMap a).contDiffAt.differentiableAt (by simp), ?_, ?_, ?_, ?_⟩
  · rw [hL_eq]
    exact ContinuousLinearMap.IsFredholm.id.add_hasFiniteRange hK_fin
  · rw [hL_eq, ContinuousLinearMap.index_add_of_hasFiniteRange .id hK_fin,
      ContinuousLinearMap.index_id]
  · rw [ker_fderiv_l2FoldMap_zero]
    exact finrank_span_singleton he₀
  · rw [deriv_param_l2FoldMap_zero, range_fderiv_l2FoldMap_zero]
    intro hmem
    have h1 : l2CoordZeroCLM e₀ = 0 := hmem
    simp [e₀] at h1

/-- Spatial Hessian evaluation $D^2_u F_a(0, 0)(e_0, e_0) = 2 a e_0$ for `l2FoldMap a`. -/
theorem hessian_l2FoldMap_zero (a : ℝ) :
    fderiv ℝ (fderiv ℝ (fun u ↦ l2FoldMap a (u, 0))) 0
        (lp.single 2 0 (1 : ℝ)) (lp.single 2 0 (1 : ℝ)) =
      (2 * a) • lp.single 2 0 (1 : ℝ) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hc2 : ContDiffAt ℝ 2 (fun u ↦ l2FoldMap a (u, 0)) (0 + (0 : ℝ) • e₀) :=
    ((contDiff_l2FoldMap a).comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le le_top
  change fderiv ℝ (fderiv ℝ (fun u ↦ l2FoldMap a (u, 0))) 0 e₀ e₀ = (2 * a) • e₀
  rw [show (0 : lp (fun _ : ℕ ↦ ℝ) 2) = 0 + (0 : ℝ) • e₀ by simp, ← hc2.deriv_deriv_comp_add_smul]
  have hline : (fun s : ℝ ↦ l2FoldMap a (0 + s • e₀, 0)) = fun s ↦ (a * s ^ 2) • e₀ := by
    ext s : 1
    simp [e₀, mul_comm a]
  rw [hline]
  have hd1 : deriv (fun s : ℝ ↦ (a * s ^ 2) • e₀) = fun s ↦ ((2 * a) * s) • e₀ := by
    ext s : 1
    have h := (((hasDerivAt_pow 2 s).const_mul a).smul_const e₀).deriv
    simpa [pow_one, mul_comm, mul_left_comm] using h
  rw [hd1]
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * a)).smul_const e₀).deriv

/-- On $\ell^2(\mathbb{N})$, `l2FoldMap a` has a simple quadratic fold at $(0, 0)$ if and only if
$a \ne 0$. -/
theorem isSimpleQuadraticFoldAt_l2FoldMap_iff (a : ℝ) :
    IsSimpleQuadraticFoldAt (l2FoldMap a) 0 0 ↔ a ≠ 0 := by
  have he₀ : (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u 0) h0
    simp at this
  have hF2 : ContDiffAt ℝ 2 (l2FoldMap a) (0, 0) :=
    (contDiff_l2FoldMap a).contDiffAt.of_le le_top
  rw [isSimpleQuadraticFoldAt_iff_notMem_range (isFoldPointAt_l2FoldMap a) hF2 he₀
    (ker_fderiv_l2FoldMap_zero a), hessian_l2FoldMap_zero, range_fderiv_l2FoldMap_zero]
  change l2CoordZeroCLM ((2 * a) • lp.single 2 0 (1 : ℝ)) ≠ 0 ↔ a ≠ 0
  rw [map_smul, l2CoordZeroCLM_apply]
  simp

/-- Degenerate non-quadratic fold benchmark: `l2FoldMap 0` has a fold point at $(0, 0)$ that is not
a simple quadratic fold. -/
theorem not_isSimpleQuadraticFoldAt_l2FoldMap_zero :
    ¬ IsSimpleQuadraticFoldAt (l2FoldMap 0) 0 0 := by
  rw [isSimpleQuadraticFoldAt_l2FoldMap_iff]
  exact not_not.mpr rfl

/-- Concrete infinite-dimensional $\ell^2(\mathbb{N})$ simple quadratic fold witness at
$a = 1 / 2$ with quadratic fold coefficient $C_2 = -1 / 2 < 0$. -/
theorem isSimpleQuadraticFoldAt_l2FoldMap_half :
    IsSimpleQuadraticFoldAt (l2FoldMap (1 / 2)) 0 0 ∧
      -(1 / 2 : ℝ) * l2CoordZeroCLM
        (fderiv ℝ (fderiv ℝ (fun u ↦ l2FoldMap (1 / 2) (u, 0))) 0
          (lp.single 2 0 (1 : ℝ)) (lp.single 2 0 (1 : ℝ))) = -1 / 2 := by
  refine ⟨(isSimpleQuadraticFoldAt_l2FoldMap_iff (1 / 2)).mpr (by norm_num), ?_⟩
  rw [hessian_l2FoldMap_zero, map_smul, l2CoordZeroCLM_apply, lp.single_apply_self]
  norm_num

/-- Concrete infinite-dimensional $\ell^2(\mathbb{N})$ simple quadratic fold witness at $a = 1$,
corresponding to $(u, \lambda) \mapsto (\lambda + u_0^2) e_0 + (u - u_0 e_0)$, with normalized
unit-free generator $\varphi = 2^{-1/2} e_0$ giving $C_2 = -1 / 2 < 0$ (and $C_2 = -1 < 0$ at
$\varphi = e_0$). -/
theorem isSimpleQuadraticFoldAt_l2FoldMap_one :
    IsSimpleQuadraticFoldAt (l2FoldMap 1) 0 0 ∧
      -(1 / 2 : ℝ) * l2CoordZeroCLM
        (fderiv ℝ (fderiv ℝ (fun u ↦ l2FoldMap 1 (u, 0))) 0
          (lp.single 2 0 (1 : ℝ)) (lp.single 2 0 (1 : ℝ))) = -1 := by
  refine ⟨(isSimpleQuadraticFoldAt_l2FoldMap_iff 1).mpr one_ne_zero, ?_⟩
  rw [hessian_l2FoldMap_zero, map_smul, l2CoordZeroCLM_apply, lp.single_apply_self]
  norm_num

/-- End-to-end infinite-dimensional subcritical fold multiplicity witness on $\ell^2(\mathbb{N})$
for `l2FoldMap (1 / 2)` ($C_2 = -1 / 2 < 0$). -/
private theorem exists_subcritical_l2FoldMap_half_witness :
    ∃ U₀ : Set (lp (fun _ : ℕ ↦ ℝ) 2), IsOpen U₀ ∧ 0 ∈ U₀ ∧ ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ∃ uCurve : ℝ → lp (fun _ : ℕ ↦ ℝ) 2, ∃ lamCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) uCurve (Ioo (-ε) ε) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) lamCurve (Ioo (-ε) ε) ∧
        uCurve 0 = 0 ∧ lamCurve 0 = 0 ∧ IsFoldOfOrder 2 lamCurve ∧
        (∀ lam ∈ Ioo 0 η, ∀ u ∈ U₀, l2FoldMap (1 / 2) (u, lam) ≠ 0) ∧
        {u ∈ U₀ | l2FoldMap (1 / 2) (u, 0) = 0} = {0} ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ lam ∈ Ioo (-η₀) 0,
          ∃ u₁ ∈ U₀, ∃ u₂ ∈ U₀, u₁ ≠ u₂ ∧
            {u ∈ U₀ | l2FoldMap (1 / 2) (u, lam) = 0} = {u₁, u₂}) := by
  have he₀ : (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u 0) h0
    simp at this
  have hC₂ : -(1 / 2 : ℝ) * l2CoordZeroCLM
      (fderiv ℝ (fderiv ℝ (fun u ↦ l2FoldMap (1 / 2) (u, 0))) 0
        (lp.single 2 0 (1 : ℝ)) (lp.single 2 0 (1 : ℝ))) < 0 := by
    rw [isSimpleQuadraticFoldAt_l2FoldMap_half.2]
    norm_num
  obtain ⟨U₀, hU₀, h0U₀, ε, hε, η, hη, -, uCurve, lamCurve, huC, hlamC, hu0, hlam0, hord, -,
    hno, huniq, η₀, hη₀, htwo⟩ :=
    exists_subcritical_fold_multiplicity (Ω := univ) isOpen_univ trivial (le_top : 2 ≤ (⊤ : ℕ∞))
      ((contDiff_l2FoldMap (1 / 2)).contDiffOn.of_le le_top)
      (isFoldPointAt_l2FoldMap (1 / 2)) he₀
      (ker_fderiv_l2FoldMap_zero (1 / 2)) (range_fderiv_l2FoldMap_zero (1 / 2)).le
      (by rw [deriv_param_l2FoldMap_zero]; simp) hC₂
  exact ⟨U₀, hU₀, h0U₀, ε, hε, η, hη, uCurve, lamCurve, huC, hlamC, hu0, hlam0, hord,
    by simpa using hno, huniq, η₀, hη₀, by simpa using htwo⟩

/-- The cubic curve $s \mapsto s^3$ has a fold of order $3$ at $s = 0$. -/
theorem isFoldOfOrder_three_cube : IsFoldOfOrder 3 (fun s : ℝ ↦ s ^ 3) := by
  have hd1 : deriv (fun s : ℝ ↦ s ^ 3) = fun s ↦ 3 * s ^ 2 := by
    ext s
    rw [(hasDerivAt_pow 3 s).deriv]
    ring
  have hd2 : deriv (deriv (fun s : ℝ ↦ s ^ 3)) = fun s ↦ 6 * s := by
    rw [hd1]
    ext s
    rw [((hasDerivAt_pow 2 s).const_mul 3).deriv]
    ring
  have hd3 : deriv (deriv (deriv (fun s : ℝ ↦ s ^ 3))) 0 = 6 := by
    have h6 : HasDerivAt (fun s : ℝ ↦ 6 * s) (6 * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul 6
    rw [hd2, h6.deriv]
    ring
  rw [isFoldOfOrder_iff]
  refine ⟨by norm_num, (contDiff_id.pow 3).contDiffAt, fun j hj1 hj3 ↦ ?_, ?_⟩
  · interval_cases j
    · rw [iteratedDeriv_one, hd1]; ring
    · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; ring
  · rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hd3]
    norm_num

/-- The cubic curve $s \mapsto s^3$ does not have a fold of order $2$ at $s = 0$. -/
theorem not_isFoldOfOrder_two_cube : ¬ IsFoldOfOrder 2 (fun s : ℝ ↦ s ^ 3) := fun h2 ↦
  absurd (h2.eq_of_isFoldOfOrder isFoldOfOrder_three_cube) (by decide)

end FoldWitnesses

end PaperLib.Bifurcation
