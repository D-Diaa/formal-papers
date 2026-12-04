/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Linear Elliptic and Monge–Ampère Dirichlet Solvers

Explicit double-integration Dirichlet solvers on bounded nonempty open convex domains
`Ω ⊆ EuclideanSpace ℝ (Fin 1)` (isometric to open intervals `(a, b) ⊆ ℝ`), proved under
standard Lean axioms. In dimension `n = 1`:

* `mongeAmpereDet u x = (u ∘ PaperLib.PDE.oneDimEquiv.symm)'' (x 0)`,
* `mongeAmpereCofactor u x = 1`,
* `nonDivergenceOp A 0 0 w x = A x 0 0 * (w ∘ PaperLib.PDE.oneDimEquiv.symm)'' (x 0)`.

Thus both the linear elliptic Dirichlet problem (`C^{k+2,α}` existence, uniqueness, and explicit
a priori estimates for arbitrary `k : ℕ`) and the Monge–Ampère Dirichlet problem (`C^{4,γ}` convex
existence, uniqueness, and explicit a priori estimates) reduce directly to the Fundamental Theorem
of Calculus via `PaperLib.PDE.oneDimDoubleIntegral`.

## Main definitions

* `PaperLib.PDE.oneDimEquiv`: canonical linear isometry equivalence
  `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`.
* `PaperLib.PDE.oneDimDoubleIntegral`: explicit double-integral Dirichlet solver on `[a, b]`.

## Main results

* `PaperLib.PDE.exists_Ioo_of_isOpen_isBounded_convex_real`,
  `PaperLib.PDE.exists_Ioo_of_oneDim_domain`: characterization of bounded nonempty open convex
  domains in `ℝ` and `ℝ¹`.
* `PaperLib.PDE.norm_iteratedFDeriv_comp_oneDimEquiv`,
  `PaperLib.PDE.edist_iteratedFDeriv_comp_oneDimEquiv`,
  `PaperLib.PDE.fderiv_fderiv_comp_oneDimEquiv`: iterated Fréchet derivative norm, extended
  distance, and second-derivative identities under `oneDimEquiv`.
* `PaperLib.PDE.mongeAmpereCofactor_oneDim`, `PaperLib.PDE.nonDivergenceOp_oneDim`,
  `PaperLib.PDE.mongeAmpereDet_comp_oneDimEquiv`: 1D reductions of the Monge–Ampère cofactor,
  non-divergence elliptic operator, and determinant.
* `PaperLib.PDE.continuousOn_oneDimDoubleIntegral`, `PaperLib.PDE.deriv_oneDimDoubleIntegral`,
  `PaperLib.PDE.deriv_deriv_oneDimDoubleIntegral`,
  `PaperLib.PDE.iteratedDeriv_succ_succ_oneDimDoubleIntegral`,
  `PaperLib.PDE.contDiffOn_oneDimDoubleIntegral`, `PaperLib.PDE.norm_oneDimDoubleIntegral_le`,
  `PaperLib.PDE.norm_deriv_oneDimDoubleIntegral_le`, `PaperLib.PDE.convexOn_oneDimDoubleIntegral`,
  `PaperLib.PDE.eqOn_of_deriv_deriv_eq_Ioo`: boundary, regularity, derivative, a priori bound,
  convexity, and uniqueness properties of the double-integral solver.
* `PaperLib.PDE.oneDim_dirichlet_existsUnique`: 1D linear elliptic Dirichlet problem (`C^{k+2,α}`
  existence, uniqueness, and a priori bounds).
* `PaperLib.PDE.oneDim_mongeAmpere_dirichlet_existsUnique`: 1D Monge–Ampère Dirichlet problem
  (`C^{4,γ}` convex existence, uniqueness, and a priori bounds).

## References

* Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, New York, 2010, `doi:10.1007/978-0-387-70914-7`.
* Yehuda Pinchover and Jacob Rubinstein, *An Introduction to Partial Differential Equations*,
  Cambridge University Press, 2005, `doi:10.1017/cbo9780511801228`.
* David Gilbarg and Lars Hörmander, *Intermediate Schauder estimates*, Arch. Ration. Mech. Anal.
  74 (1980), no. 4, 297–318, `doi:10.1007/bf00249677`.
* Shmuel Agmon, Avron Douglis, and Louis Nirenberg, *Estimates near the boundary for solutions of
  elliptic partial differential equations satisfying general boundary conditions. I*, Comm. Pure
  Appl. Math. 12 (1959), no. 4, 623–727, `doi:10.1002/cpa.3160120405`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

section OneDimGeometry

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
@[expose] def oneDimEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by
    ext i
    fin_cases i
    simp
  right_inv t := by simp
  map_add' x y := by simp
  map_smul' c x := by simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- Forward coordinate evaluation of `oneDimEquiv`. -/
@[simp]
theorem oneDimEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) : oneDimEquiv x = x 0 := rfl

/-- Inverse coordinate evaluation of `oneDimEquiv`. -/
@[simp]
theorem oneDimEquiv_symm_apply (t : ℝ) (i : Fin 1) : oneDimEquiv.symm t i = t := by
  fin_cases i
  change (EuclideanSpace.single (0 : Fin 1) t).ofLp 0 = t
  simp

private lemma exists_sub_add_mem_of_isOpen {I : Set ℝ} (hopen : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ δ > 0, x - δ ∈ I ∧ x + δ ∈ I := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hx
  refine ⟨ε / 2, half_pos hε, hball ?_, hball ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    linarith
  · rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
      abs_of_pos (half_pos hε)]
    linarith

/-- Every bounded nonempty open convex subset of `ℝ` is an open interval `(a, b)` with `a < b`. -/
theorem exists_Ioo_of_isOpen_isBounded_convex_real {I : Set ℝ}
    (hopen : IsOpen I) (hbdd : Bornology.IsBounded I) (hne : I.Nonempty) (hconv : Convex ℝ I) :
    ∃ a b : ℝ, a < b ∧ I = Ioo a b := by
  have hbdd_below : BddBelow I := hbdd.bddBelow
  have hbdd_above : BddAbove I := hbdd.bddAbove
  refine ⟨sInf I, sSup I, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨δ, hδ, hl, hr⟩ := exists_sub_add_mem_of_isOpen hopen hx
    have h1 : sInf I ≤ x - δ := csInf_le hbdd_below hl
    have h2 : x + δ ≤ sSup I := le_csSup hbdd_above hr
    linarith
  · ext t
    constructor
    · intro ht
      obtain ⟨δ, hδ, hl, hr⟩ := exists_sub_add_mem_of_isOpen hopen ht
      exact ⟨(csInf_le hbdd_below hl).trans_lt (by linarith),
        (by linarith : t < t + δ).trans_le (le_csSup hbdd_above hr)⟩
    · rintro ⟨hlt, hgt⟩
      obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hne hlt
      obtain ⟨v, hv, htv⟩ := exists_lt_of_lt_csSup hne hgt
      exact hconv.ordConnected.out hu hv ⟨hut.le, htv.le⟩

/-- Every bounded nonempty open convex domain `Ω ⊆ ℝ¹` is the preimage under `oneDimEquiv` of an
open interval `(a, b)` with `a < b`, with closure `[a, b]` and frontier `{a, b}`. -/
theorem exists_Ioo_of_oneDim_domain {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω) :
    ∃ a b : ℝ, a < b ∧
      Ω = oneDimEquiv ⁻¹' Ioo a b ∧
      closure Ω = oneDimEquiv ⁻¹' Icc a b ∧
      frontier Ω = oneDimEquiv ⁻¹' {a, b} := by
  let I : Set ℝ := oneDimEquiv '' Ω
  have hI_open : IsOpen I := oneDimEquiv.toHomeomorph.isOpenMap Ω hopen
  have hI_bdd : Bornology.IsBounded I := oneDimEquiv.lipschitzWith.isBounded_image hbdd
  have hI_ne : I.Nonempty := hne.image _
  have hI_conv : Convex ℝ I := hconv.linear_image oneDimEquiv.toLinearMap
  obtain ⟨a, b, hab, hIeq⟩ :=
    exists_Ioo_of_isOpen_isBounded_convex_real hI_open hI_bdd hI_ne hI_conv
  have hΩ_eq : Ω = oneDimEquiv ⁻¹' Ioo a b := by
    rw [← hIeq]
    ext x
    simp only [I, mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ oneDimEquiv.injective hyx ▸ hy⟩
  have hcoe_hom : (oneDimEquiv.toHomeomorph : EuclideanSpace ℝ (Fin 1) → ℝ) = oneDimEquiv := rfl
  have hcl_eq : closure Ω = oneDimEquiv ⁻¹' Icc a b := by
    rw [hΩ_eq, ← hcoe_hom, ← oneDimEquiv.toHomeomorph.preimage_closure, closure_Ioo hab.ne]
  have hfr_eq : frontier Ω = oneDimEquiv ⁻¹' {a, b} := by
    rw [hΩ_eq, ← hcoe_hom, ← oneDimEquiv.toHomeomorph.preimage_frontier, frontier_Ioo hab]
  exact ⟨a, b, hab, hΩ_eq, hcl_eq, hfr_eq⟩

end OneDimGeometry

section OneDimCalculus

/-- Derivative norm identity under the 1D isometry `oneDimEquiv`. -/
theorem norm_iteratedFDeriv_comp_oneDimEquiv (m : ℕ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ‖iteratedFDeriv ℝ m (g ∘ oneDimEquiv) x‖ = ‖iteratedDeriv m g (oneDimEquiv x)‖ := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact oneDimEquiv.norm_iteratedFDeriv_comp_right g x m

/-- Distance between `m`-th Fréchet derivatives under `oneDimEquiv` equals distance between `m`-th
scalar derivatives. -/
theorem edist_iteratedFDeriv_comp_oneDimEquiv (m : ℕ) (g : ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    edist (iteratedFDeriv ℝ m (g ∘ oneDimEquiv) x) (iteratedFDeriv ℝ m (g ∘ oneDimEquiv) y) =
      edist (iteratedDeriv m g (oneDimEquiv x)) (iteratedDeriv m g (oneDimEquiv y)) := by
  have hcomp : ∀ z, iteratedFDeriv ℝ m (g ∘ oneDimEquiv) z =
      (iteratedFDeriv ℝ m g (oneDimEquiv z)).compContinuousLinearMap
        (fun _ ↦ oneDimEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := fun z ↦ by
    have h := oneDimEquiv.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right g
      uniqueDiffOn_univ (mem_univ (oneDimEquiv z)) m
    simpa only [← iteratedFDerivWithin_univ, preimage_univ,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, hcomp x, hcomp y]
  have hsub :
      (iteratedFDeriv ℝ m g (oneDimEquiv x)).compContinuousLinearMap
          (fun _ ↦ oneDimEquiv.toContinuousLinearEquiv.toContinuousLinearMap) -
        (iteratedFDeriv ℝ m g (oneDimEquiv y)).compContinuousLinearMap
          (fun _ ↦ oneDimEquiv.toContinuousLinearEquiv.toContinuousLinearMap) =
      (iteratedFDeriv ℝ m g (oneDimEquiv x) -
          iteratedFDeriv ℝ m g (oneDimEquiv y)).compContinuousLinearMap
        (fun _ ↦ oneDimEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext v
    simp
  rw [hsub]
  have hnorm_eq : ‖(iteratedFDeriv ℝ m g (oneDimEquiv x) -
      iteratedFDeriv ℝ m g (oneDimEquiv y)).compContinuousLinearMap
      (fun _ ↦ oneDimEquiv.toContinuousLinearEquiv.toContinuousLinearMap)‖ =
      ‖iteratedFDeriv ℝ m g (oneDimEquiv x) - iteratedFDeriv ℝ m g (oneDimEquiv y)‖ := by
    apply le_antisymm
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
      calc ‖(iteratedFDeriv ℝ m g (oneDimEquiv x) - iteratedFDeriv ℝ m g (oneDimEquiv y))
              (fun i ↦ oneDimEquiv (v i))‖
          ≤ ‖iteratedFDeriv ℝ m g (oneDimEquiv x) - iteratedFDeriv ℝ m g (oneDimEquiv y)‖ *
              ∏ i, ‖oneDimEquiv (v i)‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ m g (oneDimEquiv x) - iteratedFDeriv ℝ m g (oneDimEquiv y)‖ *
              ∏ i, ‖v i‖ := by simp only [LinearIsometryEquiv.norm_map]
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
      have h1 := ContinuousMultilinearMap.le_opNorm
        ((iteratedFDeriv ℝ m g (oneDimEquiv x) -
            iteratedFDeriv ℝ m g (oneDimEquiv y)).compContinuousLinearMap
          (fun _ ↦ oneDimEquiv.toContinuousLinearEquiv.toContinuousLinearMap))
        (fun i ↦ oneDimEquiv.symm (v i))
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at h1
      exact h1
  have hiter_sub : ‖iteratedFDeriv ℝ m g (oneDimEquiv x) - iteratedFDeriv ℝ m g (oneDimEquiv y)‖ =
      ‖iteratedDeriv m g (oneDimEquiv x) - iteratedDeriv m g (oneDimEquiv y)‖ := by
    have h1 : iteratedDeriv m g (oneDimEquiv x) =
        iteratedFDeriv ℝ m g (oneDimEquiv x) (fun _ ↦ 1) := rfl
    have h2 : iteratedDeriv m g (oneDimEquiv y) =
        iteratedFDeriv ℝ m g (oneDimEquiv y) (fun _ ↦ 1) := rfl
    rw [h1, h2, ← sub_apply]
    apply le_antisymm
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
      have hv : v = fun i ↦ v i • (1 : ℝ) := by ext i; simp
      conv_lhs => rw [hv]
      rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs,
        Finset.abs_prod]
      simp only [Real.norm_eq_abs, mul_comm]
      exact le_rfl
    · simpa using ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ m g (oneDimEquiv x) - iteratedFDeriv ℝ m g (oneDimEquiv y)) (fun _ ↦ 1)
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]
  exact hnorm_eq.trans hiter_sub

private theorem fderiv_comp_oneDimEquiv (g : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (g ∘ oneDimEquiv) y =
      (fderiv ℝ g (oneDimEquiv y)).comp
        oneDimEquiv.toContinuousLinearEquiv.toContinuousLinearMap := by
  have h := oneDimEquiv.toContinuousLinearEquiv.comp_right_fderivWithin (f := g) (s := univ)
    (x := y) uniqueDiffWithinAt_univ
  simpa only [← fderivWithin_univ, preimage_univ,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h

/-- Second directional derivative of `g ∘ oneDimEquiv` along `e₀` equals `g'' (x 0)`. -/
theorem fderiv_fderiv_comp_oneDimEquiv (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ (g ∘ oneDimEquiv)) x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) = deriv (deriv g) (oneDimEquiv x) := by
  have h1 : fderiv ℝ (g ∘ oneDimEquiv) =
      fun y ↦ (fderiv ℝ g (oneDimEquiv y)).comp
        oneDimEquiv.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext y v
    rw [fderiv_comp_oneDimEquiv]
  have h2 : (fun y ↦ fderiv ℝ (g ∘ oneDimEquiv) y (EuclideanSpace.single 0 1)) =
      (deriv g) ∘ oneDimEquiv := by
    ext y
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, oneDimEquiv_apply, PiLp.single_apply,
      ↓reduceIte, Function.comp_apply, fderiv_apply_one_eq_deriv]
  have h3 : fderiv ℝ (fderiv ℝ (g ∘ oneDimEquiv)) x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ (g ∘ oneDimEquiv) y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) := by
    by_cases hd : DifferentiableAt ℝ (fderiv ℝ (g ∘ oneDimEquiv)) x
    · exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).hasFDerivAt.comp x
        hd.hasFDerivAt).fderiv.symm ▸ rfl
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ fderiv ℝ (g ∘ oneDimEquiv) y
          (EuclideanSpace.single 0 1)) x := by
        intro h
        apply hd
        have hfun : fderiv ℝ (g ∘ oneDimEquiv) =
            fun y ↦ (fderiv ℝ (g ∘ oneDimEquiv) y (EuclideanSpace.single 0 1)) •
              oneDimEquiv.toContinuousLinearEquiv.toContinuousLinearMap := by
          ext y v
          have hv : v = (v 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
            ext i; fin_cases i; simp
          conv_lhs => rw [hv]
          simp [map_smul, mul_comm]
        rw [hfun]
        exact h.smul_const _
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
      simp
  rw [h3, h2, fderiv_comp_oneDimEquiv]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, oneDimEquiv_apply, PiLp.single_apply, ↓reduceIte,
    fderiv_apply_one_eq_deriv]

/-- In dimension `n = 1`, the Monge–Ampère cofactor matrix is always the `1 × 1` identity matrix. -/
@[simp]
theorem mongeAmpereCofactor_oneDim (u : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    mongeAmpereCofactor u x = 1 := by
  rw [mongeAmpereCofactor_def]
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.adjugate_apply, Matrix.updateRow_self]

/-- In dimension `n = 1`, `nonDivergenceOp A 0 0 (g ∘ oneDimEquiv) x = A x 0 0 * g'' (x 0)`. -/
theorem nonDivergenceOp_oneDim
    (A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
    (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    nonDivergenceOp A 0 0 (g ∘ oneDimEquiv) x = A x 0 0 * deriv (deriv g) (oneDimEquiv x) := by
  rw [nonDivergenceOp_apply]
  simp only [Fin.sum_univ_one, Pi.zero_apply, zero_mul, map_zero, add_zero,
    fderiv_fderiv_comp_oneDimEquiv]

/-- In dimension `n = 1`, `mongeAmpereDet (g ∘ oneDimEquiv) x = g'' (x 0)`. -/
theorem mongeAmpereDet_comp_oneDimEquiv (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    mongeAmpereDet (g ∘ oneDimEquiv) x = deriv (deriv g) (oneDimEquiv x) := by
  rw [← det_mongeAmpereHessian, Matrix.det_fin_one, mongeAmpereHessian_apply]
  exact fderiv_fderiv_comp_oneDimEquiv g x

end OneDimCalculus

section DoubleIntegral

/-- Explicit 1D Dirichlet double-integral solver on `[a, b]`: solves `w'' = f` on `(a, b)` with
boundary values `w(a) = ga`, `w(b) = gb`. -/
@[expose] def oneDimDoubleIntegral (a b : ℝ) (f : ℝ → ℝ) (ga gb : ℝ) (t : ℝ) : ℝ :=
  (∫ s in a..t, ∫ r in a..s, f r) + ga +
    ((gb - ga - ∫ s in a..b, ∫ r in a..s, f r) / (b - a)) * (t - a)

/-- Evaluating `oneDimDoubleIntegral` at the left endpoint `a` returns `ga`. -/
@[simp]
theorem oneDimDoubleIntegral_left (a b : ℝ) (f : ℝ → ℝ) (ga gb : ℝ) :
    oneDimDoubleIntegral a b f ga gb a = ga := by
  simp [oneDimDoubleIntegral]

/-- Evaluating `oneDimDoubleIntegral` at the right endpoint `b` (for `a < b`) returns `gb`. -/
@[simp]
theorem oneDimDoubleIntegral_right {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (ga gb : ℝ) :
    oneDimDoubleIntegral a b f ga gb b = gb := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  simp only [oneDimDoubleIntegral]
  rw [div_mul_cancel₀ _ hne]
  ring

private theorem continuousOn_firstIntegral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun s ↦ ∫ r in a..s, f r) (Icc a b) := by
  have hint : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab.le]
    exact hf.integrableOn_Icc
  have h := intervalIntegral.continuousOn_primitive_interval hint
  rwa [uIcc_of_le hab.le] at h

/-- Continuity of `oneDimDoubleIntegral a b f ga gb` on `[a, b]` when `f` is continuous on
`[a, b]`. -/
@[fun_prop]
theorem continuousOn_oneDimDoubleIntegral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ga gb : ℝ) :
    ContinuousOn (oneDimDoubleIntegral a b f ga gb) (Icc a b) := by
  have hF1 : ContinuousOn (fun s ↦ ∫ r in a..s, f r) (Icc a b) :=
    continuousOn_firstIntegral hab hf
  have hF2 : ContinuousOn (fun t ↦ ∫ s in a..t, ∫ r in a..s, f r) (Icc a b) :=
    continuousOn_firstIntegral hab hF1
  unfold oneDimDoubleIntegral
  exact (hF2.add continuousOn_const).add
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))

/-- First-derivative `HasDerivAt` formula for `oneDimDoubleIntegral` on `(a, b)`. -/
theorem hasDerivAt_oneDimDoubleIntegral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ga gb : ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (oneDimDoubleIntegral a b f ga gb)
      ((∫ r in a..t, f r) + (gb - ga - ∫ s in a..b, ∫ r in a..s, f r) / (b - a)) t := by
  have hF1 : ContinuousOn (fun s ↦ ∫ r in a..s, f r) (Icc a b) :=
    continuousOn_firstIntegral hab hf
  have hint : IntervalIntegrable (fun s ↦ ∫ r in a..s, f r) volume a t := by
    refine (hF1.mono ?_).intervalIntegrable_of_Icc ht.1.le
    exact Icc_subset_Icc_right ht.2.le
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ ∫ r in a..s, f r) (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hF1.mono Ioo_subset_Icc_self) t ht
  have hcont : ContinuousAt (fun s ↦ ∫ r in a..s, f r) t :=
    hF1.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hF2 := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  let c : ℝ := (gb - ga - ∫ s in a..b, ∫ r in a..s, f r) / (b - a)
  have h1 : HasDerivAt (fun x : ℝ ↦ c * (x - a)) c t := by
    have h := ((hasDerivAt_id' t).sub_const a).const_mul c
    rwa [mul_one] at h
  have hlin : HasDerivAt (fun x : ℝ ↦ ga + c * (x - a)) c t := h1.const_add ga
  have hsum : HasDerivAt (fun x : ℝ ↦ (∫ s in a..x, ∫ r in a..s, f r) + (ga + c * (x - a)))
      ((∫ r in a..t, f r) + c) t := hF2.add hlin
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [oneDimDoubleIntegral, c]
  ring

/-- Explicit first derivative of `oneDimDoubleIntegral` on `(a, b)`. -/
theorem deriv_oneDimDoubleIntegral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ga gb : ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    deriv (oneDimDoubleIntegral a b f ga gb) t =
      (∫ r in a..t, f r) + (gb - ga - ∫ s in a..b, ∫ r in a..s, f r) / (b - a) :=
  (hasDerivAt_oneDimDoubleIntegral hab hf ga gb ht).deriv

/-- Second-derivative `HasDerivAt` identity for `oneDimDoubleIntegral` on `(a, b)`. -/
theorem hasDerivAt_deriv_oneDimDoubleIntegral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ga gb : ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (deriv (oneDimDoubleIntegral a b f ga gb)) (f t) t := by
  have hint : IntervalIntegrable f volume a t :=
    (hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) t ht
  have hcont : ContinuousAt f t := hf.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hF1 := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  let c : ℝ := (gb - ga - ∫ u in a..b, ∫ r in a..u, f r) / (b - a)
  have hadd : HasDerivAt (fun s : ℝ ↦ (∫ r in a..s, f r) + c) (f t) t := hF1.add_const c
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact deriv_oneDimDoubleIntegral hab hf ga gb hs

/-- The second derivative of `oneDimDoubleIntegral a b f ga gb` equals `f` on `(a, b)`. -/
theorem deriv_deriv_oneDimDoubleIntegral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ga gb : ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    deriv (deriv (oneDimDoubleIntegral a b f ga gb)) t = f t :=
  (hasDerivAt_deriv_oneDimDoubleIntegral hab hf ga gb ht).deriv

/-- Higher iterated derivatives of `oneDimDoubleIntegral` satisfy `W^{(m+2)} = f^{(m)}` on
`(a, b)`. -/
theorem iteratedDeriv_succ_succ_oneDimDoubleIntegral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ga gb : ℝ) (m : ℕ) {t : ℝ} (ht : t ∈ Ioo a b) :
    iteratedDeriv (m + 2) (oneDimDoubleIntegral a b f ga gb) t = iteratedDeriv m f t := by
  rw [show m + 2 = m + 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ']
  have heq : deriv (deriv (oneDimDoubleIntegral a b f ga gb)) =ᶠ[𝓝 t] f := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact deriv_deriv_oneDimDoubleIntegral hab hf ga gb hs
  exact heq.iteratedDeriv m |>.eq_of_nhds

/-- `C^{k+2}` regularity of `oneDimDoubleIntegral` on `(a, b)` when `f ∈ C([a, b]) ∩ C^k((a, b))`.
-/
theorem contDiffOn_oneDimDoubleIntegral {a b : ℝ} (hab : a < b) {k : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_cd : ContDiffOn ℝ k f (Ioo a b)) (ga gb : ℝ) :
    ContDiffOn ℝ (k + 2 : ℕ) (oneDimDoubleIntegral a b f ga gb) (Ioo a b) := by
  have h1 : ContDiffOn ℝ (k + 1 : ℕ) (deriv (oneDimDoubleIntegral a b f ga gb)) (Ioo a b) := by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hasDerivAt_deriv_oneDimDoubleIntegral hab hf_cont ga gb ht)
      |>.differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    exact hf_cd.congr fun t ht ↦ deriv_deriv_oneDimDoubleIntegral hab hf_cont ga gb ht
  rw [show ((k + 2 : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : ℕ∞) + 1 by norm_cast,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hasDerivAt_oneDimDoubleIntegral hab hf_cont ga gb ht)
    |>.differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, h1⟩

private lemma abs_firstIntegral_le {a b : ℝ} {f : ℝ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hf_bdd : ∀ t ∈ Icc a b, |f t| ≤ M₀) {s : ℝ} (hs : s ∈ Icc a b) :
    |∫ r in a..s, f r| ≤ (b - a) * M₀ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀) (a := a) (b := s)
    (f := f) fun r hr ↦ by
      rw [uIoc_of_le hs.1] at hr
      exact hf_bdd r ⟨hr.1.le, hr.2.trans hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.1)] at h
  exact h.trans
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hM₀).trans_eq (mul_comm _ _))

private lemma abs_secondIntegral_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hf_bdd : ∀ t ∈ Icc a b, |f t| ≤ M₀) {s : ℝ} (hs : s ∈ Icc a b) :
    |∫ u in a..s, ∫ r in a..u, f r| ≤ (b - a) ^ 2 * M₀ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (b - a) * M₀)
    (a := a) (b := s) (f := fun u ↦ ∫ r in a..u, f r) fun u hu ↦ by
      rw [uIoc_of_le hs.1] at hu
      exact abs_firstIntegral_le hM₀ hf_bdd ⟨hu.1.le, hu.2.trans hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.1)] at h
  have hba : 0 ≤ b - a := sub_nonneg.2 hab.le
  calc |∫ u in a..s, ∫ r in a..u, f r|
      ≤ (b - a) * M₀ * (s - a) := h
    _ ≤ (b - a) * M₀ * (b - a) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) (mul_nonneg hba hM₀)
    _ = (b - a) ^ 2 * M₀ := by ring

/-- Explicit `C⁰` a priori bound for `oneDimDoubleIntegral` on `[a, b]`. -/
theorem norm_oneDimDoubleIntegral_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hf_bdd : ∀ t ∈ Icc a b, |f t| ≤ M₀) (ga gb : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    |oneDimDoubleIntegral a b f ga gb t| ≤ 2 * (b - a) ^ 2 * M₀ + 2 * |ga| + |gb| := by
  have hfrac : |(t - a) / (b - a)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (sub_nonneg.2 ht.1), abs_of_pos (sub_pos.2 hab)]
    exact (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right ht.2 a)
  unfold oneDimDoubleIntegral
  have hmul : ((gb - ga - ∫ s in a..b, ∫ r in a..s, f r) / (b - a)) * (t - a) =
      (gb - ga - ∫ s in a..b, ∫ r in a..s, f r) * ((t - a) / (b - a)) := by ring
  rw [hmul]
  have h1 := abs_secondIntegral_le hab hM₀ hf_bdd ht
  have h2 := abs_secondIntegral_le hab hM₀ hf_bdd ⟨hab.le, le_rfl⟩
  have h3 : |(gb - ga - ∫ s in a..b, ∫ r in a..s, f r) * ((t - a) / (b - a))| ≤
      |gb| + |ga| + (b - a) ^ 2 * M₀ := by
    rw [abs_mul]
    calc |gb - ga - ∫ s in a..b, ∫ r in a..s, f r| * |(t - a) / (b - a)|
        ≤ |gb - ga - ∫ s in a..b, ∫ r in a..s, f r| * 1 :=
          mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = |gb - ga - ∫ s in a..b, ∫ r in a..s, f r| := mul_one _
      _ ≤ |gb - ga| + |∫ s in a..b, ∫ r in a..s, f r| := abs_sub _ _
      _ ≤ |gb| + |ga| + (b - a) ^ 2 * M₀ := by
          have := abs_sub gb ga
          linarith
  calc |(∫ s in a..t, ∫ r in a..s, f r) + ga +
        (gb - ga - ∫ s in a..b, ∫ r in a..s, f r) * ((t - a) / (b - a))|
      ≤ |(∫ s in a..t, ∫ r in a..s, f r) + ga| +
        |(gb - ga - ∫ s in a..b, ∫ r in a..s, f r) * ((t - a) / (b - a))| := abs_add_le _ _
    _ ≤ |∫ s in a..t, ∫ r in a..s, f r| + |ga| +
        |(gb - ga - ∫ s in a..b, ∫ r in a..s, f r) * ((t - a) / (b - a))| := by
        linarith [abs_add_le (∫ s in a..t, ∫ r in a..s, f r) ga]
    _ ≤ 2 * (b - a) ^ 2 * M₀ + 2 * |ga| + |gb| := by linarith

/-- Explicit `C¹` a priori bound for the first derivative of `oneDimDoubleIntegral` on `(a, b)`. -/
theorem norm_deriv_oneDimDoubleIntegral_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hf_bdd : ∀ t ∈ Icc a b, |f t| ≤ M₀) (ga gb : ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    |deriv (oneDimDoubleIntegral a b f ga gb) t| ≤
      2 * (b - a) * M₀ + (|gb| + |ga|) / (b - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hF2b : |∫ s in a..b, ∫ r in a..s, f r| ≤ (b - a) ^ 2 * M₀ :=
    abs_secondIntegral_le hab hM₀ hf_bdd ⟨hab.le, le_rfl⟩
  rw [deriv_oneDimDoubleIntegral hab hf ga gb ht]
  have h1 := abs_firstIntegral_le hM₀ hf_bdd ⟨ht.1.le, ht.2.le⟩
  have h2 : |(gb - ga - ∫ s in a..b, ∫ r in a..s, f r) / (b - a)| ≤
      (|gb| + |ga|) / (b - a) + (b - a) * M₀ := by
    rw [abs_div, abs_of_pos hba, div_le_iff₀ hba, add_mul, div_mul_cancel₀ _ hba.ne']
    have hsub1 := abs_sub (gb - ga) (∫ s in a..b, ∫ r in a..s, f r)
    have hsub2 := abs_sub gb ga
    nlinarith
  calc |(∫ r in a..t, f r) + (gb - ga - ∫ s in a..b, ∫ r in a..s, f r) / (b - a)|
      ≤ |∫ r in a..t, f r| + |(gb - ga - ∫ s in a..b, ∫ r in a..s, f r) / (b - a)| :=
        abs_add_le _ _
    _ ≤ 2 * (b - a) * M₀ + (|gb| + |ga|) / (b - a) := by linarith

/-- Convexity of `oneDimDoubleIntegral` on `(a, b)` whenever `f ≥ 0` on `(a, b)`. -/
theorem convexOn_oneDimDoubleIntegral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf_nonneg : ∀ t ∈ Ioo a b, 0 ≤ f t) (ga gb : ℝ) :
    ConvexOn ℝ (Ioo a b) (oneDimDoubleIntegral a b f ga gb) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioo a b)
    ((continuousOn_oneDimDoubleIntegral hab hf ga gb).mono Ioo_subset_Icc_self)
    (fun t ht ↦ by
      rw [interior_Ioo] at ht
      exact (hasDerivAt_oneDimDoubleIntegral hab hf ga gb ht).differentiableAt
        |>.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioo] at ht
      exact (hasDerivAt_deriv_oneDimDoubleIntegral hab hf ga gb ht).differentiableAt
        |>.differentiableWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioo] at ht
  change 0 ≤ deriv (deriv (oneDimDoubleIntegral a b f ga gb)) t
  rw [deriv_deriv_oneDimDoubleIntegral hab hf ga gb ht]
  exact hf_nonneg t ht

private theorem contDiffOn_deriv_one_of_two {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioo a b)) :
    ContDiffOn ℝ 1 (deriv g) (Ioo a b) := by
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hg
  exact hg.2.2

private lemma eq_of_hasDerivAt_zero_Ioo {u v : ℝ} (huv : u < v) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc u v)) (hg_deriv : ∀ s ∈ Ioo u v, HasDerivAt g 0 s) :
    g v = g u := by
  obtain ⟨_, _, hs_eq⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) huv hg_cont hg_deriv
  exact sub_eq_zero.1 ((div_eq_zero_iff.1 hs_eq.symm).resolve_right (sub_ne_zero.2 huv.ne'))

/-- Uniqueness for the 1D Dirichlet problem `w'' = f` on `(a, b)`. -/
theorem eqOn_of_deriv_deriv_eq_Ioo {a b : ℝ} (hab : a < b) {w₁ w₂ : ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (Icc a b)) (hw₂_cont : ContinuousOn w₂ (Icc a b))
    (hw₁_cd : ContDiffOn ℝ 2 w₁ (Ioo a b)) (hw₂_cd : ContDiffOn ℝ 2 w₂ (Ioo a b))
    (hdiff : ∀ t ∈ Ioo a b, deriv (deriv w₁) t = deriv (deriv w₂) t)
    (ha : w₁ a = w₂ a) (hb : w₁ b = w₂ b) :
    EqOn w₁ w₂ (Icc a b) := by
  let d : ℝ → ℝ := fun t ↦ w₁ t - w₂ t
  have hd_cont : ContinuousOn d (Icc a b) := hw₁_cont.sub hw₂_cont
  have hd_cd : ContDiffOn ℝ 2 d (Ioo a b) := hw₁_cd.sub hw₂_cd
  have hd_diff1 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ d t := fun t ht ↦
    (hd_cd.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have hd_diff2 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (deriv d) t := fun t ht ↦
    ((contDiffOn_deriv_one_of_two hd_cd).differentiableOn one_ne_zero t ht).differentiableAt
      (isOpen_Ioo.mem_nhds ht)
  have hd2_zero : ∀ t ∈ Ioo a b, deriv (deriv d) t = 0 := fun t ht ↦ by
    have hd_ev : deriv d =ᶠ[𝓝 t] fun s ↦ deriv w₁ s - deriv w₂ s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have h1s : DifferentiableAt ℝ w₁ s :=
        (hw₁_cd.differentiableOn (by norm_num) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
      have h2s : DifferentiableAt ℝ w₂ s :=
        (hw₂_cd.differentiableOn (by norm_num) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
      exact deriv_sub h1s h2s
    rw [hd_ev.deriv_eq]
    have h1' : DifferentiableAt ℝ (deriv w₁) t :=
      ((contDiffOn_deriv_one_of_two hw₁_cd).differentiableOn one_ne_zero t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht)
    have h2' : DifferentiableAt ℝ (deriv w₂) t :=
      ((contDiffOn_deriv_one_of_two hw₂_cd).differentiableOn one_ne_zero t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht)
    exact (h1'.hasDerivAt.sub h2'.hasDerivAt).deriv.trans (by rw [hdiff t ht, sub_self])
  have hd_const : ∃ c : ℝ, ∀ t ∈ Ioo a b, deriv d t = c := by
    let t₀ : ℝ := (a + b) / 2
    have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
    refine ⟨deriv d t₀, fun t ht ↦ ?_⟩
    have hdiff_cont : ContinuousOn (deriv d) (Ioo a b) :=
      (contDiffOn_deriv_one_of_two hd_cd).continuousOn
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact (eq_of_hasDerivAt_zero_Ioo hlt
        (hdiff_cont.mono fun u hu ↦ ⟨ht.1.trans_le hu.1, hu.2.trans_lt ht₀.2⟩)
        (fun u hu ↦ by
          have hu' : u ∈ Ioo a b := ⟨ht.1.trans hu.1, hu.2.trans ht₀.2⟩
          simpa only [hd2_zero u hu'] using (hd_diff2 u hu').hasDerivAt)).symm
    · rfl
    · exact eq_of_hasDerivAt_zero_Ioo hgt
        (hdiff_cont.mono fun u hu ↦ ⟨ht₀.1.trans_le hu.1, hu.2.trans_lt ht.2⟩)
        (fun u hu ↦ by
          have hu' : u ∈ Ioo a b := ⟨ht₀.1.trans hu.1, hu.2.trans ht.2⟩
          simpa only [hd2_zero u hu'] using (hd_diff2 u hu').hasDerivAt)
  obtain ⟨c, hc⟩ := hd_const
  have hsub_const : ∀ t ∈ Icc a b, d t - c * t = d a - c * a := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hta
    · rfl
    · let g : ℝ → ℝ := fun s ↦ d s - c * s
      have hg_cont : ContinuousOn g (Icc a t) :=
        (hd_cont.mono (Icc_subset_Icc_right ht.2)).sub (continuousOn_const.mul continuousOn_id)
      have hg_deriv : ∀ s ∈ Ioo a t, HasDerivAt g 0 s := fun s hs ↦ by
        have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hlin : HasDerivAt (fun u ↦ c * u) c s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul c
        have hsub := (hd_diff1 s hs').hasDerivAt.sub hlin
        rwa [hc s hs', sub_self] at hsub
      exact eq_of_hasDerivAt_zero_Ioo hta hg_cont hg_deriv
  have hda : d a = 0 := sub_eq_zero.2 ha
  have hdb : d b = 0 := sub_eq_zero.2 hb
  have hc0 : c = 0 := by
    have h := hsub_const b ⟨hab.le, le_rfl⟩
    rw [hda, hdb] at h
    have : c * (b - a) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab.ne')
  intro t ht
  have h := hsub_const t ht
  have hdt : d t = 0 := by rw [hda, hc0] at h; linarith
  exact sub_eq_zero.1 hdt

end DoubleIntegral

section OneDimSolvers

private lemma eq_comp_oneDimEquiv (u : EuclideanSpace ℝ (Fin 1) → ℝ) :
    u = (u ∘ oneDimEquiv.symm) ∘ oneDimEquiv := by
  ext y
  exact (congrArg u (oneDimEquiv.symm_apply_apply y)).symm

private lemma continuousOn_comp_oneDimEquiv_symm {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 1))} {I : Set ℝ} (hS : S = oneDimEquiv ⁻¹' I)
    (hu : ContinuousOn u S) :
    ContinuousOn (u ∘ oneDimEquiv.symm) I :=
  hu.comp oneDimEquiv.symm.continuous.continuousOn fun t ht ↦ by
    rw [hS, mem_preimage, oneDimEquiv.apply_symm_apply]
    exact ht

private lemma contDiffOn_comp_oneDimEquiv_symm {k : ℕ} {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 1))} {I : Set ℝ} (hS : S = oneDimEquiv ⁻¹' I)
    (hu : ContDiffOn ℝ k u S) :
    ContDiffOn ℝ k (u ∘ oneDimEquiv.symm) I :=
  hu.comp oneDimEquiv.symm.contDiff.contDiffOn fun t ht ↦ by
    rw [hS, mem_preimage, oneDimEquiv.apply_symm_apply]
    exact ht

/-- **1D Linear Elliptic Dirichlet Problem (`C^{k+2,α}` existence, uniqueness, and a priori
bounds)**: on a bounded nonempty open convex domain `Ω ⊆ ℝ¹`, for `h ∈ C^{k,α}(Ω) ∩ C(closure Ω)`
and boundary datum `g`, there is a unique solution `w ∈ C^{k+2,α}(Ω) ∩ C(closure Ω)` of
`D(Dw)(x)(e₀)(e₀) = h(x)` in `Ω` (modeling `nonDivergenceOp A 0 0 w = f` via `h = f / A₀₀`) with
`w = g` on `frontier Ω`. -/
theorem oneDim_dirichlet_existsUnique
    {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    {k : ℕ} {α : ℝ≥0} {h : EuclideanSpace ℝ (Fin 1) → ℝ} {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_cd : ContDiffOn ℝ k h Ω)
    {Mh : ℝ} (hMh : 0 ≤ Mh) (hh_bdd : ∀ m ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m h x‖ ≤ Mh)
    {Kh : ℝ≥0} (hh_holder : HolderOnWith Kh α (iteratedFDeriv ℝ k h) Ω) :
    ∃ w : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContinuousOn w (closure Ω) ∧ ContDiffOn ℝ (k + 2 : ℕ) w Ω ∧
      Set.EqOn w g (frontier Ω) ∧
      (∀ x ∈ Ω, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) = h x) ∧
      (∀ m ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ (m + 2) w x‖ = ‖iteratedFDeriv ℝ m h x‖) ∧
      HolderOnWith Kh α (iteratedFDeriv ℝ (k + 2) w) Ω ∧
      (∀ w' : EuclideanSpace ℝ (Fin 1) → ℝ,
        ContinuousOn w' (closure Ω) → ContDiffOn ℝ 2 w' Ω →
        Set.EqOn w' g (frontier Ω) →
        (∀ x ∈ Ω, fderiv ℝ (fderiv ℝ w') x (EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 1) = h x) →
        EqOn w' w (closure Ω)) ∧
      (∀ x ∈ closure Ω,
        |w x| ≤ 2 * (Metric.diam Ω) ^ 2 * Mh +
          2 * |g (oneDimEquiv.symm (sInf (oneDimEquiv '' Ω)))| +
          |g (oneDimEquiv.symm (sSup (oneDimEquiv '' Ω)))|) ∧
      (∀ x ∈ Ω,
        ‖iteratedFDeriv ℝ 1 w x‖ ≤ 2 * Metric.diam Ω * Mh +
          (|g (oneDimEquiv.symm (sSup (oneDimEquiv '' Ω)))| +
           |g (oneDimEquiv.symm (sInf (oneDimEquiv '' Ω)))|) / Metric.diam Ω) := by
  obtain ⟨a, b, hab, hΩ_eq, hcl_eq, hfr_eq⟩ := exists_Ioo_of_oneDim_domain hopen hbdd hne hconv
  have himg_eq : oneDimEquiv '' Ω = Ioo a b := by
    rw [hΩ_eq, image_preimage_eq _ oneDimEquiv.surjective]
  have ha_inf : sInf (oneDimEquiv '' Ω) = a := by rw [himg_eq, csInf_Ioo hab]
  have hb_sup : sSup (oneDimEquiv '' Ω) = b := by rw [himg_eq, csSup_Ioo hab]
  have hdiam : Metric.diam Ω = b - a := by
    rw [← oneDimEquiv.isometry.diam_image Ω, himg_eq, Real.diam_Ioo hab.le]
  let f : ℝ → ℝ := h ∘ oneDimEquiv.symm
  let ga : ℝ := g (oneDimEquiv.symm a)
  let gb : ℝ := g (oneDimEquiv.symm b)
  have hf_comp : h = f ∘ oneDimEquiv := eq_comp_oneDimEquiv h
  have hf_cont : ContinuousOn f (Icc a b) := continuousOn_comp_oneDimEquiv_symm hcl_eq hh_cont
  have hf_cd : ContDiffOn ℝ k f (Ioo a b) := contDiffOn_comp_oneDimEquiv_symm hΩ_eq hh_cd
  have hf_bdd : ∀ t ∈ Icc a b, |f t| ≤ Mh := fun t ht ↦ by
    have hclosed : IsClosed {s : Icc a b | |f s.1| ≤ Mh} :=
      isClosed_le (continuous_abs.comp (continuousOn_iff_continuous_domRestrict.1 hf_cont))
        continuous_const
    have hdense : Dense {s : Icc a b | s.1 ∈ Ioo a b} := by
      rw [dense_iff_closure_eq]
      ext ⟨s, hs⟩
      simp only [mem_univ, iff_true]
      rw [_root_.mem_closure_iff]
      intro o ho hso
      obtain ⟨u, hu, rfl⟩ := isOpen_induced_iff.1 ho
      have hscl : s ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
      obtain ⟨r, hru, hro⟩ := _root_.mem_closure_iff.1 hscl u hu hso
      exact ⟨⟨r, Ioo_subset_Icc_self hro⟩, hru, hro⟩
    have hsub : {s : Icc a b | s.1 ∈ Ioo a b} ⊆ {s : Icc a b | |f s.1| ≤ Mh} := by
      rintro ⟨s, hs⟩ hs'
      have hx : oneDimEquiv.symm s ∈ Ω := by
        rw [hΩ_eq, mem_preimage, oneDimEquiv.apply_symm_apply]
        exact hs'
      have h0 := hh_bdd 0 (Nat.zero_le k) (oneDimEquiv.symm s) hx
      simpa [f, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    exact (closure_minimal hsub hclosed) (by rw [hdense.closure_eq]; exact mem_univ ⟨t, ht⟩)
  let W : ℝ → ℝ := oneDimDoubleIntegral a b f ga gb
  let w : EuclideanSpace ℝ (Fin 1) → ℝ := W ∘ oneDimEquiv
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (continuousOn_oneDimDoubleIntegral hab hf_cont ga gb).comp
      oneDimEquiv.continuous.continuousOn fun x hx ↦ ?_
    rwa [hcl_eq] at hx
  · refine (contDiffOn_oneDimDoubleIntegral hab hf_cont hf_cd ga gb).comp
      oneDimEquiv.contDiff.contDiffOn fun x hx ↦ ?_
    rwa [hΩ_eq] at hx
  · intro z hz
    rw [hfr_eq, mem_preimage, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with hza | hzb
    · have hz' : z = oneDimEquiv.symm a := oneDimEquiv.injective (by simp [hza])
      simp [w, W, hz', ga]
    · have hz' : z = oneDimEquiv.symm b := oneDimEquiv.injective (by simp [hzb])
      simp [w, W, hz', gb, oneDimDoubleIntegral_right hab]
  · intro x hx
    rw [hΩ_eq] at hx
    rw [fderiv_fderiv_comp_oneDimEquiv W x, deriv_deriv_oneDimDoubleIntegral hab hf_cont ga gb hx]
    exact congrArg h (oneDimEquiv.symm_apply_apply x)
  · intro m _ x hx
    rw [hΩ_eq] at hx
    rw [norm_iteratedFDeriv_comp_oneDimEquiv,
      iteratedDeriv_succ_succ_oneDimDoubleIntegral hab hf_cont ga gb m hx]
    conv_rhs => rw [hf_comp]
    rw [norm_iteratedFDeriv_comp_oneDimEquiv]
  · intro x hx y hy
    have hx' : oneDimEquiv x ∈ Ioo a b := by rwa [hΩ_eq] at hx
    have hy' : oneDimEquiv y ∈ Ioo a b := by rwa [hΩ_eq] at hy
    rw [edist_iteratedFDeriv_comp_oneDimEquiv,
      iteratedDeriv_succ_succ_oneDimDoubleIntegral hab hf_cont ga gb k hx',
      iteratedDeriv_succ_succ_oneDimDoubleIntegral hab hf_cont ga gb k hy']
    have heq := edist_iteratedFDeriv_comp_oneDimEquiv k f x y
    rw [← hf_comp] at heq
    rw [← heq]
    exact hh_holder x hx y hy
  · intro w' hw'_cont hw'_cd hw'_fr hw'_pde x hx
    let W' : ℝ → ℝ := w' ∘ oneDimEquiv.symm
    have hW'_cont : ContinuousOn W' (Icc a b) :=
      continuousOn_comp_oneDimEquiv_symm hcl_eq hw'_cont
    have hW'_cd : ContDiffOn ℝ 2 W' (Ioo a b) :=
      contDiffOn_comp_oneDimEquiv_symm hΩ_eq hw'_cd
    have hW'_eq : w' = W' ∘ oneDimEquiv := eq_comp_oneDimEquiv w'
    have hdiff : ∀ t ∈ Ioo a b, deriv (deriv W') t = deriv (deriv W) t := fun t ht ↦ by
      have hx' : oneDimEquiv.symm t ∈ Ω := by
        rw [hΩ_eq, mem_preimage, oneDimEquiv.apply_symm_apply]; exact ht
      have h1 := hw'_pde (oneDimEquiv.symm t) hx'
      rw [hW'_eq, fderiv_fderiv_comp_oneDimEquiv, oneDimEquiv.apply_symm_apply] at h1
      rw [h1, deriv_deriv_oneDimDoubleIntegral hab hf_cont ga gb ht]
      rfl
    have ha' : W' a = W a := by
      have ha_fr : oneDimEquiv.symm a ∈ frontier Ω := by
        rw [hfr_eq, mem_preimage, oneDimEquiv.apply_symm_apply]; exact mem_insert _ _
      simp [W', W, ga, hw'_fr ha_fr]
    have hb' : W' b = W b := by
      have hb_fr : oneDimEquiv.symm b ∈ frontier Ω := by
        rw [hfr_eq, mem_preimage, oneDimEquiv.apply_symm_apply]
        exact mem_insert_of_mem _ rfl
      simp [W', W, gb, oneDimDoubleIntegral_right hab, hw'_fr hb_fr]
    have hW_cd2 : ContDiffOn ℝ 2 W (Ioo a b) :=
      (contDiffOn_oneDimDoubleIntegral hab hf_cont hf_cd ga gb).of_le (by norm_cast; omega)
    have heq := eqOn_of_deriv_deriv_eq_Ioo hab hW'_cont
      (continuousOn_oneDimDoubleIntegral hab hf_cont ga gb) hW'_cd hW_cd2 hdiff ha' hb'
    have hxt : oneDimEquiv x ∈ Icc a b := by rwa [hcl_eq] at hx
    have hval := heq hxt
    have hwx : W' (oneDimEquiv x) = w' x := congrArg w' (oneDimEquiv.symm_apply_apply x)
    exact hwx.symm.trans hval
  · intro x hx
    rw [hcl_eq] at hx
    rw [hdiam, ha_inf, hb_sup]
    exact norm_oneDimDoubleIntegral_le hab hMh hf_bdd ga gb hx
  · intro x hx
    rw [hΩ_eq] at hx
    rw [hdiam, ha_inf, hb_sup, norm_iteratedFDeriv_comp_oneDimEquiv, iteratedDeriv_one,
      Real.norm_eq_abs]
    exact norm_deriv_oneDimDoubleIntegral_le hab hf_cont hMh hf_bdd ga gb hx

/-- **1D Monge–Ampère Dirichlet Problem (`C^{4,γ}` convex existence, uniqueness, and a priori
bounds)**: on a bounded nonempty open convex domain `Ω ⊆ ℝ¹`, for `f ≥ 0` in
`C^{2,γ}(Ω) ∩ C(closure Ω)` and boundary datum `φ`, there is a unique convex `C^{4,γ}` solution `u`
of `mongeAmpereDet u = f` in `Ω` with `u = φ` on `frontier Ω`. -/
theorem oneDim_mongeAmpere_dirichlet_existsUnique
    {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    {γ : ℝ≥0} {f φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_cd : ContDiffOn ℝ 2 f Ω)
    (hf_nonneg : ∀ x ∈ Ω, 0 ≤ f x)
    {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m f x‖ ≤ Mf)
    {Kf : ℝ≥0} (hf_holder : HolderOnWith Kf γ (iteratedFDeriv ℝ 2 f) Ω) :
    ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 4 u Ω ∧ ConvexOn ℝ Ω u ∧
      Set.EqOn u φ (frontier Ω) ∧
      (∀ x ∈ Ω, mongeAmpereDet u x = f x) ∧
      (∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ (m + 2) u x‖ = ‖iteratedFDeriv ℝ m f x‖) ∧
      HolderOnWith Kf γ (iteratedFDeriv ℝ 4 u) Ω ∧
      (∀ u' : EuclideanSpace ℝ (Fin 1) → ℝ,
        ContinuousOn u' (closure Ω) → ContDiffOn ℝ 2 u' Ω →
        Set.EqOn u' φ (frontier Ω) →
        (∀ x ∈ Ω, mongeAmpereDet u' x = f x) →
        EqOn u' u (closure Ω)) := by
  obtain ⟨u, hu_cont, hu_cd, hu_fr, hu_d2, hu_m, hu_hold, hu_uniq, _, _⟩ :=
    oneDim_dirichlet_existsUnique hopen hbdd hne hconv (k := 2) (α := γ) (h := f) (g := φ)
      hf_cont hf_cd hMf hf_bdd hf_holder
  obtain ⟨a, b, _, hΩ_eq, _, _⟩ := exists_Ioo_of_oneDim_domain hopen hbdd hne hconv
  have hu_det : ∀ x ∈ Ω, mongeAmpereDet u x = f x := fun x hx ↦ by
    rw [← det_mongeAmpereHessian, Matrix.det_fin_one, mongeAmpereHessian_apply]
    exact hu_d2 x hx
  have hu_conv : ConvexOn ℝ Ω u := by
    let U : ℝ → ℝ := u ∘ oneDimEquiv.symm
    have hU_eq : u = U ∘ oneDimEquiv := eq_comp_oneDimEquiv u
    have hU_cont : ContinuousOn U (Ioo a b) :=
      continuousOn_comp_oneDimEquiv_symm hΩ_eq (hu_cont.mono subset_closure)
    have hU_cd : ContDiffOn ℝ 2 U (Ioo a b) :=
      contDiffOn_comp_oneDimEquiv_symm hΩ_eq (hu_cd.of_le (by norm_num))
    have hU_conv : ConvexOn ℝ (Ioo a b) U := by
      refine convexOn_of_deriv2_nonneg (convex_Ioo a b) hU_cont
        ((hU_cd.differentiableOn (by norm_num)).mono interior_subset)
        (((contDiffOn_deriv_one_of_two hU_cd).differentiableOn one_ne_zero).mono interior_subset)
        fun t ht ↦ ?_
      rw [interior_Ioo] at ht
      have hx : oneDimEquiv.symm t ∈ Ω := by
        rw [hΩ_eq, mem_preimage, oneDimEquiv.apply_symm_apply]; exact ht
      have h1 := hu_d2 (oneDimEquiv.symm t) hx
      rw [hU_eq, fderiv_fderiv_comp_oneDimEquiv, oneDimEquiv.apply_symm_apply] at h1
      change 0 ≤ deriv (deriv U) t
      rw [h1]
      exact hf_nonneg _ hx
    rw [hU_eq, hΩ_eq]
    exact hU_conv.comp_linearMap oneDimEquiv.toLinearMap
  refine ⟨u, hu_cont, hu_cd, hu_conv, hu_fr, hu_det, hu_m, hu_hold, ?_⟩
  intro u' hu'_cont hu'_cd hu'_fr hu'_det
  refine hu_uniq u' hu'_cont hu'_cd hu'_fr fun x hx ↦ ?_
  have h := hu'_det x hx
  rwa [← det_mongeAmpereHessian, Matrix.det_fin_one, mongeAmpereHessian_apply] at h

end OneDimSolvers

end PaperLib.PDE
