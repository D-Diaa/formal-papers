/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.BoundaryCalderonZygmund
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces

import PaperLib.Analysis.PDE.MongeAmpere.Sb.CofactorPerturb
import PaperLib.Analysis.PDE.MongeAmpere.Sb.DirichletExistence
import PaperLib.Analysis.PDE.MongeAmpere.Sb.SobolevUniform

/-!
# Strong `W^{2,p}` Dirichlet Solver for Linearized Monge–Ampère Cofactor Operators

This module establishes the strong `W^{2,p}(Ω)` (`1 < p < ∞`) Dirichlet solvability, uniform
a priori estimates, quantitative perturbation stability, and continuous dependence theory for the
linearized Monge–Ampère cofactor operator
`strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0` on bounded `C^{1,1}` domains
`Ω ⊆ ℝ^{m+1}` (`m ∈ ℕ`). All results are proved under standard Lean axioms.

## Main results

* `PaperLib.PDE.exists_lp_strongNonDivergenceOp_zero`: general `W^{2,p}(Ω, μ) → L^p(Ω, μ)` norm
  bound `‖Lg‖ ≤ n² M ‖u‖` for pure second-order `strongNonDivergenceOp a 0 0` with continuous,
  entrywise `M`-bounded coefficients `a`.
* `PaperLib.PDE.cofactor_uniformlyElliptic_and_holder`: uniform ellipticity and continuous
  `C^{0,γ}(closure Ω)` extension of `mongeAmpereCofactor v.toAmbientFun` for convex
  `v ∈ DomainCkHolderSpace 2 γ` with `‖v‖ ≤ R` and `δ ≤ mongeAmpereDet v.toAmbientFun`.
* `PaperLib.PDE.linearizedCofactor_dirichlet_w2p_existsUnique`: unique strong `W^{2,p}(Ω)`
  inhomogeneous Dirichlet solvability, uniform a priori bound `‖w‖ ≤ C (‖f‖ + ‖g‖)`, and
  quantitative perturbation stability in `(v, f, g)`.
* `PaperLib.PDE.linearizedCofactor_dirichlet_w2p_eq_of_const_zero`: uniqueness of constant
  solutions to the homogeneous linearized cofactor Dirichlet problem.
* `PaperLib.PDE.linearizedCofactor_dirichlet_w2p_tendsto`: sequential continuous dependence of
  `W^{2,p}(Ω)` solutions on `(v, f, g)`.
* `PaperLib.PDE.exists_linearizedCofactor_dirichlet_w2p_solver`: canonical packaged solution
  operator `S : C^{2,γ}(closure Ω) → L^p(Ω) → W^{2,p}(Ω) → W^{2,p}(Ω)` with uniform norm bound,
  quantitative stability, and joint sequential continuity.

## References

* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, `doi:10.4171/170`, `ISBN 978-3-03719-170-5`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001, `doi:10.1007/978-3-642-61798-0`.

## Tags

Monge–Ampère equation, linearized cofactor operator, Calderón–Zygmund theory, strong Dirichlet
problem, Sobolev spaces
-/

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti (Wkp)
open TauCeti.PDE (HasZeroDirichletTrace IsC11Domain UniformlyEllipticOn
  adjugate_sub_adjugate_abs_le calderonZygmund_dirichlet_w2p_inhomogeneous_existsUnique
  calderonZygmund_uniform_holder_w2p_estimate_sb calderonZygmund_uniform_holder_w2p_stability_sb
  cofactorCoeffM cofactorCoeffM_mono cofactorCoeffs cofactorCoeffs_M cofactorCoeffs_a_eq_cofactor
  hasZeroDirichletTrace_zero hessian_entry_abs_le_of_domainCk hessian_entry_sub_abs_le_of_domainCk
  strongNonDivergenceOp strongNonDivergenceOp_ae_eq_mul_of_value_ae_eq_const
  strongNonDivergenceOp_apply strongNonDivergenceOp_sub_zero_ae_sb uniformlyEllipticOn_iff)
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.PDE

/-! ## Section 1: `W^{2,p} → L^p` Bound for Pure Second-Order Non-Divergence Operators -/

section StrongOperatorBound

/-- **Boundedness of pure second-order `strongNonDivergenceOp` from `W^{2,p}` to `L^p`.**
If `a : ℝⁿ → Mat(n, n, ℝ)` is continuous on an open set `Ω ⊆ ℝⁿ` and entrywise bounded by `M ≥ 0`
on `Ω`, then for every additive Haar measure `μ`, every `1 ≤ p ≤ ∞`, and every `u ∈ W^{2,p}(Ω, μ)`,
there exists `Lg ∈ L^p(Ω, μ)` equal to `strongNonDivergenceOp a 0 0 u` `μ`-almost everywhere on
`Ω` with `‖Lg‖ ≤ n² M ‖u‖`. -/
public theorem exists_lp_strongNonDivergenceOp_zero
    {n : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha_cont : ContinuousOn a (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (ha_bnd : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ∀ i j : Fin n, |a x i j| ≤ M)
    (u : Wkp mu Omega p 2) :
    ∃ Lg : Lp ℝ p (mu.restrict Omega),
      (Lg : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega]
        strongNonDivergenceOp a 0 0 u ∧
      ‖Lg‖ ≤ (n : ℝ) ^ 2 * M * ‖u‖ := by
  have hmeas : AEStronglyMeasurable (strongNonDivergenceOp a 0 0 u) (mu.restrict Omega) := by
    have heq : strongNonDivergenceOp a 0 0 u = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ := by
      ext x; simp [strongNonDivergenceOp_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (((continuous_apply_apply i j).comp_continuousOn ha_cont).aestronglyMeasurable
          Omega.isOpen.measurableSet).mul
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.single i 1)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u))).inner
            aestronglyMeasurable_const)
  have hpt : ∀ᵐ x ∂mu.restrict Omega,
      ‖strongNonDivergenceOp a 0 0 u x‖ ≤
        ((n : ℝ) ^ 2 * M) * ‖Wkp.iteratedGradient 1 u x‖ :=
    (ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx ↦ by
      rw [strongNonDivergenceOp_apply]
      simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
      calc ‖∑ i : Fin n, ∑ j : Fin n, a x i j *
              ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, ‖a x i j *
              ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M * ‖Wkp.iteratedGradient 1 u x‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have hin : |⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                  EuclideanSpace.single j 1⟫_ℝ| ≤ ‖Wkp.iteratedGradient 1 u x‖ := by
                have h1 := abs_real_inner_le_norm
                  (Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1))
                  (EuclideanSpace.single j (1 : ℝ))
                have h2 : ‖Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1)‖ ≤
                    ‖Wkp.iteratedGradient 1 u x‖ := by
                  have hk := (Wkp.iteratedGradient 1 u x).le_opNorm
                    (EuclideanSpace.single i (1 : ℝ))
                  simpa only [PiLp.norm_single, norm_one, mul_one] using hk
                have h3 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
                  simp [PiLp.norm_single]
                linarith [mul_le_mul_of_nonneg_right h2
                    (norm_nonneg (EuclideanSpace.single j (1 : ℝ))),
                  show ‖Wkp.iteratedGradient 1 u x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ =
                    ‖Wkp.iteratedGradient 1 u x‖ by rw [h3, mul_one]]
              exact mul_le_mul (ha_bnd x hx i j) hin (abs_nonneg _) hM
        _ = ((n : ℝ) ^ 2 * M) * ‖Wkp.iteratedGradient 1 u x‖ := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hmem : MemLp (strongNonDivergenceOp a 0 0 u) p (mu.restrict Omega) :=
    ((Lp.memLp (Wkp.iteratedGradient 1 u)).norm.const_mul ((n : ℝ) ^ 2 * M)).of_le hmeas
      (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  have hnorm_lp : ‖hmem.toLp _‖ ≤ ((n : ℝ) ^ 2 * M) * ‖Wkp.iteratedGradient 1 u‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul
      (by filter_upwards [hmem.coeFn_toLp, hpt] with x h1 h2; rwa [h1])
  exact hnorm_lp.trans
    (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 u) (by positivity))

end StrongOperatorBound

/-! ## Section 2: Uniform Cofactor Ellipticity and `C^{0,γ}` Extension -/

section CofactorEllipticity

/-- **Uniform ellipticity and `C^{0,γ}(closure Ω)` extension of Monge–Ampère cofactor matrices.**
On any open set `Ω ⊆ ℝ^{m+1}`, for `γ > 0`, `δ > 0`, and `R ≥ 0`, there exist uniform constants
`0 < lam_U ≤ Lam_U` and `K ≥ 0` such that every convex `v ∈ DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ`
with `‖v‖ ≤ R` and `δ ≤ mongeAmpereDet v.toAmbientFun` on `Ω` has uniformly elliptic cofactor
matrix `mongeAmpereCofactor v.toAmbientFun` admitting a continuous `C^{0,γ}(closure Ω)` extension
entrywise bounded by `K` on `closure Ω`. -/
public theorem cofactor_uniformlyElliptic_and_holder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {γ : ℝ≥0} (hγ : 0 < γ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ lam_U Lam_U K : ℝ,
      0 < lam_U ∧ lam_U ≤ Lam_U ∧ 0 ≤ K ∧
      ∀ v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ,
        ConvexOn ℝ Ω v.toAmbientFun → ‖v‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x) →
        UniformlyEllipticOn Ω (mongeAmpereCofactor v.toAmbientFun) lam_U Lam_U ∧
        ∃ a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
          ContinuousOn a (closure Ω) ∧
          UniformlyEllipticOn Ω a lam_U Lam_U ∧
          (∀ i j : Fin (m + 1), HolderOnWith K.toNNReal γ (fun x ↦ a x i j) (closure Ω)) ∧
          (∀ x ∈ closure Ω, ∀ i j : Fin (m + 1), |a x i j| ≤ K) ∧
          (∀ x ∈ Ω, a x = mongeAmpereCofactor v.toAmbientFun x) := by
  let M : ℝ := max R (max δ 1)
  have hM_ge1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hδ_pow : δ ≤ M ^ (m + 1) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans
      (le_self_pow₀ hM_ge1 (Nat.succ_ne_zero m))
  let lam_U : ℝ := δ / M
  let Lam_U : ℝ := M ^ m
  have hlam_pos : 0 < lam_U := div_pos hδ hM_pos
  have hlam_le : lam_U ≤ Lam_U := by
    dsimp only [lam_U, Lam_U]
    rw [div_le_iff₀ hM_pos, ← pow_succ]
    exact hδ_pow
  let K : ℝ := (cofactorCoeffM m R.toNNReal : ℝ)
  have hK_nn : 0 ≤ K := NNReal.coe_nonneg _
  refine ⟨lam_U, Lam_U, K, hlam_pos, hlam_le, hK_nn, fun v hv_conv hv_norm hv_det ↦ ?_⟩
  have hell_v : UniformlyEllipticOn Ω (mongeAmpereCofactor v.toAmbientFun) lam_U Lam_U := by
    have h := (uniformlyEllipticOn_hessian_and_cofactor_of_bounds (by omega : 0 < m + 1)
      hδ hM_pos hδ_pow
      (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hv_conv
        (v.contDiffOn.of_le (by norm_num)) hx)
      hv_det
      (fun x hx ↦ ((v.norm_iteratedFDeriv_apply_le (i := 2) le_rfl hx).trans hv_norm).trans
        (le_max_left _ _))).2
    simpa only [Nat.add_sub_cancel] using h
  let E := cofactorCoeffs hΩ_open v hlam_pos hell_v
  have hv_nn : ‖v‖₊ ≤ R.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal R hR]
    exact hv_norm
  have hEM : E.M ≤ K.toNNReal := by
    dsimp only [E, K]
    rw [Real.toNNReal_coe, cofactorCoeffs_M]
    exact cofactorCoeffM_mono m hv_nn
  have hEa_hol : ∀ i j : Fin (m + 1),
      HolderOnWith K.toNNReal γ (fun x ↦ E.a x i j) (closure Ω) := fun i j ↦
    (E.a_holder i j).mono_const hEM
  have hEa_cont : ContinuousOn E.a (closure Ω) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (hEa_hol i j).continuousOn hγ
  have hEa_eq : ∀ x ∈ Ω, E.a x = mongeAmpereCofactor v.toAmbientFun x := fun x hx ↦
    cofactorCoeffs_a_eq_cofactor hΩ_open v hlam_pos hell_v hx
  have hEa_ell : UniformlyEllipticOn Ω E.a lam_U Lam_U := by
    rw [uniformlyEllipticOn_iff] at hell_v ⊢
    refine ⟨hell_v.1, hell_v.2.1, fun x hx ↦ ?_⟩
    rw [hEa_eq x hx]
    exact hell_v.2.2 hx
  refine ⟨hell_v, E.a, hEa_cont, hEa_ell, hEa_hol, fun x hx i j ↦ ?_, hEa_eq⟩
  exact (E.a_bound x hx i j).trans
    ((NNReal.coe_le_coe.2 hEM).trans_eq (Real.coe_toNNReal K hK_nn))

end CofactorEllipticity

/-! ## Section 3: Strong `W^{2,p}` Linearized Cofactor Dirichlet Solver and Stability -/

section LinearizedCofactorSolver

private lemma strongNonDivergenceOp_congr_ae_of_eqOn {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a₁ a₂ : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha : ∀ x ∈ Ω, a₁ x = a₂ x) (w : Wkp volume ⟨Ω, hΩ_open⟩ p 2) :
    strongNonDivergenceOp a₁ 0 0 w =ᵐ[volume.restrict Ω]
      strongNonDivergenceOp a₂ 0 0 w := by
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, ha x hx]

/-- **Unique strong `W^{2,p}` Dirichlet solvability, uniform a priori bound, and quantitative
perturbation stability for linearized Monge–Ampère cofactor operators.**
On any bounded `C^{1,1}` domain `Ω ⊆ ℝ^{m+1}` (`m ∈ ℕ`), for `1 < p < ∞`, `γ > 0`, `δ > 0`, and
`R ≥ 0`, there exist uniform constants `0 < lam_U ≤ Lam_U`, `C > 0`, and `C_stab > 0` such that
across all convex `v ∈ DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ` with `‖v‖ ≤ R` and
`δ ≤ mongeAmpereDet v.toAmbientFun` on `Ω`:
1. `mongeAmpereCofactor v.toAmbientFun` is uniformly elliptic on `Ω` with constants
   `(lam_U, Lam_U)`;
2. for every `f ∈ L^p(Ω)` and every boundary datum `g ∈ W^{2,p}(Ω)`, the Dirichlet problem
   `HasZeroDirichletTrace (w - g)` and
   `strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w = f` a.e. admits a unique
   solution `w ∈ W^{2,p}(Ω)`, satisfying `‖w‖ ≤ C * (‖f‖ + ‖g‖)`;
3. any two solutions `w₁, w₂` corresponding to admissible `(v₁, f₁, g₁)` and `(v₂, f₂, g₂)` satisfy
   `‖w₁ - w₂‖ ≤ C_stab * (‖f₁ - f₂‖ + ‖g₁ - g₂‖ + ‖v₁ - v₂‖ * (‖w₂‖ + ‖g₁ - g₂‖))`. -/
public theorem linearizedCofactor_dirichlet_w2p_existsUnique {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC11Domain (Nat.succ_pos m) Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {γ : ℝ≥0} (hγ : 0 < γ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ lam_U Lam_U C C_stab : ℝ,
      0 < lam_U ∧ lam_U ≤ Lam_U ∧ 0 < C ∧ 0 < C_stab ∧
      (∀ v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
        ConvexOn ℝ Ω v.toAmbientFun → ‖v‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x) →
        UniformlyEllipticOn Ω (mongeAmpereCofactor v.toAmbientFun) lam_U Lam_U) ∧
      (∀ (v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
          (f : Lp ℝ p (volume.restrict Ω))
          (g : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2),
        ConvexOn ℝ Ω v.toAmbientFun → ‖v‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x) →
        (∃! w : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2,
          HasZeroDirichletTrace (w - g) ∧
          strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
            =ᵐ[volume.restrict Ω] f) ∧
        ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2,
          HasZeroDirichletTrace (w - g) →
          strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
            =ᵐ[volume.restrict Ω] f →
          ‖w‖ ≤ C * (‖f‖ + ‖g‖)) ∧
      (∀ (v₁ v₂ : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
          (f₁ f₂ : Lp ℝ p (volume.restrict Ω))
          (g₁ g₂ w₁ w₂ : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2),
        ConvexOn ℝ Ω v₁.toAmbientFun → ‖v₁‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v₁.toAmbientFun x) →
        ConvexOn ℝ Ω v₂.toAmbientFun → ‖v₂‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v₂.toAmbientFun x) →
        HasZeroDirichletTrace (w₁ - g₁) →
        strongNonDivergenceOp (mongeAmpereCofactor v₁.toAmbientFun) 0 0 w₁
          =ᵐ[volume.restrict Ω] f₁ →
        HasZeroDirichletTrace (w₂ - g₂) →
        strongNonDivergenceOp (mongeAmpereCofactor v₂.toAmbientFun) 0 0 w₂
          =ᵐ[volume.restrict Ω] f₂ →
        ‖w₁ - w₂‖ ≤
          C_stab * (‖f₁ - f₂‖ + ‖g₁ - g₂‖ + ‖v₁ - v₂‖ * (‖w₂‖ + ‖g₁ - g₂‖))) := by
  let Omega : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Ω, hΩ.isOpen⟩
  obtain ⟨lam_U, Lam_U, K, hlam_pos, hlam_le, hK_nn, hcof⟩ :=
    cofactor_uniformlyElliptic_and_holder hΩ.isOpen hγ hδ hR
  obtain ⟨C, hC_pos, -, hCZ_inhom⟩ :=
    calderonZygmund_uniform_holder_w2p_estimate_sb (Omega := Omega) (Nat.succ_pos m) hp hp_top
      hΩ hlam_pos hlam_le hγ hK_nn
  obtain ⟨C₁, hC₁_pos, hCZ_stab⟩ :=
    calderonZygmund_uniform_holder_w2p_stability_sb (Omega := Omega) (Nat.succ_pos m) hp hp_top
      hΩ hlam_pos hlam_le hγ hK_nn
  let C_adj : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (max R 1) ^ m
  have hCadj_nn : 0 ≤ C_adj := by positivity
  let C_stab : ℝ := max C₁
    (max (C₁ * (((m + 1 : ℕ) : ℝ) ^ 2 * K) + 1) (C₁ * (((m + 1 : ℕ) : ℝ) ^ 2 * C_adj)))
  have hCstab_pos : 0 < C_stab := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨lam_U, Lam_U, C, C_stab, hlam_pos, hlam_le, hC_pos, hCstab_pos,
    fun v hv_conv hv_norm hv_det ↦ (hcof v hv_conv hv_norm hv_det).1, ?_, ?_⟩
  · intro v f g hv_conv hv_norm hv_det
    obtain ⟨-, a, ha_cont, ha_ell, ha_hol, -, ha_eq⟩ := hcof v hv_conv hv_norm hv_det
    have hcongr : ∀ w : Wkp volume Omega p 2,
        strongNonDivergenceOp a 0 0 w =ᵐ[volume.restrict Ω] f ↔
        strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
          =ᵐ[volume.restrict Ω] f := fun w ↦
      ⟨fun h ↦ (strongNonDivergenceOp_congr_ae_of_eqOn hΩ.isOpen ha_eq w).symm.trans h,
        fun h ↦ (strongNonDivergenceOp_congr_ae_of_eqOn hΩ.isOpen ha_eq w).trans h⟩
    constructor
    · obtain ⟨-, -, hCZ_ex, -⟩ := calderonZygmund_dirichlet_w2p_inhomogeneous_existsUnique
        (Nat.succ_pos m) (mu := volume) hp hp_top (Omega := Omega) hΩ (a := a)
        (b := 0) (c := 0) (β := 0) (γ := 0)
        ha_cont ha_ell aestronglyMeasurable_const (.of_forall fun _ ↦ by simp)
        aestronglyMeasurable_const (.of_forall fun _ ↦ by simp) (.of_forall fun _ ↦ le_rfl)
      obtain ⟨w, ⟨hw_tr, hw_pde⟩, hw_uniq⟩ := hCZ_ex f g
      exact ⟨w, ⟨hw_tr, (hcongr w).1 hw_pde⟩,
        fun w' ⟨hw'_tr, hw'_pde⟩ ↦ hw_uniq w' ⟨hw'_tr, (hcongr w').2 hw'_pde⟩⟩
    · intro w hw_tr hw_pde
      exact hCZ_inhom a ha_ell ha_hol w g f hw_tr ((hcongr w).2 hw_pde)
  · intro v₁ v₂ f₁ f₂ g₁ g₂ w₁ w₂ hv₁_conv hv₁_norm hv₁_det hv₂_conv hv₂_norm hv₂_det
      hw₁_tr hw₁_pde hw₂_tr hw₂_pde
    obtain ⟨-, a₁, -, ha₁_ell, ha₁_hol, -, ha₁_eq⟩ := hcof v₁ hv₁_conv hv₁_norm hv₁_det
    obtain ⟨-, a₂, ha₂_cont, -, -, ha₂_bnd, ha₂_eq⟩ := hcof v₂ hv₂_conv hv₂_norm hv₂_det
    have ha_diff : ∀ x ∈ Ω, ∀ i j : Fin (m + 1), |a₁ x i j - a₂ x i j| ≤ C_adj * ‖v₁ - v₂‖ := by
      intro x hx i j
      rw [ha₁_eq x hx, ha₂_eq x hx, mongeAmpereCofactor_def, mongeAmpereCofactor_def]
      have hadj := adjugate_sub_adjugate_abs_le (M := max R 1) (δ := ‖v₁ - v₂‖)
        (norm_nonneg _)
        (fun r c ↦ (hessian_entry_abs_le_of_domainCk le_rfl hΩ.isOpen v₁ hx r c).trans
          (hv₁_norm.trans (le_max_left _ _)))
        (fun r c ↦ (hessian_entry_abs_le_of_domainCk le_rfl hΩ.isOpen v₂ hx r c).trans
          (hv₂_norm.trans (le_max_left _ _)))
        (fun r c ↦ hessian_entry_sub_abs_le_of_domainCk le_rfl hΩ.isOpen v₁ v₂ hx r c)
        i j
      simpa only [Nat.add_sub_cancel, max_eq_left (le_max_right R 1)] using hadj
    obtain ⟨Lg, hLg_ae, hLg_norm⟩ := exists_lp_strongNonDivergenceOp_zero (Omega := Omega)
      hK_nn (ha₂_cont.mono subset_closure) (fun x hx i j ↦ ha₂_bnd x (subset_closure hx) i j)
      (g₂ - g₁)
    have hLg_norm' : ‖Lg‖ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * K * ‖g₁ - g₂‖ := by
      rw [norm_sub_rev] at hLg_norm
      exact hLg_norm
    have htr_diff : HasZeroDirichletTrace (w₁ - (w₂ - (g₂ - g₁))) := by
      have heq : w₁ - (w₂ - (g₂ - g₁)) = (w₁ - g₁) - (w₂ - g₂) := by abel
      rw [heq]
      exact hw₁_tr.sub hw₂_tr
    have hpde₁ : strongNonDivergenceOp a₁ 0 0 w₁ =ᵐ[volume.restrict Ω] f₁ :=
      (strongNonDivergenceOp_congr_ae_of_eqOn hΩ.isOpen ha₁_eq w₁).trans hw₁_pde
    have hpde₂ : strongNonDivergenceOp a₂ 0 0 (w₂ - (g₂ - g₁)) =ᵐ[volume.restrict Ω]
        ((f₂ - Lg : Lp ℝ p (volume.restrict Ω)) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
      have hw₂_a₂ : strongNonDivergenceOp a₂ 0 0 w₂ =ᵐ[volume.restrict Ω] f₂ :=
        (strongNonDivergenceOp_congr_ae_of_eqOn hΩ.isOpen ha₂_eq w₂).trans hw₂_pde
      filter_upwards [strongNonDivergenceOp_sub_zero_ae_sb a₂ w₂ (g₂ - g₁), hw₂_a₂, hLg_ae,
        Lp.coeFn_sub f₂ Lg] with x hsub h1 h2 h3
      rw [hsub, h1, ← h2, h3, Pi.sub_apply]
    have hstab := hCZ_stab a₁ a₂ (mul_nonneg hCadj_nn (norm_nonneg _)) ha₁_ell ha₁_hol
      (ha₂_cont.mono subset_closure) ha_diff w₁ (w₂ - (g₂ - g₁)) f₁ (f₂ - Lg)
      htr_diff hpde₁ hpde₂
    have hrhs : ‖f₁ - (f₂ - Lg)‖ ≤ ‖f₁ - f₂‖ + ((m + 1 : ℕ) : ℝ) ^ 2 * K * ‖g₁ - g₂‖ := by
      have heq : f₁ - (f₂ - Lg) = (f₁ - f₂) + Lg := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hLg_norm')
    have hu₂_norm : ‖w₂ - (g₂ - g₁)‖ ≤ ‖w₂‖ + ‖g₁ - g₂‖ := by
      simpa only [norm_sub_rev g₂ g₁] using norm_sub_le w₂ (g₂ - g₁)
    have hsplit : w₁ - w₂ = (w₁ - (w₂ - (g₂ - g₁))) + (g₁ - g₂) := by abel
    have hC1_le : C₁ ≤ C_stab := le_max_left _ _
    have hC2_le : C₁ * (((m + 1 : ℕ) : ℝ) ^ 2 * K) + 1 ≤ C_stab :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hC3_le : C₁ * (((m + 1 : ℕ) : ℝ) ^ 2 * C_adj) ≤ C_stab :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    rw [hsplit]
    calc ‖(w₁ - (w₂ - (g₂ - g₁))) + (g₁ - g₂)‖
        ≤ ‖w₁ - (w₂ - (g₂ - g₁))‖ + ‖g₁ - g₂‖ := norm_add_le _ _
      _ ≤ C₁ * (‖f₁ - (f₂ - Lg)‖ +
            ((m + 1 : ℕ) : ℝ) ^ 2 * (C_adj * ‖v₁ - v₂‖) * ‖w₂ - (g₂ - g₁)‖) + ‖g₁ - g₂‖ :=
          add_le_add hstab le_rfl
      _ ≤ C₁ * ((‖f₁ - f₂‖ + ((m + 1 : ℕ) : ℝ) ^ 2 * K * ‖g₁ - g₂‖) +
            ((m + 1 : ℕ) : ℝ) ^ 2 * (C_adj * ‖v₁ - v₂‖) * (‖w₂‖ + ‖g₁ - g₂‖)) + ‖g₁ - g₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left
            (add_le_add hrhs (mul_le_mul_of_nonneg_left hu₂_norm (by positivity)))
            hC₁_pos.le) le_rfl
      _ = C₁ * ‖f₁ - f₂‖ + (C₁ * (((m + 1 : ℕ) : ℝ) ^ 2 * K) + 1) * ‖g₁ - g₂‖ +
            (C₁ * (((m + 1 : ℕ) : ℝ) ^ 2 * C_adj)) * (‖v₁ - v₂‖ * (‖w₂‖ + ‖g₁ - g₂‖)) := by
          ring
      _ ≤ C_stab * ‖f₁ - f₂‖ + C_stab * ‖g₁ - g₂‖ +
            C_stab * (‖v₁ - v₂‖ * (‖w₂‖ + ‖g₁ - g₂‖)) :=
          add_le_add
            (add_le_add
              (mul_le_mul_of_nonneg_right hC1_le (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hC2_le (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right hC3_le (by positivity))
      _ = C_stab * (‖f₁ - f₂‖ + ‖g₁ - g₂‖ + ‖v₁ - v₂‖ * (‖w₂‖ + ‖g₁ - g₂‖)) := by ring

/-- **Constant-boundary uniqueness for the homogeneous linearized cofactor Dirichlet problem.**
If `v ∈ DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ` is convex with `δ ≤ mongeAmpereDet v.toAmbientFun`
on a bounded `C^{1,1}` domain `Ω`, and `g ∈ W^{2,p}(Ω)` represents a constant `c : ℝ` almost
everywhere on `Ω`, then any solution `w ∈ W^{2,p}(Ω)` of `HasZeroDirichletTrace (w - g)` and
`strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w = 0` a.e. satisfies `w = g`. -/
public theorem linearizedCofactor_dirichlet_w2p_eq_of_const_zero {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC11Domain (Nat.succ_pos m) Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {γ : ℝ≥0} (hγ : 0 < γ) {δ : ℝ} (hδ : 0 < δ)
    {v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
    (hv_conv : ConvexOn ℝ Ω v.toAmbientFun)
    (hv_det : ∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x)
    {g w : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2} {c : ℝ}
    (hg_const : (Wkp.value 2 g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict Ω] fun _ ↦ c)
    (hw_tr : HasZeroDirichletTrace (w - g))
    (hw_pde : strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
      =ᵐ[volume.restrict Ω] (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) :
    w = g := by
  obtain ⟨_, _, _, _, -, -, -, -, -, hex, -⟩ :=
    linearizedCofactor_dirichlet_w2p_existsUnique hΩ hp hp_top hγ hδ (norm_nonneg v)
  have huniq := (hex v (0 : Lp ℝ p (volume.restrict Ω)) g hv_conv le_rfl hv_det).1
  have hw_pde0 : strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
      =ᵐ[volume.restrict Ω]
        ((0 : Lp ℝ p (volume.restrict Ω)) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
    hw_pde.trans (Lp.coeFn_zero ℝ p (volume.restrict Ω)).symm
  have hg_tr : HasZeroDirichletTrace (g - g) := by
    rw [sub_self]
    exact hasZeroDirichletTrace_zero
  have hg_pde0 : strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 g
      =ᵐ[volume.restrict Ω]
        ((0 : Lp ℝ p (volume.restrict Ω)) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
    have hconst := strongNonDivergenceOp_ae_eq_mul_of_value_ae_eq_const
      (mongeAmpereCofactor v.toAmbientFun) 0 0 g c hg_const
    filter_upwards [hconst, Lp.coeFn_zero ℝ p (volume.restrict Ω)] with x hx hz
    rw [hx, hz]
    simp
  exact huniq.unique ⟨hw_tr, hw_pde0⟩ ⟨hg_tr, hg_pde0⟩

/-- **Sequential continuous dependence for the strong `W^{2,p}` linearized cofactor Dirichlet
problem.** If `v_seq → v` in `DomainCkHolderSpace 2 γ` (all convex with `‖·‖ ≤ R` and
`δ ≤ mongeAmpereDet`), `f_seq → f` in `L^p(Ω)`, and `g_seq → g` in `W^{2,p}(Ω)`, then the
corresponding Dirichlet solutions satisfy `w_seq → w` in `W^{2,p}(Ω)`. -/
public theorem linearizedCofactor_dirichlet_w2p_tendsto {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC11Domain (Nat.succ_pos m) Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {γ : ℝ≥0} (hγ : 0 < γ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    {v_seq : ℕ → DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
    {v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
    {f_seq : ℕ → Lp ℝ p (volume.restrict Ω)} {f : Lp ℝ p (volume.restrict Ω)}
    {g_seq : ℕ → Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2} {g : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2}
    {w_seq : ℕ → Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2} {w : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2}
    (hv_seq_mem : ∀ k, ConvexOn ℝ Ω (v_seq k).toAmbientFun ∧ ‖v_seq k‖ ≤ R ∧
      ∀ x ∈ Ω, δ ≤ mongeAmpereDet (v_seq k).toAmbientFun x)
    (hv_conv : ConvexOn ℝ Ω v.toAmbientFun) (hv_norm : ‖v‖ ≤ R)
    (hv_det : ∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x)
    (hw_seq_tr : ∀ k, HasZeroDirichletTrace (w_seq k - g_seq k))
    (hw_seq_pde : ∀ k,
      strongNonDivergenceOp (mongeAmpereCofactor (v_seq k).toAmbientFun) 0 0 (w_seq k)
        =ᵐ[volume.restrict Ω] f_seq k)
    (hw_tr : HasZeroDirichletTrace (w - g))
    (hw_pde : strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
      =ᵐ[volume.restrict Ω] f)
    (hv_tend : Tendsto v_seq atTop (𝓝 v))
    (hf_tend : Tendsto f_seq atTop (𝓝 f))
    (hg_tend : Tendsto g_seq atTop (𝓝 g)) :
    Tendsto w_seq atTop (𝓝 w) := by
  obtain ⟨_, _, _, C_stab, -, -, -, -, -, -, hstab⟩ :=
    linearizedCofactor_dirichlet_w2p_existsUnique hΩ hp hp_top hγ hδ hR
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv_tend hf_tend hg_tend ⊢
  have hle : ∀ k, ‖w_seq k - w‖ ≤
      C_stab * (‖f_seq k - f‖ + ‖g_seq k - g‖ +
        ‖v_seq k - v‖ * (‖w‖ + ‖g_seq k - g‖)) := fun k ↦
    hstab (v_seq k) v (f_seq k) f (g_seq k) g (w_seq k) w
      (hv_seq_mem k).1 (hv_seq_mem k).2.1 (hv_seq_mem k).2.2
      hv_conv hv_norm hv_det (hw_seq_tr k) (hw_seq_pde k) hw_tr hw_pde
  have hrhs_tend : Tendsto
      (fun k ↦ C_stab * (‖f_seq k - f‖ + ‖g_seq k - g‖ +
        ‖v_seq k - v‖ * (‖w‖ + ‖g_seq k - g‖)))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C_stab)).mul
      ((hf_tend.add hg_tend).add (hv_tend.mul ((tendsto_const_nhds (x := ‖w‖)).add hg_tend)))
    simpa only [add_zero, zero_mul, mul_zero] using h
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hrhs_tend

/-- **Canonical strong `W^{2,p}` solution operator for the linearized Monge–Ampère cofactor
Dirichlet problem.** On any bounded `C^{1,1}` domain `Ω ⊆ ℝ^{m+1}` (`1 < p < ∞`, `γ > 0`, `δ > 0`,
`R ≥ 0`), there exist uniform constants `0 < lam_U ≤ Lam_U`, `C > 0`, `C_stab > 0` and a solution
operator `S : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ → Lp ℝ p (volume.restrict Ω) →
Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2` assigning to each admissible convex
`v` (`‖v‖ ≤ R`, `δ ≤ mongeAmpereDet v.toAmbientFun`), right-hand side `f`, and boundary datum `g`
the unique `W^{2,p}(Ω)` solution `S v f g`, satisfying the uniform a priori estimate, quantitative
perturbation stability, and joint sequential continuity in `(v, f, g)`. -/
public theorem exists_linearizedCofactor_dirichlet_w2p_solver {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC11Domain (Nat.succ_pos m) Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {γ : ℝ≥0} (hγ : 0 < γ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ (lam_U Lam_U C C_stab : ℝ)
      (S : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ →
        Lp ℝ p (volume.restrict Ω) →
        Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2 →
        Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2),
      0 < lam_U ∧ lam_U ≤ Lam_U ∧ 0 < C ∧ 0 < C_stab ∧
      (∀ v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
        ConvexOn ℝ Ω v.toAmbientFun → ‖v‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x) →
        UniformlyEllipticOn Ω (mongeAmpereCofactor v.toAmbientFun) lam_U Lam_U) ∧
      (∀ (v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
          (f : Lp ℝ p (volume.restrict Ω))
          (g : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2),
        ConvexOn ℝ Ω v.toAmbientFun → ‖v‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x) →
        ‖S v f g‖ ≤ C * (‖f‖ + ‖g‖) ∧
        HasZeroDirichletTrace (S v f g - g) ∧
        strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 (S v f g)
          =ᵐ[volume.restrict Ω] f ∧
        ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2,
          HasZeroDirichletTrace (w - g) →
          strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
            =ᵐ[volume.restrict Ω] f →
          w = S v f g) ∧
      (∀ (v₁ v₂ : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
          (f₁ f₂ : Lp ℝ p (volume.restrict Ω))
          (g₁ g₂ : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2),
        ConvexOn ℝ Ω v₁.toAmbientFun → ‖v₁‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v₁.toAmbientFun x) →
        ConvexOn ℝ Ω v₂.toAmbientFun → ‖v₂‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v₂.toAmbientFun x) →
        ‖S v₁ f₁ g₁ - S v₂ f₂ g₂‖ ≤
          C_stab * (‖f₁ - f₂‖ + ‖g₁ - g₂‖ +
            ‖v₁ - v₂‖ * (‖S v₂ f₂ g₂‖ + ‖g₁ - g₂‖))) ∧
      (∀ {v_seq : ℕ → DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
          {v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
          {f_seq : ℕ → Lp ℝ p (volume.restrict Ω)}
          {f : Lp ℝ p (volume.restrict Ω)}
          {g_seq : ℕ → Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2}
          {g : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2},
        (∀ k, ConvexOn ℝ Ω (v_seq k).toAmbientFun ∧ ‖v_seq k‖ ≤ R ∧
          ∀ x ∈ Ω, δ ≤ mongeAmpereDet (v_seq k).toAmbientFun x) →
        ConvexOn ℝ Ω v.toAmbientFun → ‖v‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x) →
        Tendsto v_seq atTop (𝓝 v) →
        Tendsto f_seq atTop (𝓝 f) →
        Tendsto g_seq atTop (𝓝 g) →
        Tendsto (fun k ↦ S (v_seq k) (f_seq k) (g_seq k)) atTop (𝓝 (S v f g))) := by
  classical
  obtain ⟨lam_U, Lam_U, C, C_stab, hlam_pos, hlam_le, hC_pos, hCstab_pos, hell, hex, hstab⟩ :=
    linearizedCofactor_dirichlet_w2p_existsUnique hΩ hp hp_top hγ hδ hR
  have hpick : ∀ (v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
      (f : Lp ℝ p (volume.restrict Ω))
      (g : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2),
      ∃ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2,
        ConvexOn ℝ Ω v.toAmbientFun → ‖v‖ ≤ R →
        (∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x) →
        ‖w‖ ≤ C * (‖f‖ + ‖g‖) ∧
        HasZeroDirichletTrace (w - g) ∧
        strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
          =ᵐ[volume.restrict Ω] f ∧
        ∀ w' : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2,
          HasZeroDirichletTrace (w' - g) →
          strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w'
            =ᵐ[volume.restrict Ω] f →
          w' = w := fun v f g ↦ by
    by_cases h : ConvexOn ℝ Ω v.toAmbientFun ∧ ‖v‖ ≤ R ∧
        ∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x
    · obtain ⟨⟨w, ⟨hw_tr, hw_pde⟩, hw_uniq⟩, hw_bnd⟩ := hex v f g h.1 h.2.1 h.2.2
      exact ⟨w, fun _ _ _ ↦ ⟨hw_bnd w hw_tr hw_pde, hw_tr, hw_pde,
        fun w' ht hp' ↦ hw_uniq w' ⟨ht, hp'⟩⟩⟩
    · exact ⟨0, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ h⟩
  let S : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ →
      Lp ℝ p (volume.restrict Ω) →
      Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2 →
      Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2 :=
    fun v f g ↦ (hpick v f g).choose
  have hS : ∀ (v : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
      (f : Lp ℝ p (volume.restrict Ω))
      (g : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2),
      ConvexOn ℝ Ω v.toAmbientFun → ‖v‖ ≤ R →
      (∀ x ∈ Ω, δ ≤ mongeAmpereDet v.toAmbientFun x) →
      ‖S v f g‖ ≤ C * (‖f‖ + ‖g‖) ∧
      HasZeroDirichletTrace (S v f g - g) ∧
      strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 (S v f g)
        =ᵐ[volume.restrict Ω] f ∧
      ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ p 2,
        HasZeroDirichletTrace (w - g) →
        strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
          =ᵐ[volume.restrict Ω] f →
        w = S v f g := fun v f g h1 h2 h3 ↦ (hpick v f g).choose_spec h1 h2 h3
  refine ⟨lam_U, Lam_U, C, C_stab, S, hlam_pos, hlam_le, hC_pos, hCstab_pos, hell, hS,
    fun v₁ v₂ f₁ f₂ g₁ g₂ h1c h1n h1d h2c h2n h2d ↦ ?_,
    fun {v_seq v f_seq f g_seq g} hvm hvc hvn hvd hvt hft hgt ↦ ?_⟩
  · have hs1 := hS v₁ f₁ g₁ h1c h1n h1d
    have hs2 := hS v₂ f₂ g₂ h2c h2n h2d
    exact hstab v₁ v₂ f₁ f₂ g₁ g₂ (S v₁ f₁ g₁) (S v₂ f₂ g₂) h1c h1n h1d h2c h2n h2d
      hs1.2.1 hs1.2.2.1 hs2.2.1 hs2.2.2.1
  · exact linearizedCofactor_dirichlet_w2p_tendsto hΩ hp hp_top hγ hδ hR hvm hvc hvn hvd
      (fun k ↦ (hS (v_seq k) (f_seq k) (g_seq k) (hvm k).1 (hvm k).2.1 (hvm k).2.2).2.1)
      (fun k ↦ (hS (v_seq k) (f_seq k) (g_seq k) (hvm k).1 (hvm k).2.1 (hvm k).2.2).2.2.1)
      (hS v f g hvc hvn hvd).2.1 (hS v f g hvc hvn hvd).2.2.1 hvt hft hgt

end LinearizedCofactorSolver

end PaperLib.PDE

end
