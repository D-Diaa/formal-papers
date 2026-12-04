/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Homogenization.DifferenceOperators
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Discrete-to-Continuum $H$-Convergence and Limit Uniqueness

Discrete-to-continuum $H$-convergence for divergence-form elliptic difference operators on
$\varepsilon \mathbb{Z}^d \subseteq \mathbb{R}^d$, homogenized conductivity matrices for
unscaled stationary or deterministic lattice coefficients, and uniqueness of constant uniformly
elliptic $H$-limits on bounded nonempty open domains.

## Main declarations

* `DiscreteHConvergesOn`, `discreteHConvergesOn_def`, `discreteHConvergesOn_iff`.
* `IsHomogenizedMatrix`, `isHomogenizedMatrix_def`, `isHomogenizedMatrix_iff`.
* `DiscreteHConvergesOn.eq_of_const`.

## References

* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.
-/

public section
namespace EllipticHomogenization
noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix Topology

section HConvergence

/-- Discrete-to-continuum $H$-convergence of a family of lattice difference operators
$A_{\mathrm{fam}}(\varepsilon)$ on an open set $Q \subseteq \mathbb{R}^d$ to a continuum matrix
field $A_0 : \mathbb{R}^d \to \mathbb{R}^{d \times d}$. -/
def DiscreteHConvergesOn {d : ℕ} (Q : Set (EuclideanSpace ℝ (Fin d))) (hQ : IsOpen Q)
    (Λ : Finset (Fin d → ℤ)) (A_fam : ℝ → (Fin d → ℤ) → Matrix Λ Λ ℝ)
    (A₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (f : Lp ℝ 2 (volume.restrict Q)) (f_fam : ℝ → (Fin d → ℤ) → ℝ),
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2 (volume.restrict Q))
      (𝓝[>] 0) (𝓝 0) →
    ∀ u_fam : ℝ → (Fin d → ℤ) → ℝ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q ε (u_fam ε) ∧
        ∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ (A_fam ε) (u_fam ε) k = f_fam ε k) →
      ∀ u₀ : W1p0 volume ⟨Q, hQ⟩ 2, TauCeti.PDE.IsWeakSolutionDirichlet A₀ 0 0 f u₀ →
        (∀ g, MemLp g 2 (volume.restrict Q) →
          Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (u_fam ε) x * g x) (𝓝[>] 0)
            (𝓝 (∫ x in Q, W1p.value (u₀ : W1p volume ⟨Q, hQ⟩ 2) x * g x))) ∧
        (∀ (r : Fin d) g, MemLp g 2 (volume.restrict Q) →
          Tendsto (fun ε ↦ ∫ x in Q,
            meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * g x) (𝓝[>] 0)
            (𝓝 (∫ x in Q, W1p.gradient (u₀ : W1p volume ⟨Q, hQ⟩ 2) x r * g x))) ∧
        (∀ (r : Fin d) g, MemLp g 2 (volume.restrict Q) →
          Tendsto (fun ε ↦ ∫ x in Q,
            meshExtend ε (fun k ↦ discreteFluxVec ε Λ (A_fam ε) (u_fam ε) k r) x * g x) (𝓝[>] 0)
            (𝓝 (∫ x in Q, (A₀ x *ᵥ W1p.gradient (u₀ : W1p volume ⟨Q, hQ⟩ 2) x) r * g x)))

lemma discreteHConvergesOn_def {d : ℕ} (Q : Set (EuclideanSpace ℝ (Fin d)))
    (hQ : IsOpen Q) (Λ : Finset (Fin d → ℤ)) (A_fam : ℝ → (Fin d → ℤ) → Matrix Λ Λ ℝ)
    (A₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    DiscreteHConvergesOn Q hQ Λ A_fam A₀ =
      ∀ (f : Lp ℝ 2 (volume.restrict Q)) (f_fam : ℝ → (Fin d → ℤ) → ℝ),
        Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2 (volume.restrict Q))
          (𝓝[>] 0) (𝓝 0) →
        ∀ u_fam : ℝ → (Fin d → ℤ) → ℝ,
          (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q ε (u_fam ε) ∧
            ∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ (A_fam ε) (u_fam ε) k = f_fam ε k) →
          ∀ u₀ : W1p0 volume ⟨Q, hQ⟩ 2, TauCeti.PDE.IsWeakSolutionDirichlet A₀ 0 0 f u₀ →
            (∀ g, MemLp g 2 (volume.restrict Q) →
              Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (u_fam ε) x * g x) (𝓝[>] 0)
                (𝓝 (∫ x in Q, W1p.value (u₀ : W1p volume ⟨Q, hQ⟩ 2) x * g x))) ∧
            (∀ (r : Fin d) g, MemLp g 2 (volume.restrict Q) →
              Tendsto (fun ε ↦ ∫ x in Q,
                meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * g x) (𝓝[>] 0)
                (𝓝 (∫ x in Q, W1p.gradient (u₀ : W1p volume ⟨Q, hQ⟩ 2) x r * g x))) ∧
            (∀ (r : Fin d) g, MemLp g 2 (volume.restrict Q) →
              Tendsto (fun ε ↦ ∫ x in Q,
                meshExtend ε (fun k ↦ discreteFluxVec ε Λ (A_fam ε) (u_fam ε) k r) x * g x)
                (𝓝[>] 0)
                (𝓝 (∫ x in Q, (A₀ x *ᵥ W1p.gradient (u₀ : W1p volume ⟨Q, hQ⟩ 2) x) r * g x))) :=
  by rfl

lemma discreteHConvergesOn_iff {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {hQ : IsOpen Q} {Λ : Finset (Fin d → ℤ)}
    {A_fam : ℝ → (Fin d → ℤ) → Matrix Λ Λ ℝ}
    {A₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} :
    DiscreteHConvergesOn Q hQ Λ A_fam A₀ ↔
      ∀ (f : Lp ℝ 2 (volume.restrict Q)) (f_fam : ℝ → (Fin d → ℤ) → ℝ),
        Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2 (volume.restrict Q))
          (𝓝[>] 0) (𝓝 0) →
        ∀ u_fam : ℝ → (Fin d → ℤ) → ℝ,
          (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q ε (u_fam ε) ∧
            ∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ (A_fam ε) (u_fam ε) k = f_fam ε k) →
          ∀ u₀ : W1p0 volume ⟨Q, hQ⟩ 2, TauCeti.PDE.IsWeakSolutionDirichlet A₀ 0 0 f u₀ →
            (∀ g, MemLp g 2 (volume.restrict Q) →
              Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (u_fam ε) x * g x) (𝓝[>] 0)
                (𝓝 (∫ x in Q, W1p.value (u₀ : W1p volume ⟨Q, hQ⟩ 2) x * g x))) ∧
            (∀ (r : Fin d) g, MemLp g 2 (volume.restrict Q) →
              Tendsto (fun ε ↦ ∫ x in Q,
                meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * g x) (𝓝[>] 0)
                (𝓝 (∫ x in Q, W1p.gradient (u₀ : W1p volume ⟨Q, hQ⟩ 2) x r * g x))) ∧
            (∀ (r : Fin d) g, MemLp g 2 (volume.restrict Q) →
              Tendsto (fun ε ↦ ∫ x in Q,
                meshExtend ε (fun k ↦ discreteFluxVec ε Λ (A_fam ε) (u_fam ε) k r) x * g x)
                (𝓝[>] 0)
                (𝓝 (∫ x in Q, (A₀ x *ᵥ W1p.gradient (u₀ : W1p volume ⟨Q, hQ⟩ 2) x) r * g x))) :=
  by rfl

/-- Constant homogenized conductivity matrix predicate for an unscaled lattice operator
$A_1 : \mathbb{Z}^d \to \mathbb{R}^{\Lambda \times \Lambda}$ on an open domain $Q$. -/
def IsHomogenizedMatrix {d : ℕ} (Q : Set (EuclideanSpace ℝ (Fin d))) (hQ : IsOpen Q)
    (Λ : Finset (Fin d → ℤ)) (A₁ : (Fin d → ℤ) → Matrix Λ Λ ℝ)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  DiscreteHConvergesOn Q hQ Λ (fun _ ↦ A₁) (fun _ ↦ A₀)

lemma isHomogenizedMatrix_def {d : ℕ} (Q : Set (EuclideanSpace ℝ (Fin d)))
    (hQ : IsOpen Q) (Λ : Finset (Fin d → ℤ)) (A₁ : (Fin d → ℤ) → Matrix Λ Λ ℝ)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsHomogenizedMatrix Q hQ Λ A₁ A₀ = DiscreteHConvergesOn Q hQ Λ (fun _ ↦ A₁) (fun _ ↦ A₀) :=
  by rfl

lemma isHomogenizedMatrix_iff {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {hQ : IsOpen Q} {Λ : Finset (Fin d → ℤ)}
    {A₁ : (Fin d → ℤ) → Matrix Λ Λ ℝ} {A₀ : Matrix (Fin d) (Fin d) ℝ} :
    IsHomogenizedMatrix Q hQ Λ A₁ A₀ ↔ DiscreteHConvergesOn Q hQ Λ (fun _ ↦ A₁) (fun _ ↦ A₀) :=
  by rfl

private lemma memLp_energyIntegrand_const_elliptic {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsOpen Q) {A : Matrix (Fin d) (Fin d) ℝ}
    {lam Lam : ℝ} (hell : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A) lam Lam) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand ((fun _ ↦ A) x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤ (volume.restrict (⟨Q, hQ⟩ : Opens _)) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := ⟨Q, hQ⟩)
    (b := 0) (c := 0) (beta := 0) (gamma := 0) hell.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hell.upper_bound hx η ξ)
    (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])

private lemma existsUnique_dirichlet_const_of_subset_ball {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsOpen Q) {R : ℝ}
    (hQ_ball : Q ⊆ Metric.ball 0 R) {A : Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hell : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A) lam Lam)
    (f : Lp ℝ 2 (volume.restrict Q)) :
    ∃! u : W1p0 volume ⟨Q, hQ⟩ 2, TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ A) 0 0 f u := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne d) with ⟨n, rfl⟩
  exact TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (Omega := ⟨Q, hQ⟩) (b := 0) (c := 0) hell aestronglyMeasurable_const
    aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
    (gamma := 0) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
    (fun _ _ ↦ le_rfl) hQ_ball (by simpa using hell.pos) f

private lemma tendsto_eLpNorm_meshExtend_gridPoint {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ_bdd : Bornology.IsBounded Q) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) {F : Lp ℝ 2 (volume.restrict Q)}
    (hF : (F : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Q] ψ) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x - F x) 2
      (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_bdd.measure_lt_top]⟩
  have huc : UniformContinuous ψ := hψ_cs.uniformContinuous_of_continuous hψ_cont
  suffices hψ_lim : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x -
      ψ x) 2 (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) from
    hψ_lim.congr fun ε ↦ eLpNorm_congr_ae (hF.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  let V : ℝ≥0∞ := volume.restrict Q Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hV_fin : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  let η₁ : ℝ := (min (η / 2) 1).toReal / (V.toReal + 1)
  have hη₁_pos : 0 < η₁ := div_pos (ENNReal.toReal_pos
    (lt_min (ENNReal.half_pos hη.ne') zero_lt_one).ne'
    ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc η₁ hη₁_pos
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ_pos (by positivity : (0 : ℝ) < Real.sqrt d + 1))]
    with ε ⟨hε_pos, hε_lt⟩
  have hdist : ∀ x : EuclideanSpace ℝ (Fin d), dist (gridPoint ε (meshIndex ε x)) x ≤
      Real.sqrt d * ε := fun x ↦ by
    have hcell : x ∈ gridCell ε (meshIndex ε x) :=
      (mem_gridCell_iff_meshIndex_eq hε_pos x _).mpr rfl
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    refine (Finset.sum_le_sum (g := fun _ ↦ ε ^ 2) fun r _ ↦ ?_).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul])
    rcases (mem_gridCell.mp hcell) r with ⟨h1, h2⟩
    simp only [PiLp.sub_apply, gridPoint_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [h1, h2]
  have hpt : ∀ x, ‖meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x - ψ x‖ ≤ η₁ := fun x ↦ by
    rw [meshExtend_def, Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδ ((hdist x).trans_lt ?_)).le
    calc Real.sqrt d * ε < (Real.sqrt d + 1) * (δ / (Real.sqrt d + 1)) := by
          nlinarith [Real.sqrt_nonneg d]
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hle : eLpNorm (fun x ↦ meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x - ψ x) 2
      (volume.restrict Q) ≤ V * ENNReal.ofReal η₁ :=
    eLpNorm_le_of_ae_bound
      ((measurable_meshExtend ε _).aestronglyMeasurable.sub hψ_cont.aestronglyMeasurable)
      (Eventually.of_forall hpt)
  have hprod : V * ENNReal.ofReal η₁ ≤ min (η / 2) 1 := by
    rw [mul_comm, ← ENNReal.ofReal_toReal hV_fin, ← ENNReal.ofReal_mul hη₁_pos.le]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
      (ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne)
    dsimp only [η₁]; rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) ENNReal.toReal_nonneg
      (by nlinarith [ENNReal.toReal_nonneg (a := min (η / 2) 1), ENNReal.toReal_nonneg (a := V)])
  exact hle.trans (hprod.trans ((min_le_left _ _).trans ENNReal.half_le_self))

private lemma ae_eq_of_forall_setIntegral_mul_eq {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict Q)) (hf₂ : MemLp f₂ 2 (volume.restrict Q))
    (heq : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, MemLp g 2 (volume.restrict Q) →
      ∫ x in Q, f₁ x * g x = ∫ x in Q, f₂ x * g x) :
    f₁ =ᵐ[volume.restrict Q] f₂ := by
  let diff := fun x ↦ f₁ x - f₂ x
  have hdiff_lp : MemLp diff 2 (volume.restrict Q) := hf₁.sub hf₂
  have hint_sq := (memLp_two_iff_integrable_sq hdiff_lp.aestronglyMeasurable).mp hdiff_lp
  have hzero : ∫ x in Q, (diff x) ^ 2 = 0 := by
    rw [show (fun x ↦ (diff x) ^ 2) = fun x ↦ (f₁ * diff) x - (f₂ * diff) x by
          ext x; simp [diff]; ring,
      integral_sub (hf₁.integrable_mul hdiff_lp) (hf₂.integrable_mul hdiff_lp),
      sub_eq_zero]
    exact heq diff hdiff_lp
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hzero]
    with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

private lemma memLp_finset_sum_two {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ S, f i x) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MemLp.zero']
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma gradient_apply_eq_fderiv_single {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (s : Fin d) :
    gradient f x s = fderiv ℝ f x (EuclideanSpace.single s 1) := by
  have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) s 1 (gradient f x)
  rw [conj_trivial, one_mul, inner_gradient_left] at h
  exact h.symm

private lemma isWeakSolution_ofTestFunction_const {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsOpen Q) {A₁ : Matrix (Fin d) (Fin d) ℝ}
    {lam₁ Lam₁ : ℝ} (hell₁ : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₁) lam₁ Lam₁)
    (φ : 𝓓(⟨Q, hQ⟩, ℝ)) :
    let dφ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single s 1)
    let ψ_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      -∑ r : Fin d, ∑ s : Fin d, A₁ r s * fderiv ℝ (dφ s) x (EuclideanSpace.single r 1)
    ∃ hψ_lp : MemLp ψ_fun 2 (volume.restrict Q),
      Continuous ψ_fun ∧ HasCompactSupport ψ_fun ∧
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ A₁) 0 0 (hψ_lp.toLp ψ_fun)
        ⟨W1p.ofTestFunctionₗ volume ⟨Q, hQ⟩ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by
  intro dφ ψ_fun
  let a : Fin d → Fin d → ℝ := fun r s ↦ A₁ r s
  let K := tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hK_cpt : IsCompact K := φ.hasCompactSupport.isCompact
  have hdφ_smooth : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (dφ s) := fun s ↦
    (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hdφ_K : ∀ s, ∀ x ∉ K, dφ s x = 0 := fun s x hx ↦ by
    simp [dφ, (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
  have hdφ_cs : ∀ s, HasCompactSupport (dφ s) := fun s ↦ HasCompactSupport.intro hK_cpt (hdφ_K s)
  have hddφ_cont : ∀ r s, Continuous fun x ↦ fderiv ℝ (dφ s) x (EuclideanSpace.single r 1) :=
    fun r s ↦ ((hdφ_smooth s).continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ_cont : Continuous ψ_fun := by
    have hterm : ∀ r s, Continuous fun x ↦
        a r s * fderiv ℝ (dφ s) x (EuclideanSpace.single r 1) :=
      fun r s ↦ continuous_const.mul (hddφ_cont r s)
    change Continuous fun x ↦ -∑ r : Fin d, ∑ s : Fin d,
      a r s * fderiv ℝ (dφ s) x (EuclideanSpace.single r 1)
    fun_prop
  have hψ_cs : HasCompactSupport ψ_fun := HasCompactSupport.intro hK_cpt fun x hx ↦ by
    have h0 : ∀ r s, fderiv ℝ (dφ s) x (EuclideanSpace.single r 1) = 0 := fun r s ↦ by
      have hev : dφ s =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hx) fun y hy ↦ hdφ_K s y hy
      simp [hev.fderiv_eq]
    simp [ψ_fun, h0]
  have hψ_lp : MemLp ψ_fun 2 (volume.restrict Q) :=
    (hψ_cont.memLp_of_hasCompactSupport hψ_cs).restrict Q
  refine ⟨hψ_lp, hψ_cont, hψ_cs, ?_⟩
  let u₁ : W1p0 volume ⟨Q, hQ⟩ 2 :=
    ⟨W1p.ofTestFunctionₗ volume ⟨Q, hQ⟩ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction
    (memLp_energyIntegrand_const_elliptic hQ hell₁)]
  intro θ
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  let dθ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
    fderiv ℝ (θ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single r 1)
  have hdθ_cont : ∀ r, Continuous (dθ r) := fun r ↦
    (θ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hae : ∀ᵐ x ∂volume.restrict Q, TauCeti.PDE.matrixBilinearForm A₁
      (W1p.gradient (W1p.ofTestFunctionₗ volume ⟨Q, hQ⟩ 2 θ) x)
      (W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2) x) =
      ∑ r : Fin d, ∑ s : Fin d, a r s * (dφ s x * dθ r x) := by
    filter_upwards [(gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⟨Q, hQ⟩) 2 φ),
      (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⟨Q, hQ⟩) 2 θ)] with x hxφ hxθ
    rw [show W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2) = gradientTestFunctionLp 2 φ from
      W1p.gradient_ofTestFunctionₗ φ, W1p.gradient_ofTestFunctionₗ θ, hxφ, hxθ]
    simp only [TauCeti.PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, a]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [gradient_apply_eq_fderiv_single s, gradient_apply_eq_fderiv_single r]; dsimp [dφ, dθ]; ring
  have hint_pair : ∀ r s, Integrable (fun x ↦ dφ s x * dθ r x) volume := fun r s ↦
    ((hdφ_smooth s).continuous.mul (hdθ_cont r)).integrable_of_hasCompactSupport
      ((hdφ_cs s).mul_right)
  have hint_dd : ∀ r s, Integrable
      (fun x ↦ fderiv ℝ (dφ s) x (EuclideanSpace.single r 1) * θ x) volume := fun r s ↦
    ((hddφ_cont r s).mul θ.continuous).integrable_of_hasCompactSupport θ.hasCompactSupport.mul_left
  have hibp : ∀ r s, ∫ x, dφ s x * dθ r x =
      -∫ x, fderiv ℝ (dφ s) x (EuclideanSpace.single r 1) * θ x := fun r s ↦
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint_dd r s) (hint_pair r s)
      (((hdφ_smooth s).continuous.mul θ.continuous).integrable_of_hasCompactSupport
        ((hdφ_cs s).mul_right))
      (fun x _ ↦ ((hdφ_smooth s).differentiable (by simp)).differentiableAt)
      (fun x _ ↦ (θ.contDiff.differentiable (by simp)).differentiableAt)
  change ∫ x in Q, _ = ∫ x in Q, hψ_lp.toLp ψ_fun x * θ x
  rw [integral_congr_ae hae,
    integral_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun s _ ↦
      (hint_pair r s).integrableOn.const_mul (a r s)]
  calc ∑ r : Fin d, ∫ x in Q, ∑ s : Fin d, a r s * (dφ s x * dθ r x)
      = ∑ r : Fin d, ∑ s : Fin d, a r s * ∫ x, dφ s x * dθ r x :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [integral_finsetSum Finset.univ fun s _ ↦
            (hint_pair r s).integrableOn.const_mul (a r s)]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [integral_const_mul, ← integral_indicator hQ.measurableSet]
          congr 2; ext x
          by_cases hxQ : x ∈ Q
          · simp [Set.indicator_of_mem hxQ]
          · simp [Set.indicator_of_notMem hxQ, dθ,
              (notMem_tsupport_iff_eventuallyEq.mp fun hc ↦ hxQ (θ.tsupport_subset hc)).fderiv_eq]
    _ = ∫ x, ψ_fun x * θ x := by
        simp_rw [hibp, mul_neg, Finset.sum_neg_distrib]
        have hsum : ∫ x, ψ_fun x * θ x = -∑ r : Fin d, ∑ s : Fin d,
            a r s * ∫ x, fderiv ℝ (dφ s) x (EuclideanSpace.single r 1) * θ x := by
          change ∫ x, (-∑ r : Fin d, ∑ s : Fin d,
            a r s * fderiv ℝ (dφ s) x (EuclideanSpace.single r 1)) * θ x = _
          simp only [neg_mul, integral_neg, Finset.sum_mul, mul_assoc]
          congr 1
          rw [integral_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun s _ ↦
            (hint_dd r s).const_mul (a r s)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun s _ ↦ (hint_dd r s).const_mul (a r s)]
          exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
        exact hsum.symm
    _ = ∫ x in Q, ψ_fun x * θ x := by
        rw [← integral_indicator hQ.measurableSet]
        congr 1; ext x
        by_cases hxQ : x ∈ Q <;> [simp [hxQ]; simp [hxQ, θ.zero_on_compl hxQ]]
    _ = ∫ x in Q, hψ_lp.toLp ψ_fun x * θ x :=
        integral_congr_ae (hψ_lp.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])

/-- **Uniqueness of constant uniformly elliptic $H$-limits**: on any nonempty open domain
$Q \subseteq B(0, R) \subseteq \mathbb{R}^d$, if a uniformly $W^{1,2}_0(Q_\varepsilon)$-coercive
discrete family $A_{\mathrm{fam}}$ discretely $H$-converges on $Q$ to two constant uniformly
elliptic matrices $A_1$ and $A_2$, then $A_1 = A_2$. -/
theorem DiscreteHConvergesOn.eq_of_const {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} {hQ : IsOpen Q} {Λ : Finset (Fin d → ℤ)}
    {A_fam : ℝ → (Fin d → ℤ) → Matrix Λ Λ ℝ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : DiscreteHConvergesOn Q hQ Λ A_fam (fun _ ↦ A₁))
    (h₂ : DiscreteHConvergesOn Q hQ Λ A_fam (fun _ ↦ A₂))
    {R : ℝ} (hR : 0 < R) (hQ_ball : Q ⊆ Metric.ball 0 R) (hne : Q.Nonempty)
    (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ)
    {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hcoerc : ∀ ⦃ε : ℝ⦄ (hε : 0 < ε), ε ≤ 1 → ∀ v : (Fin d → ℤ) → ℝ,
      IsSupportedOnGrid Q ε v →
      c₂ * discreteH10NormSq Q Λ (Metric.isBounded_ball.subset hQ_ball) ε hε v ≤
        ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ (Metric.isBounded_ball.subset hQ_ball) hε,
          ∑ i : Λ, ∑ j : Λ, A_fam ε k i j * latticeDiffOp ε j.1 v k * latticeDiffOp ε i.1 v k)
    {lam₁ Lam₁ lam₂ Lam₂ : ℝ}
    (hell₁ : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₁) lam₁ Lam₁)
    (hell₂ : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₂) lam₂ Lam₂) :
    A₁ = A₂ := by
  classical
  let hQbdd : Bornology.IsBounded Q := Metric.isBounded_ball.subset hQ_ball
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r₀, hr₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hQ x₀ hx₀
  let ρ : ℝ := r₀ / 3
  have hρ_pos : 0 < ρ := by positivity
  have hcb_sub : Metric.closedBall x₀ (2 * ρ) ⊆ Q :=
    (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hball_sub
  let χ : ContDiffBump x₀ := ⟨ρ, 2 * ρ, hρ_pos, by linarith⟩
  ext r₀_idx s₀_idx
  let L_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x s₀_idx - x₀ s₀_idx
  let φ_raw : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ x * L_fun x
  have hφ_tsupp : tsupport φ_raw ⊆ Metric.closedBall x₀ (2 * ρ) :=
    tsupport_mul_subset_left.trans χ.tsupport_eq.subset
  let φ : 𝓓(⟨Q, hQ⟩, ℝ) := ⟨φ_raw, χ.contDiff.mul
    (((EuclideanSpace.proj s₀_idx : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).sub contDiff_const),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (2 * ρ))
      ((subset_tsupport _).trans hφ_tsupp), hφ_tsupp.trans hcb_sub⟩
  let u₁ : W1p0 volume ⟨Q, hQ⟩ 2 :=
    ⟨W1p.ofTestFunctionₗ volume ⟨Q, hQ⟩ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  obtain ⟨hψ_lp, hψ_cont, hψ_cs, hu₁_sol⟩ := isWeakSolution_ofTestFunction_const hQ hell₁ φ
  let f := hψ_lp.toLp _
  obtain ⟨u₂, hu₂_sol, -⟩ := existsUnique_dirichlet_const_of_subset_ball hQ hQ_ball hell₂ f
  let f_fam : ℝ → (Fin d → ℤ) → ℝ := fun ε k ↦ -∑ r : Fin d, ∑ s : Fin d, A₁ r s * fderiv ℝ
    (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single s 1))
    (gridPoint ε k) (EuclideanSpace.single r 1)
  have hf_conv := tendsto_eLpNorm_meshExtend_gridPoint hQbdd hψ_cont hψ_cs hψ_lp.coeFn_toLp
  have hex_u : ∀ ε : ℝ, ∃ u : (Fin d → ℤ) → ℝ, 0 < ε → ε ≤ 1 → IsSupportedOnGrid Q ε u ∧
      ∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ (A_fam ε) u k = f_fam ε k := fun ε ↦ by
    by_cases hε : 0 < ε ∧ ε ≤ 1
    · obtain ⟨_, _, hsol⟩ := existsUnique_discreteDirichlet hR hQ_ball hQbdd hΛ_symm hΛ_basis
        hε.1 hε.2 hc₂ (hcoerc hε.1 hε.2)
      exact ⟨(hsol (f_fam ε)).1.choose, fun _ _ ↦ (hsol (f_fam ε)).1.choose_spec.1⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hε⟩
  choose u_fam hu_fam using hex_u
  have hu_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q ε (u_fam ε) ∧
      ∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ (A_fam ε) (u_fam ε) k = f_fam ε k := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε; exact hu_fam ε hε.1 hε.2
  have hc₁ := h₁ f f_fam hf_conv u_fam hu_ev u₁ hu₁_sol
  have hc₂_lim := h₂ f f_fam hf_conv u_fam hu_ev u₂ hu₂_sol
  have hgrad_vec_ae : W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2) =ᵐ[volume.restrict Q]
      W1p.gradient (u₂ : W1p volume ⟨Q, hQ⟩ 2) :=
    (ae_all_iff.mpr fun r : Fin d ↦ ae_eq_of_forall_setIntegral_mul_eq
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp (W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2)))
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp (W1p.gradient (u₂ : W1p volume ⟨Q, hQ⟩ 2)))
      fun g hg ↦ tendsto_nhds_unique (hc₁.2.1 r g hg) (hc₂_lim.2.1 r g hg)).mono
      fun _ hx ↦ by ext r; exact hx r
  have hflux_ae : (fun x ↦ (A₁ *ᵥ W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2) x) r₀_idx)
      =ᵐ[volume.restrict Q]
      (fun x ↦ (A₂ *ᵥ W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2) x) r₀_idx) := by
    have hmem_m : ∀ M : Matrix (Fin d) (Fin d) ℝ,
        MemLp (fun x ↦ (M *ᵥ W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2) x) r₀_idx) 2
          (volume.restrict Q) := fun M ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact memLp_finset_sum_two Finset.univ fun s _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp
          (W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2))).const_mul (M r₀_idx s)
    refine ae_eq_of_forall_setIntegral_mul_eq (hmem_m A₁) (hmem_m A₂) fun g hg ↦ ?_
    exact (tendsto_nhds_unique (hc₁.2.2 r₀_idx g hg) (hc₂_lim.2.2 r₀_idx g hg)).trans
      (integral_congr_ae (hgrad_vec_ae.mono fun x hx ↦ by dsimp only; rw [← hx]))
  have hgrad_on_ball : ∀ x ∈ Metric.ball x₀ ρ,
      gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = EuclideanSpace.single s₀_idx 1 :=
    fun x hx ↦ by
      have hev : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] L_fun :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦ by
          change χ y * L_fun y = L_fun y
          simp [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
      ext s; rw [gradient_apply_eq_fderiv_single s, hev.fderiv_eq,
        show fderiv ℝ L_fun x = (EuclideanSpace.proj (𝕜 := ℝ) s₀_idx :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) from
          ((EuclideanSpace.proj (𝕜 := ℝ) s₀_idx).hasFDerivAt.sub_const (x₀ s₀_idx)).fderiv]
      simp [EuclideanSpace.single, eq_comm]
  have hball_Q : Metric.ball x₀ ρ ⊆ Q :=
    Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans
      hcb_sub)
  have hgrad_u₁_ae : (W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict Q]
      gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [show W1p.gradient (u₁ : W1p volume ⟨Q, hQ⟩ 2) = gradientTestFunctionLp 2 φ from
      W1p.gradient_ofTestFunctionₗ φ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⟨Q, hQ⟩) 2 φ
  have : NeZero (volume.restrict (Metric.ball x₀ ρ)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]
        exact (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hρ_pos⟩).ne'⟩
  obtain ⟨x₁, ⟨hf_eq, hg_eq⟩, hx₁_ball⟩ := ((ae_restrict_of_ae_restrict_of_subset hball_Q
    (hflux_ae.and hgrad_u₁_ae)).and (ae_restrict_mem Metric.isOpen_ball.measurableSet)).exists
  dsimp only at hf_eq
  rw [hg_eq, hgrad_on_ball x₁ hx₁_ball] at hf_eq
  simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single] using hf_eq

end HConvergence

end
end EllipticHomogenization
