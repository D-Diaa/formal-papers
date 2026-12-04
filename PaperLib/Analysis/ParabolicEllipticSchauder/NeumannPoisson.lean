module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauder

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Holder.Inclusion

/-!
# Unscreened Neumann Poisson Solvability, Compatibility, Uniqueness, and Multi-Component Gluing

Classical solvability, compatibility, uniqueness, and multi-component gluing for the unscreened
($\lambda = 0$) homogeneous Neumann Poisson problem $-\Delta u = f$ in $\Omega$,
$\langle \nabla u, \nu \rangle = 0$ on $\partial\Omega$, on smooth $C^{2,\theta}$ bounded
Euclidean domains (`IsSmoothNeumannDomain`):

1. **standard Lean axioms Lipschitz-to-Hölder embedding**
   (`MemSpatialHolder.of_lipschitzOnWith`,
   `spatialHolderNorm_le_of_lipschitzOnWith`).
2. **Classical unscreened Neumann Poisson problem, compatibility, connected uniqueness, and
   witnesses** (`IsClassicalNeumannPoissonSolution`,
   `integral_eq_zero_of_isClassicalNeumannPoissonSolution`,
   `exists_const_eqOn_of_isClassicalNeumannPoissonSolution`, unit-ball quartic witness, and
   zero-mean sharpness refutation).
3. **Under standard Lean axioms, multi-component smooth cutoff gluing**
   (`exists_contDiff_glued_of_pairwise_disjoint_closure`).
4. **Under standard Lean axioms, uniform Lipschitz bound on smooth Neumann domains**
   (`IsSmoothNeumannDomain.exists_lipschitz_const_of_contDiff`).
5. **Unscreened Neumann Poisson existence via the Fredholm alternative**
   (`neumannPoisson_exists_c2Holder`, `neumannPoisson_exists_of_lipschitzOnWith`,
   `neumannPoisson_exists_multiComponent`,
   `neumannPoisson_exists_multiComponent_of_lipschitzOnWith`): `@[megatheorem_corollary]`
   derivations from `screenedElliptic_neumann_schauder` via the compact $\lambda = 1$ resolvent on
   `TauCeti.HolderSpace (θ / 2) (closure Ω) ℝ` and $C^{2,\theta/2} \to C^{2,\theta}$ bootstrap.

## Main declarations

* `TauCeti.PDE.spatialHolderNorm_le_of_lipschitzOnWith`,
  `TauCeti.PDE.MemSpatialHolder.of_lipschitzOnWith`.
* `TauCeti.PDE.IsClassicalNeumannPoissonSolution`,
  `TauCeti.PDE.isClassicalNeumannPoissonSolution_def`,
  `TauCeti.PDE.isClassicalNeumannPoissonSolution_iff`,
  `TauCeti.PDE.IsClassicalNeumannPoissonSolution.{add,sub,smul,const,add_const}`.
* `TauCeti.PDE.IsSmoothNeumannDomain.integral_eq_zero_of_isClassicalNeumannPoissonSolution`,
  `TauCeti.PDE.IsSmoothNeumannDomain.exists_const_eqOn_of_isClassicalNeumannPoissonSolution`.
* `TauCeti.PDE.isClassicalNeumannPoissonSolution_radialQuarticProfile`,
  `TauCeti.PDE.exists_nonconst_isClassicalNeumannPoissonSolution_unitBall`,
  `TauCeti.PDE.not_exists_isClassicalNeumannPoissonSolution_of_integral_ne_zero`.
* `TauCeti.PDE.exists_contDiff_glued_of_pairwise_disjoint_closure`,
  `TauCeti.PDE.IsSmoothNeumannDomain.exists_lipschitz_const_of_contDiff`.
* `TauCeti.PDE.neumannPoisson_exists_c2Holder`,
  `TauCeti.PDE.neumannPoisson_exists_of_lipschitzOnWith`,
  `TauCeti.PDE.neumannPoisson_exists_multiComponent`,
  `TauCeti.PDE.neumannPoisson_exists_multiComponent_of_lipschitzOnWith`.
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

namespace TauCeti.PDE
variable {n : ℕ}

/-! ### Section 1: Lipschitz-to-Hölder Embedding on Bounded Sets -/

private lemma spatialHolderENorm_le_of_lipschitzOnWith {θ : ℝ} {K : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hθ1 : θ < 1) (hΩ : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzOnWith K f (closure Ω)) :
    spatialHolderENorm θ Ω f ≤
      spatialC0ENorm Ω f + ENNReal.ofReal ((K : ℝ) * Metric.diam (closure Ω) ^ (1 - θ)) := by
  rw [spatialHolderENorm_apply]
  refine add_le_add le_rfl (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
  have hxy : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hy.2)
  have hpow : 0 < ‖x - y‖ ^ θ := Real.rpow_pos_of_pos hxy θ; rw [div_le_iff₀ hpow]
  have hlip : |f x - f y| ≤ (K : ℝ) * ‖x - y‖ := by
    have h := hf.dist_le_mul x hx y hy.1; rwa [Real.dist_eq, dist_eq_norm] at h
  have hdiam : ‖x - y‖ ≤ Metric.diam (closure Ω) := by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hΩ.closure hx hy.1
  have hrpow := Real.rpow_le_rpow hxy.le hdiam (by linarith : 0 ≤ 1 - θ)
  have hsplit : ‖x - y‖ = ‖x - y‖ ^ (1 - θ) * ‖x - y‖ ^ θ := by
    rw [← Real.rpow_add hxy, sub_add_cancel, Real.rpow_one]
  exact (hsplit ▸ hlip).trans <| (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hrpow hpow.le) K.coe_nonneg).trans_eq (by ring)

private lemma spatialC0ENorm_lt_top_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure Ω)) : spatialC0ENorm Ω f < ⊤ := by
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf; rw [spatialC0ENorm_apply]
  exact lt_of_le_of_lt (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (by
    simpa only [Real.norm_eq_abs] using hM x hx)) (ENNReal.ofReal_lt_top (r := M))

/-- Every Lipschitz function on $\overline{\Omega}$ for bounded $\Omega \subseteq \mathbb{R}^n$
belongs to $C^\theta(\overline{\Omega})$ for all $\theta \in (0, 1)$. -/
theorem MemSpatialHolder.of_lipschitzOnWith {θ : ℝ} {K : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hΩ : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LipschitzOnWith K f (closure Ω)) : MemSpatialHolder θ Ω f :=
  memSpatialHolder_iff.mpr ⟨hθ0, hθ1, hf.continuousOn,
    (spatialHolderENorm_le_of_lipschitzOnWith hθ1 hΩ hf).trans_lt (ENNReal.add_lt_top.mpr
      ⟨spatialC0ENorm_lt_top_of_continuousOn hΩ hf.continuousOn, ENNReal.ofReal_lt_top⟩)⟩

/-- Quantitative Lipschitz-to-Hölder norm estimate on bounded sets: if $f$ is $K$-Lipschitz on
$\overline{\Omega}$ and $\theta < 1$, then
$\|f\|_{C^\theta(\overline{\Omega})} \le \|f\|_{C^0(\overline{\Omega})} +
K \, \mathrm{diam}(\overline{\Omega})^{1 - \theta}$. -/
theorem spatialHolderNorm_le_of_lipschitzOnWith {θ : ℝ} {K : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hθ1 : θ < 1) (hΩ : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzOnWith K f (closure Ω)) :
    spatialHolderNorm θ Ω f ≤
      spatialC0Norm Ω f + (K : ℝ) * Metric.diam (closure Ω) ^ (1 - θ) := by
  have hc0 := spatialC0ENorm_lt_top_of_continuousOn hΩ hf.continuousOn
  have hnn : 0 ≤ (K : ℝ) * Metric.diam (closure Ω) ^ (1 - θ) :=
    mul_nonneg K.coe_nonneg (Real.rpow_nonneg Metric.diam_nonneg _)
  rw [spatialHolderNorm_apply, spatialC0Norm_apply]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc0.ne, ENNReal.ofReal_ne_top⟩)
    (spatialHolderENorm_le_of_lipschitzOnWith hθ1 hΩ hf)).trans_eq
    (by rw [ENNReal.toReal_add hc0.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnn])

private lemma memSpatialHolder_add {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemSpatialHolder θ Ω f) (hg : MemSpatialHolder θ Ω g) :
    MemSpatialHolder θ Ω (fun x ↦ f x + g x) := by
  obtain ⟨hθ0, hθ1, hcf, _⟩ := memSpatialHolder_iff.mp hf
  obtain ⟨_, _, hcg, _⟩ := memSpatialHolder_iff.mp hg
  set M := spatialHolderNorm θ Ω f + spatialHolderNorm θ Ω g
  rw [memSpatialHolder_iff, spatialHolderENorm_apply]
  refine ⟨hθ0, hθ1, hcf.add hcg, ENNReal.add_lt_top.mpr ⟨by
    rw [spatialC0ENorm_apply]
    exact lt_of_le_of_lt (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal <| (abs_add_le _ _).trans
      (add_le_add (abs_le_spatialHolderNorm hf hx) (abs_le_spatialHolderNorm hg hx)))
      (ENNReal.ofReal_lt_top (r := M)), ?_⟩⟩
  refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
    (ENNReal.ofReal_lt_top (r := M))
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hy.2)) θ)]
  have htri : |(f x + g x) - (f y + g y)| ≤ |f x - f y| + |g x - g y| := by
    rw [show (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) by ring]; exact abs_add_le _ _
  linarith [abs_sub_le_spatialHolderNorm hf hx hy.1, abs_sub_le_spatialHolderNorm hg hx hy.1]

/-! ### Section 2: Classical Unscreened Neumann Poisson Problem, Compatibility, and Uniqueness -/

/-- Classical solution predicate for the unscreened ($\lambda = 0$) homogeneous Neumann Poisson
problem $-\Delta u = f$ in $\Omega$, $\langle \nabla u, \nu \rangle = 0$ on $\partial\Omega$. -/
def IsClassicalNeumannPoissonSolution (D : GaussGreenBundle n)
    (f u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsClassicalScreenedNeumannSolution D 0 f u

/-- Definitional unfolding of `IsClassicalNeumannPoissonSolution`. -/
theorem isClassicalNeumannPoissonSolution_def (D : GaussGreenBundle n)
    (f u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalNeumannPoissonSolution D f u = IsClassicalScreenedNeumannSolution D 0 f u := by rfl

/-- Characterization of `IsClassicalNeumannPoissonSolution D f u`. -/
@[simp, grind =] theorem isClassicalNeumannPoissonSolution_iff {D : GaussGreenBundle n}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsClassicalNeumannPoissonSolution D f u ↔ ContDiff ℝ 2 u ∧
      (∀ x ∈ D.interiorSet, -Δ u x = f x) ∧
      (∀ x ∈ D.boundarySet, ⟪gradient u x, D.outwardNormal x⟫_ℝ = 0) := by
  rw [isClassicalNeumannPoissonSolution_def, isClassicalScreenedNeumannSolution_iff]
  simp only [zero_mul, add_zero]

/-- Additivity of classical Neumann Poisson solutions. -/
theorem IsClassicalNeumannPoissonSolution.add {D : GaussGreenBundle n}
    {f₁ f₂ u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsClassicalNeumannPoissonSolution D f₁ u₁)
    (h₂ : IsClassicalNeumannPoissonSolution D f₂ u₂) :
    IsClassicalNeumannPoissonSolution D (fun x ↦ f₁ x + f₂ x) (fun x ↦ u₁ x + u₂ x) :=
  IsClassicalScreenedNeumannSolution.add h₁ h₂

/-- Difference of classical Neumann Poisson solutions. -/
theorem IsClassicalNeumannPoissonSolution.sub {D : GaussGreenBundle n}
    {f₁ f₂ u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsClassicalNeumannPoissonSolution D f₁ u₁)
    (h₂ : IsClassicalNeumannPoissonSolution D f₂ u₂) :
    IsClassicalNeumannPoissonSolution D (fun x ↦ f₁ x - f₂ x) (fun x ↦ u₁ x - u₂ x) :=
  IsClassicalScreenedNeumannSolution.sub h₁ h₂

/-- Scalar homogeneity of classical Neumann Poisson solutions. -/
theorem IsClassicalNeumannPoissonSolution.smul {D : GaussGreenBundle n}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (κ : ℝ) (h : IsClassicalNeumannPoissonSolution D f u) :
    IsClassicalNeumannPoissonSolution D (fun x ↦ κ * f x) (fun x ↦ κ * u x) :=
  IsClassicalScreenedNeumannSolution.smul κ h

/-- Every constant function is a classical Neumann Poisson solution for zero forcing. -/
theorem IsClassicalNeumannPoissonSolution.const (D : GaussGreenBundle n) (c : ℝ) :
    IsClassicalNeumannPoissonSolution D (fun _ ↦ 0) (fun _ ↦ c) :=
  isClassicalScreenedNeumannSolution_zero_const D c

/-- Adding any real constant preserves classical Neumann Poisson solutions for the same source. -/
theorem IsClassicalNeumannPoissonSolution.add_const {D : GaussGreenBundle n}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsClassicalNeumannPoissonSolution D f u) (c : ℝ) :
    IsClassicalNeumannPoissonSolution D f (fun x ↦ u x + c) := by
  have hadd := h.add (IsClassicalNeumannPoissonSolution.const D c)
  rwa [show (fun x ↦ f x + 0) = f from funext fun _ ↦ add_zero _] at hadd

/-- **Zero-mean compatibility necessity (under standard Lean axioms)**: every classical Neumann
Poisson solution
on a smooth $C^{2,\theta}$ Neumann domain satisfies $\int_\Omega f(x)\,dx = 0$. -/
theorem IsSmoothNeumannDomain.integral_eq_zero_of_isClassicalNeumannPoissonSolution {θ : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalNeumannPoissonSolution D f u) :
    ∫ x in D.interiorSet, f x = 0 := by
  obtain ⟨hu2, hpde, hbc⟩ := isClassicalNeumannPoissonSolution_iff.mp hu
  have hgg := (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.2
    (gradient u) (contDiff_gradient (k := 1) hu2)
  have hbnd : ∫ x in frontier D.interiorSet,
      ⟪gradient u x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hD.boundarySet_eq]; exact setIntegral_eq_zero_of_forall_eq_zero hbc
  have hf_eq : ∫ x in D.interiorSet, f x = ∫ x in D.interiorSet, -fderivDivergence (gradient u) x :=
    setIntegral_congr_fun hD.isOpen.measurableSet fun x hx ↦ by
      rw [fderivDivergence_gradient_eq_laplacian hu2 x, hpde x hx]
  rw [hf_eq, integral_neg, hgg.2.2.trans hbnd, neg_zero]

/-- **Connected uniqueness up to an additive constant (under standard Lean axioms)**: on a
connected smooth
$C^{2,\theta}$ Neumann domain, any two classical Neumann Poisson solutions for the same source
differ by a constant on $\overline{\Omega}$. -/
theorem IsSmoothNeumannDomain.exists_const_eqOn_of_isClassicalNeumannPoissonSolution {θ : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    (hconn : IsConnected D.interiorSet) {f u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsClassicalNeumannPoissonSolution D f u₁)
    (h₂ : IsClassicalNeumannPoissonSolution D f u₂) :
    ∃ c : ℝ, EqOn (fun x ↦ u₁ x - u₂ x) (fun _ ↦ c) (closure D.interiorSet) := by
  let w := fun x ↦ u₁ x - u₂ x
  have hw : IsClassicalNeumannPoissonSolution D (fun _ ↦ 0) w := by
    have hsub := h₁.sub h₂
    rwa [show (fun x ↦ f x - f x) = fun _ ↦ 0 from funext fun _ ↦ sub_self _] at hsub
  have hw2 : ContDiff ℝ 2 w := (isClassicalNeumannPoissonSolution_iff.mp hw).1
  have henergy : ∫ x in D.interiorSet, ‖gradient w x‖ ^ 2 = 0 := by
    have h := hD.integral_grad_sq_add_screened_eq hw; rw [hD.interiorMeasure_eq] at h
    simpa only [zero_mul, add_zero, mul_zero, integral_zero] using h
  have hcont_g := (contDiff_gradient (k := 1) hw2).continuous.norm
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (((hcont_g.pow 2).continuousOn.integrableOn_compact hD.isBounded.isCompact_closure).mono_set
      subset_closure).integrable).mp henergy
  have hgrad0 : ∀ x ∈ D.interiorSet, gradient w x = 0 := fun x hx ↦ by
    by_contra hne
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp <| Filter.inter_mem
      (hD.isOpen.mem_nhds hx)
      (hcont_g.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (norm_ne_zero_iff.mpr hne)))
    have hzero : volume (D.interiorSet ∩ {y | ‖gradient w y‖ ^ 2 ≠ 0}) = 0 := by
      have h1 : (volume.restrict D.interiorSet) {y | ‖gradient w y‖ ^ 2 ≠ 0} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae0
      rwa [Measure.restrict_apply' hD.isOpen.measurableSet, Set.inter_comm] at h1
    have hsub : U ⊆ D.interiorSet ∩ {y | ‖gradient w y‖ ^ 2 ≠ 0} :=
      fun y hy ↦ ⟨(hU_sub hy).1, pow_ne_zero 2 (hU_sub hy).2⟩
    exact (hU_open.measure_pos volume ⟨x, hxU⟩).ne' (measure_mono_null hsub hzero)
  have hfderiv0 : EqOn (fderiv ℝ w) 0 D.interiorSet := fun x hx ↦ by
    ext v; have hv : ⟪gradient w x, v⟫_ℝ = fderiv ℝ w x v := by simp [inner_gradient_left]
    rw [← hv, hgrad0 x hx, inner_zero_left]; rfl
  obtain ⟨c, hc⟩ := hD.isOpen.exists_is_const_of_fderiv_eq_zero hconn.isPreconnected
    (hw2.differentiable (by norm_num)).differentiableOn hfderiv0
  exact ⟨c, EqOn.of_subset_closure hc hw2.continuous.continuousOn continuousOn_const
    subset_closure Subset.rfl⟩

/-- Under standard Lean axioms, positive witness on `unitBallNeumannDomain`:
`radialQuarticProfile` solves the
unscreened Neumann Poisson problem with source $f(x) = 4n - (4n + 8)\|x\|^2$. -/
theorem isClassicalNeumannPoissonSolution_radialQuarticProfile (n : ℕ) :
    IsClassicalNeumannPoissonSolution (unitBallNeumannDomain n)
      (fun x ↦ 4 * (n : ℝ) - (4 * (n : ℝ) + 8) * ‖x‖ ^ 2) radialQuarticProfile := by
  have h := isClassicalScreenedNeumannSolution_radialQuarticProfile n 0
  rwa [show (fun x : EuclideanSpace ℝ (Fin n) ↦
      -((4 * (n : ℝ) + 8) * ‖x‖ ^ 2 - 4 * (n : ℝ)) + 0 * (1 - ‖x‖ ^ 2) ^ 2) =
      fun x ↦ 4 * (n : ℝ) - (4 * (n : ℝ) + 8) * ‖x‖ ^ 2 from funext fun _ ↦ by ring] at h

/-- Under standard Lean axioms, unit-ball witness: for $n \ge 2$ and $\theta \in (0, 1)$,
`radialQuarticProfile` is
non-constant, lies in $C^{2,\theta}(\overline{B(0, 1)})$, and solves the unscreened Neumann
Poisson problem with zero-mean forcing $f(x) = 4n - (4n + 8)\|x\|^2$. -/
theorem exists_nonconst_isClassicalNeumannPoissonSolution_unitBall {n : ℕ} {θ : ℝ}
    (hn : 2 ≤ n) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ 4 * (n : ℝ) - (4 * (n : ℝ) + 8) * ‖x‖ ^ 2
    (∀ c : ℝ, radialQuarticProfile (n := n) ≠ fun _ ↦ c) ∧
      MemSpatialC2Holder θ (unitBallNeumannDomain n).interiorSet radialQuarticProfile ∧
      IsClassicalNeumannPoissonSolution (unitBallNeumannDomain n) f radialQuarticProfile ∧
      ∫ x in (unitBallNeumannDomain n).interiorSet, f x = 0 := by
  intro f; have hsol := isClassicalNeumannPoissonSolution_radialQuarticProfile n
  exact ⟨fun c ↦ radialQuarticProfile_ne_const (by omega) c,
    memSpatialC2Holder_radialQuarticProfile n hθ0 hθ1, hsol,
    (isSmoothNeumannDomain_unitBallNeumannDomain hn hθ0
      hθ1).integral_eq_zero_of_isClassicalNeumannPoissonSolution hsol⟩

/-- **Sharpness of zero-mean compatibility (under standard Lean axioms)**: on any smooth
$C^{2,\theta}$ Neumann
domain, if $\int_\Omega f \ne 0$, no classical Neumann Poisson solution exists. -/
theorem not_exists_isClassicalNeumannPoissonSolution_of_integral_ne_zero {θ : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∫ x in D.interiorSet, f x ≠ 0) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsClassicalNeumannPoissonSolution D f u :=
  fun ⟨_, hu⟩ ↦ hf (hD.integral_eq_zero_of_isClassicalNeumannPoissonSolution hu)

/-! ### Section 3: Multi-Component Smooth Cutoff Gluing -/

/-- **Finite multi-component smooth cutoff gluing (under standard Lean axioms)**: given finitely
many bounded sets
$U_i \subseteq \mathbb{R}^n$ with pairwise disjoint closures and $C^k$ functions $u_i$, there
exists a global $C^k$ function agreeing with $u_i$ near $\overline{U_i}$ for every $i$. -/
theorem exists_contDiff_glued_of_pairwise_disjoint_closure {ι : Type*} [Finite ι]
    {U : ι → Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : ∀ i, Bornology.IsBounded (U i))
    (hdisj : Pairwise fun i j ↦ Disjoint (closure (U i)) (closure (U j)))
    {k : ℕ∞} {u : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ i, ContDiff ℝ (k : WithTop ℕ∞) (u i)) :
    ∃ U_glued : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (k : WithTop ℕ∞) U_glued ∧ ∀ i, U_glued =ᶠ[𝓝ˢ (closure (U i))] u i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hcut : ∀ i : ι, ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ ∧
      closure (U i) ⊆ interior (ψ ⁻¹' {1}) ∧
        tsupport ψ ⊆ (⋃ (j : ι) (_ : j ≠ i), closure (U j))ᶜ := fun i ↦ by
    have hcl : IsClosed (⋃ (j : ι) (_ : j ≠ i), closure (U j)) :=
      (Set.toFinite {j : ι | j ≠ i}).isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hsub : closure (U i) ⊆ (⋃ (j : ι) (_ : j ≠ i), closure (U j))ᶜ := fun x hx hm ↦
      let ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hm; (hdisj hji.symm).le_bot ⟨hx, hxj⟩
    obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_ts⟩ :=
      (hU_bdd i).isCompact_closure.exists_contDiff_cutoff hcl.isOpen_compl hsub
    exact ⟨ψ, hψ_cd, hψ_one, hψ_ts⟩
  choose ψ hψ_cd hψ_one hψ_ts using hcut
  refine ⟨fun x ↦ ∑ j : ι, ψ j x * u j x, ContDiff.sum fun j _ ↦
    ((hψ_cd j).of_le (WithTop.coe_le_coe.mpr le_top)).mul (hu j), fun i ↦ ?_⟩
  let V := interior (ψ i ⁻¹' {1}) ∩ ⋂ (j : ι) (_ : j ≠ i), (tsupport (ψ j))ᶜ
  have hV_open : IsOpen V := isOpen_interior.inter ((Set.toFinite {j : ι | j ≠ i}).isOpen_biInter
    fun j _ ↦ (isClosed_tsupport _).isOpen_compl)
  have hV_sub : closure (U i) ⊆ V := subset_inter (hψ_one i) (subset_iInter₂
    fun j hji _ hx hts ↦ (hψ_ts j hts) (mem_iUnion₂.mpr ⟨i, hji.symm, hx⟩))
  refine Filter.eventually_of_mem (hV_open.mem_nhdsSet.mpr hV_sub) fun x hx ↦ ?_; dsimp only
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [image_eq_zero_of_notMem_tsupport (mem_iInter₂.mp hx.2 j hji), zero_mul])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim), show ψ i x = 1 from interior_subset hx.1, one_mul]

private lemma gradient_eq_of_eventuallyEq {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hev : v₁ =ᶠ[𝓝 x] v₂) : gradient v₁ x = gradient v₂ x := by
  ext i; rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, hev.fderiv_eq]

private lemma fderiv_gradient_comp_eq_of_eventuallyEq {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hev : v₁ =ᶠ[𝓝 x] v₂) (j : Fin n) :
    fderiv ℝ (fun y ↦ gradient v₁ y j) x = fderiv ℝ (fun y ↦ gradient v₂ y j) x :=
  Filter.EventuallyEq.fderiv_eq (by
    filter_upwards [hev.eventuallyEq_nhds] with y hy
    exact congrArg (fun g ↦ g j) (gradient_eq_of_eventuallyEq hy))

private lemma laplacian_eq_of_eventuallyEq {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) {x : EuclideanSpace ℝ (Fin n)}
    (hev : v₁ =ᶠ[𝓝 x] v₂) : Δ v₁ x = Δ v₂ x := by
  rw [← fderivDivergence_gradient_eq_laplacian hv₁ x,
    ← fderivDivergence_gradient_eq_laplacian hv₂ x, fderivDivergence_apply, fderivDivergence_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_gradient_comp_eq_of_eventuallyEq hev j]

/-! ### Section 4: standard Lean axioms Uniform Lipschitz Estimate on Smooth Neumann Domains -/

private def splitJoinCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n - 1)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun pq ↦ @euclideanSplitJoin n pq.1 pq.2
      map_add' := fun a b ↦ by
        ext i; simp only [euclideanSplitJoin_apply, PiLp.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> rfl
      map_smul' := fun c a ↦ by
        ext i; simp only [euclideanSplitJoin_apply, PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
    2 fun pq ↦ by
      change ‖@euclideanSplitJoin n pq.1 pq.2‖ ≤ 2 * ‖pq‖
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Subsingleton.elim (@euclideanSplitJoin 0 pq.1 pq.2) 0]
      · have hsq := norm_sq_euclideanSplitJoin hn pq.1 pq.2
        have h1 : ‖pq.1‖ ≤ ‖pq‖ := le_max_left _ _; have h2 : |pq.2| ≤ ‖pq‖ := le_max_right _ _
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        have : ‖pq.1‖ ^ 2 ≤ ‖pq‖ ^ 2 := by nlinarith [norm_nonneg pq.1]
        have : pq.2 ^ 2 ≤ ‖pq‖ ^ 2 := by rw [← sq_abs pq.2]; nlinarith [abs_nonneg pq.2]
        nlinarith [sq_nonneg ‖pq‖]

private lemma norm_splitJoinCLM_le (hn : 0 < n) (p : EuclideanSpace ℝ (Fin (n - 1))) (q : ℝ) :
    ‖splitJoinCLM n (p, q)‖ ≤ ‖p‖ + |q| :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
    rw [show ‖splitJoinCLM n (p, q)‖ ^ 2 = ‖p‖ ^ 2 + q ^ 2 from norm_sq_euclideanSplitJoin hn p q,
      ← sq_abs q]; nlinarith [norm_nonneg p, abs_nonneg q])

private lemma fromCoord_mem_closure_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ}
    (hΩ_open : IsOpen Ω) {C : BoundaryGraphChart n} (hmatch : C.MatchesCylinder r₀ M Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ boundaryCylinder n r₀ M) :
    C.fromCoord y ∈ closure Ω ↔ C.profile (tangentialCoord y) ≤ verticalCoord y := by
  obtain ⟨hΩm, hfrm⟩ := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
  have hslice : ∀ {S : Set _} {P : EuclideanSpace ℝ (Fin n) → Prop},
      C.toCoord '' S ∩ boundaryCylinder n r₀ M = {w | w ∈ boundaryCylinder n r₀ M ∧ P w} →
      (C.fromCoord y ∈ S ↔ P y) := fun hEq ↦ by
    have hm := congrArg (y ∈ ·) hEq
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, eq_iff_iff] at hm
    exact ⟨fun h ↦ (hm.mp ⟨h, hy⟩).2, fun h ↦ (hm.mpr ⟨hy, h⟩).1⟩
  rw [closure_eq_interior_union_frontier, hΩ_open.interior_eq, mem_union, hslice hΩm, hslice hfrm,
    le_iff_lt_or_eq, eq_comm]

private lemma chartCurve_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ}
    (hn : 0 < n) (hr₀ : 0 < r₀) (hM : 0 < M) (hΩ_open : IsOpen Ω) {C : BoundaryGraphChart n}
    (h0 : C.profile 0 = 0) (hprof_lip : ∀ x y, |C.profile x - C.profile y| ≤ M * ‖x - y‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) {a b : EuclideanSpace ℝ (Fin n)}
    (ha_ball : a ∈ ball C.center r₀) (hb_ball : b ∈ ball C.center r₀)
    (ha_cl : a ∈ closure Ω) (hb_cl : b ∈ closure Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let ya := C.toCoord a; let yb := C.toCoord b
    let p := (1 - t) • tangentialCoord ya + t • tangentialCoord yb
    let q := C.profile p + (1 - t) * (verticalCoord ya - C.profile (tangentialCoord ya)) +
      t * (verticalCoord yb - C.profile (tangentialCoord yb))
    C.fromCoord (splitJoinCLM n (p, q)) ∈ closure Ω := by
  intro ya yb p q
  set ga := verticalCoord ya - C.profile (tangentialCoord ya)
  set gb := verticalCoord yb - C.profile (tangentialCoord yb)
  have hnorm_of : ∀ x ∈ ball C.center r₀, ‖C.toCoord x‖ < r₀ := fun x hx ↦ by
    rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map]; simpa [mem_ball, dist_eq_norm]
  have hgap : ∀ x ∈ ball C.center r₀, x ∈ closure Ω →
      0 ≤ verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) ∧
      verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) < (M + 1) * r₀ := by
    intro x hxb hxcl; have hxn := hnorm_of x hxb
    have hnn := sub_nonneg.mpr ((fromCoord_mem_closure_iff hΩ_open hmatch
      (C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxb)).mp (by rwa [C.fromCoord_toCoord]))
    have hv_le : |verticalCoord (C.toCoord x)| ≤ ‖C.toCoord x‖ := by
      simpa [verticalCoord_apply_of_pos hn] using
        PiLp.norm_apply_le (C.toCoord x) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hp_le : |C.profile (tangentialCoord (C.toCoord x))| ≤
        M * ‖tangentialCoord (C.toCoord x)‖ := by
      simpa [h0] using hprof_lip (tangentialCoord (C.toCoord x)) 0
    have hv_lt := hv_le.trans_lt hxn
    have hp_lt :=
      hp_le.trans_lt (mul_lt_mul_of_pos_left ((norm_tangentialCoord_le _).trans_lt hxn) hM)
    have h1 := le_abs_self (verticalCoord (C.toCoord x))
    have h2 := neg_le_abs (C.profile (tangentialCoord (C.toCoord x)))
    exact ⟨hnn, by linarith⟩
  obtain ⟨hha_nn, hha_lt⟩ := hgap a ha_ball ha_cl; obtain ⟨hhb_nn, hhb_lt⟩ := hgap b hb_ball hb_cl
  have hconv : ∀ {u₁ u₂ c : ℝ}, u₁ < c → u₂ < c → (1 - t) * u₁ + t * u₂ < c :=
    fun {u₁ u₂ c} h₁ h₂ ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [h₁]
      · linarith [add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr ht.2))
          (mul_lt_mul_of_pos_left h₂ ht0)]
  have hp_norm : ‖p‖ < r₀ := ((norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1])).trans_lt
    (hconv ((norm_tangentialCoord_le _).trans_lt (hnorm_of a ha_ball))
      ((norm_tangentialCoord_le _).trans_lt (hnorm_of b hb_ball)))
  have hgap_nn : 0 ≤ (1 - t) * ga + t * gb :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hha_nn) (mul_nonneg ht.1 hhb_nn)
  have hcyl : splitJoinCLM n (p, q) ∈ boundaryCylinder n r₀ M := by
    change @euclideanSplitJoin n p q ∈ boundaryCylinder n r₀ M
    rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hn]; refine ⟨hp_norm, ?_⟩
    have hp_le : |C.profile p| ≤ M * ‖p‖ := by simpa [h0] using hprof_lip p 0
    have hq_abs : |q| ≤ |C.profile p| + ((1 - t) * ga + t * gb) := by
      rw [show q = C.profile p + ((1 - t) * ga + t * gb) by dsimp [q, ga, gb]; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hgap_nn])
    linarith [hp_le.trans_lt (mul_lt_mul_of_pos_left hp_norm hM), hconv hha_lt hhb_lt]
  refine (fromCoord_mem_closure_iff hΩ_open hmatch hcyl).mpr ?_
  change C.profile (tangentialCoord (@euclideanSplitJoin n p q)) ≤
    verticalCoord (@euclideanSplitJoin n p q)
  rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hn]
  dsimp only [q]; linarith

private lemma abs_sub_le_in_boundaryChart {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ}
    (hn : 0 < n) (hr₀ : 0 < r₀) (hM : 0 < M) (hΩ_open : IsOpen Ω) (C : BoundaryGraphChart n)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hfd_le : ∀ x, ‖fderiv ℝ C.profile x‖ ≤ M) (hmatch : C.MatchesCylinder r₀ M Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) {B : ℝ} (hB : 0 ≤ B)
    (hgrad : ∀ x ∈ closure Ω, ‖fderiv ℝ v x‖ ≤ B) {a b : EuclideanSpace ℝ (Fin n)}
    (ha_ball : a ∈ ball C.center r₀) (hb_ball : b ∈ ball C.center r₀)
    (ha_cl : a ∈ closure Ω) (hb_cl : b ∈ closure Ω) :
    |v a - v b| ≤ (2 + 2 * M) * B * ‖a - b‖ := by
  have hprof_lip : ∀ x y, |C.profile x - C.profile y| ≤ M * ‖x - y‖ := fun x y ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hcd.differentiable one_ne_zero w) (fun w _ ↦ hfd_le w) (mem_univ y) (mem_univ x)
  set ya := C.toCoord a; set yb := C.toCoord b
  set ga := verticalCoord ya - C.profile (tangentialCoord ya)
  set gb := verticalCoord yb - C.profile (tangentialCoord yb)
  set dp := tangentialCoord yb - tangentialCoord ya; set dg := gb - ga
  let p := fun t : ℝ ↦ (1 - t) • tangentialCoord ya + t • tangentialCoord yb
  let q := fun t : ℝ ↦ C.profile (p t) + (1 - t) * ga + t * gb
  let γ := fun t : ℝ ↦ C.fromCoord (splitJoinCLM n (p t, q t))
  let dq := fun t : ℝ ↦ fderiv ℝ C.profile (p t) dp + dg
  have hdy : ‖yb - ya‖ = ‖b - a‖ := by
    rw [show yb - ya = C.rotation (b - a) by
      simp [ya, yb, BoundaryGraphChart.toCoord_apply, ← map_sub], C.rotation.norm_map]
  have hdp_norm : ‖dp‖ ≤ ‖b - a‖ := by
    rw [show dp = tangentialCoord (yb - ya) by ext i; simp [dp], ← hdy]
    exact norm_tangentialCoord_le _
  have hdg_abs : |dg| ≤ (1 + M) * ‖b - a‖ := by
    have hv_sub : |verticalCoord yb - verticalCoord ya| ≤ ‖b - a‖ := by
      have heq : verticalCoord yb - verticalCoord ya =
          (yb - ya) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by simp [verticalCoord_apply_of_pos hn]
      rw [heq, ← hdy]; exact PiLp.norm_apply_le (yb - ya) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hp_sub := (hprof_lip (tangentialCoord yb) (tangentialCoord ya)).trans
      (mul_le_mul_of_nonneg_left hdp_norm hM.le)
    rw [show dg = (verticalCoord yb - verticalCoord ya) -
      (C.profile (tangentialCoord yb) - C.profile (tangentialCoord ya)) by dsimp [dg, ga, gb]; ring]
    linarith [abs_sub (verticalCoord yb - verticalCoord ya)
      (C.profile (tangentialCoord yb) - C.profile (tangentialCoord ya))]
  have hderiv : ∀ t : ℝ, HasDerivAt (v ∘ γ)
      (fderiv ℝ v (γ t) (C.rotation.symm (splitJoinCLM n (dp, dq t)))) t := fun t ↦ by
    have hp' : HasDerivAt p dp t :=
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const _).add
        ((hasDerivAt_id t).smul_const _)).congr_deriv (by simp [dp, sub_eq_add_neg, add_comm])
    have hq' : HasDerivAt q (dq t) t :=
      ((((hcd.differentiable one_ne_zero (p t)).hasFDerivAt.comp_hasDerivAt t hp').add
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const ga)).add
        ((hasDerivAt_id t).mul_const gb)).congr_deriv (by dsimp [dq, dg]; ring)
    have hγ' : HasDerivAt γ (C.rotation.symm (splitJoinCLM n (dp, dq t))) t :=
      ((C.rotation.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((splitJoinCLM n).hasFDerivAt.comp_hasDerivAt t (hp'.prodMk hq'))).const_add
          C.center).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
            simp [γ, BoundaryGraphChart.fromCoord_apply])
    exact (hv.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hγ'
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := v ∘ γ)
    (C := (2 + 2 * M) * B * ‖b - a‖) (fun t _ ↦ (hderiv t).differentiableAt) (fun t ht ↦ by
      rw [(hderiv t).deriv]
      have hv_bd := hgrad (γ t) (chartCurve_mem_closure hn hr₀ hM hΩ_open h0 hprof_lip hmatch
        ha_ball hb_ball ha_cl hb_cl ht)
      have hf1 : |fderiv ℝ C.profile (p t) dp| ≤ M * ‖b - a‖ := by
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ C.profile (p t)) dp
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul (hfd_le (p t)) hdp_norm (norm_nonneg _) hM.le)
      have hq_bd : |dq t| ≤ (1 + 2 * M) * ‖b - a‖ := (abs_add_le _ _).trans (by linarith)
      have hγ_bd : ‖C.rotation.symm (splitJoinCLM n (dp, dq t))‖ ≤ (2 + 2 * M) * ‖b - a‖ := by
        rw [C.rotation.symm.norm_map]; linarith [norm_splitJoinCLM_le hn dp (dq t)]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hv_bd hγ_bd (norm_nonneg _) hB).trans_eq (by ring)))
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = a := by
    simp only [γ, p, q, sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul, ga,
      add_sub_cancel]
    change C.fromCoord (@euclideanSplitJoin n (tangentialCoord ya) (verticalCoord ya)) = a
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]
  have hγ1 : γ 1 = b := by
    simp only [γ, p, q, sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul, add_zero,
      gb, add_sub_cancel]
    change C.fromCoord (@euclideanSplitJoin n (tangentialCoord yb) (verticalCoord yb)) = b
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]
  simpa only [Function.comp_apply, hγ0, hγ1, Real.norm_eq_abs, zero_sub, abs_neg, abs_one,
    mul_one, norm_sub_rev b a] using hmv

/-- **Under standard Lean axioms, uniform Lipschitz bound for $C^1$ functions on smooth Neumann
domains**: on any
smooth $C^{2,\theta}$ Neumann domain $D$, there is a domain-only constant $C_{\mathrm{lip}} \ge 0$
such that every $v \in C^1(\mathbb{R}^n)$ with $|v| \le A$ and $\|\nabla v\| \le B$ on
$\overline{\Omega}$ obeys $|v(x) - v(y)| \le C_{\mathrm{lip}} (A + B) \|x - y\|$ on
$\overline{\Omega}$. -/
theorem IsSmoothNeumannDomain.exists_lipschitz_const_of_contDiff {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧
      ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ} {A B : ℝ}, ContDiff ℝ 1 v → 0 ≤ A → 0 ≤ B →
        (∀ x ∈ closure D.interiorSet, |v x| ≤ A) →
        (∀ x ∈ closure D.interiorSet, ‖gradient v x‖ ≤ B) →
        ∀ x ∈ closure D.interiorSet, ∀ y ∈ closure D.interiorSet,
          |v x - v y| ≤ C_lip * (A + B) * ‖x - y‖ := by
  classical
  set Ω := D.interiorSet; obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
  obtain ⟨hn, _, _, _, hr₀, hM, hΩ_open, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hball_int : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω := fun x hx ↦ Metric.isOpen_iff.mp hΩ_open x hx
  let U : closure Ω → Set (EuclideanSpace ℝ (Fin n)) := fun z ↦
    if hz : z.1 ∈ Ω then ball z.1 (Classical.choose (hball_int z.1 hz)) else ball z.1 r₀
  have hU_cover : closure Ω ⊆ ⋃ z : closure Ω, U z := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by
    dsimp only [U]; split_ifs with hxΩ
    · exact mem_ball_self (Classical.choose_spec (hball_int x hxΩ)).1
    · exact mem_ball_self hr₀⟩
  obtain ⟨ε₀, hε₀_pos, hleb⟩ := lebesgue_number_lemma_of_metric hD.isBounded.isCompact_closure
    (fun z ↦ by dsimp only [U]; split_ifs <;> exact isOpen_ball) hU_cover
  have hC_nn : 0 ≤ max (2 + 2 * M) (2 / ε₀) := le_trans (by positivity) (le_max_left _ _)
  refine ⟨max (2 + 2 * M) (2 / ε₀), hC_nn, fun {v A B} hv hA hB hval hgrad a ha b hb ↦ ?_⟩
  have hfd_bd : ∀ x ∈ closure Ω, ‖fderiv ℝ v x‖ ≤ B := fun x hx ↦ by
    rw [← LinearIsometryEquiv.norm_map
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm]; exact hgrad x hx
  by_cases hclose : ‖a - b‖ < ε₀
  · obtain ⟨z, hz_sub⟩ := hleb a ha
    have haU : a ∈ U z := hz_sub (mem_ball_self hε₀_pos)
    have hbU : b ∈ U z := hz_sub (by rwa [mem_ball, dist_eq_norm, norm_sub_rev])
    have hloc : |v a - v b| ≤ (2 + 2 * M) * B * ‖a - b‖ := by
      dsimp only [U] at haU hbU; split_ifs at haU hbU with hzΩ
      · have hmv := (convex_ball z.1 _).norm_image_sub_le_of_norm_fderiv_le (f := v) (C := B)
          (fun w _ ↦ hv.differentiable one_ne_zero w) (fun w hw ↦ hfd_bd w
            (subset_closure ((Classical.choose_spec (hball_int z.1 hzΩ)).2 hw))) hbU haU
        rw [Real.norm_eq_abs] at hmv; nlinarith [mul_nonneg hB (norm_nonneg (a - b))]
      · have hz_fr : z.1 ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨z.2, hzΩ⟩
        obtain ⟨C, hcent, hC0, hCcd, hCbd, _, hCmatch⟩ := hcharts z.1 hz_fr
        rw [← hcent] at haU hbU
        exact abs_sub_le_in_boundaryChart hn hr₀ hM hΩ_open C hC0 (hCcd.of_le (by norm_num))
          (fun x ↦ by rw [← norm_iteratedFDeriv_one]; exact hCbd 1 (by omega) x)
          hCmatch hv hB hfd_bd haU hbU ha hb
    exact hloc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (by linarith) hB hC_nn) (norm_nonneg _))
  · push Not at hclose
    have h1 : |v a - v b| ≤ (2 / ε₀) * A * ε₀ := by
      have h2 : |v a - v b| ≤ 2 * A := by linarith [abs_sub (v a) (v b), hval a ha, hval b hb]
      rwa [show 2 * A = (2 / ε₀) * A * ε₀ by field_simp] at h2
    exact (h1.trans (mul_le_mul_of_nonneg_left hclose (by positivity))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (by linarith) hA hC_nn) (norm_nonneg _))

/-! ### Section 5: Unscreened Neumann Poisson Existence via Fredholm Alternative -/

private def extendByZero {K : Set (EuclideanSpace ℝ (Fin n))} (g : K → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ := Function.extend Subtype.val g 0

private lemma extendByZero_apply_of_mem {K : Set (EuclideanSpace ℝ (Fin n))} (g : K → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) : extendByZero g x = g ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩

private lemma holderWith_of_abs_sub_le {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : closure Ω → ℝ} {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hhold : ∀ x y : closure Ω,
      |f x - f y| ≤ M₁ * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ^ (α : ℝ)) :
    HolderWith M₁.toNNReal α f := fun x y ↦ by
  rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by rw [Real.coe_toNNReal M₁ hM₁]; exact hhold x y)

private lemma memSpatialHolder_extendByZero {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (g : HolderSpace α (closure Ω) ℝ) :
    MemSpatialHolder (α : ℝ) Ω (extendByZero (g : closure Ω → ℝ)) ∧
      spatialHolderNorm (α : ℝ) Ω (extendByZero (g : closure Ω → ℝ)) ≤ ‖g‖ := by
  have hcont : ContinuousOn (extendByZero (g : closure Ω → ℝ)) (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict, show (closure Ω).domRestrict
      (extendByZero (g : closure Ω → ℝ)) = g from funext fun x ↦ extendByZero_apply_of_mem _ x.2]
    exact g.continuous
  have hen : spatialHolderENorm (α : ℝ) Ω (extendByZero (g : closure Ω → ℝ)) ≤
      ENNReal.ofReal ‖g‖ := by
    rw [spatialHolderENorm_apply, HolderSpace.norm_def,
      ENNReal.ofReal_add (norm_nonneg _) NNReal.zero_le_coe]
    refine add_le_add (by
      rw [spatialC0ENorm_apply]; refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      rw [extendByZero_apply_of_mem _ hx, ← HolderSpace.toBoundedContinuousFunction_apply,
        ← Real.norm_eq_abs]; exact g.toBoundedContinuousFunction.norm_coe_le_norm ⟨x, hx⟩)
      (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal <| by
        have hy_cl : y ∈ closure Ω := hy.1
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hy.2)) (α : ℝ)),
          extendByZero_apply_of_mem _ hx, extendByZero_apply_of_mem _ hy_cl,
          HolderSpace.coe_toBoundedContinuousFunction]
        have hh := g.holderWith.dist_le ⟨x, hx⟩ ⟨y, hy_cl⟩
        rwa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at hh)
  refine ⟨memSpatialHolder_iff.mpr ⟨hα0, hα1, hcont, hen.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [spatialHolderNorm_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hen).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg g))

private def holderSpaceOfMemSpatialHolder {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemSpatialHolder (α : ℝ) Ω f) :
    HolderSpace α (closure Ω) ℝ :=
  let M := spatialHolderNorm (α : ℝ) Ω f
  have hM : 0 ≤ M := by dsimp [M]; rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  let fb : closure Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨(closure Ω).domRestrict f,
      continuousOn_iff_continuous_domRestrict.mp (memSpatialHolder_iff.mp hf).2.2.1⟩ (2 * M)
    fun x y ↦ by
      change dist (f x.1) (f y.1) ≤ 2 * M; rw [Real.dist_eq]
      linarith [abs_sub (f x.1) (f y.1), abs_le_spatialHolderNorm hf x.2,
        abs_le_spatialHolderNorm hf y.2]
  HolderSpace.ofBoundedContinuousFunction fb (holderWith_of_abs_sub_le (f := (fb : closure Ω → ℝ))
    hM fun x y ↦ abs_sub_le_spatialHolderNorm hf x.2 y.2).memHolder

private lemma holderSpaceOfMemSpatialHolder_apply {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemSpatialHolder (α : ℝ) Ω f) (x : closure Ω) :
    holderSpaceOfMemSpatialHolder hf x = f x.1 := by
  dsimp only [holderSpaceOfMemSpatialHolder]; rw [HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

private lemma norm_holderSpaceOfMemSpatialHolder_le {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemSpatialHolder (α : ℝ) Ω f) :
    ‖holderSpaceOfMemSpatialHolder hf‖ ≤ 2 * spatialHolderNorm (α : ℝ) Ω f := by
  set M := spatialHolderNorm (α : ℝ) Ω f
  have hM : 0 ≤ M := by dsimp [M]; rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hle := HolderSpace.norm_le_of_norm_le_of_holderWith hM (fun x ↦ by
      rw [Real.norm_eq_abs, holderSpaceOfMemSpatialHolder_apply]
      exact abs_le_spatialHolderNorm hf x.2)
    (holderWith_of_abs_sub_le (α := α) (f := holderSpaceOfMemSpatialHolder hf) hM fun x y ↦ by
      rw [holderSpaceOfMemSpatialHolder_apply, holderSpaceOfMemSpatialHolder_apply]
      exact abs_sub_le_spatialHolderNorm hf x.2 y.2)
  rw [Real.coe_toNNReal M hM] at hle; linarith

private lemma eq_of_le_of_finrank_quotient_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R N : Submodule ℝ E} (hRN : R ≤ N) [FiniteDimensional ℝ (E ⧸ R)]
    [FiniteDimensional ℝ (E ⧸ N)]
    (hdim : Module.finrank ℝ (E ⧸ R) = Module.finrank ℝ (E ⧸ N)) : R = N := by
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
    (Submodule.factor_surjective hRN)
  refine le_antisymm hRN fun x hx ↦ (Submodule.Quotient.mk_eq_zero R).mp <| hinj (by
    rw [← Submodule.mkQ_apply, Submodule.factor_mk, map_zero, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).mpr hx])

private lemma norm_gradient_le_mul_spatialC2HolderNorm {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) {δ : ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hVc2 : MemSpatialC2Holder δ D.interiorSet V) {M : ℝ}
    (hM : spatialC2HolderNorm δ D.interiorSet V ≤ M) (hM_nn : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure D.interiorSet) :
    ‖gradient V x‖ ≤ (n : ℝ) * M := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin n, ‖gradient V x i‖ ^ 2 ≤ ∑ _i : Fin n, M ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_gradient_le_spatialC2HolderNorm hVc2 i hx).trans hM) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hD.two_le_dim
  exact hsum.trans
    ((mul_le_mul_of_nonneg_right (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2) (sq_nonneg _)).trans_eq
      (by ring))

/-- Build the compact $\lambda = 1$ Neumann resolvent on $C^{\alpha_\delta}(\overline{\Omega})$
together with its pointwise classical solution representatives. -/
@[megatheorem_corollary]
private theorem exists_compact_screenedNeumann_resolvent {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) [CompactSpace (closure D.interiorSet)]
    {αδ : ℝ≥0} (hα0 : 0 < (αδ : ℝ)) (hαθ : (αδ : ℝ) < θ) :
    ∃ (K_op : HolderSpace αδ (closure D.interiorSet) ℝ →L[ℝ]
        HolderSpace αδ (closure D.interiorSet) ℝ)
      (solOf : HolderSpace αδ (closure D.interiorSet) ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
      IsCompactOperator K_op ∧
      (∀ v : HolderSpace αδ (closure D.interiorSet) ℝ,
        IsClassicalScreenedNeumannSolution D 1
          (extendByZero (v : closure D.interiorSet → ℝ)) (solOf v)) ∧
      (∀ v (x : closure D.interiorSet), K_op v x = solOf v x.1) := by
  classical
  set Ω := D.interiorSet; have hθ0 := hD.theta_pos; have hθ1 := hD.theta_lt_one
  let αθ : ℝ≥0 := ⟨θ, hθ0.le⟩
  obtain ⟨C_ell, hC_ell_nn, hsol_δ⟩ :=
    screenedElliptic_neumann_existsUnique (hD.mono_exponent hα0 hαθ.le) zero_lt_one
  obtain ⟨C_lip, hC_lip_nn, hlip_dom⟩ := hD.exists_lipschitz_const_of_contDiff
  have hex_v : ∀ v : HolderSpace αδ (closure Ω) ℝ, ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
      MemSpatialC2Holder (αδ : ℝ) Ω V ∧
      IsClassicalScreenedNeumannSolution D 1 (extendByZero (v : closure Ω → ℝ)) V ∧
      spatialC2HolderNorm (αδ : ℝ) Ω V ≤ C_ell * ‖v‖ := fun v ↦ by
    have hv := memSpatialHolder_extendByZero (α := αδ) (Ω := Ω) hα0 (hαθ.trans hθ1) v
    obtain ⟨V, hVc2, hVsol, hVest, _⟩ := hsol_δ _ hv.1
    exact ⟨V, hVc2, hVsol, hVest.trans (mul_le_mul_of_nonneg_left hv.2 hC_ell_nn)⟩
  choose solOf hsolOf_c2 hsolOf_sol hsolOf_est using hex_v
  have hlip_sol : ∀ v : HolderSpace αδ (closure Ω) ℝ,
      LipschitzOnWith (C_lip * ((1 + (n : ℝ)) * C_ell) * ‖v‖).toNNReal (solOf v) (closure Ω) :=
    fun v ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact (hlip_dom ((memSpatialC2Holder_iff.mp (hsolOf_c2 v)).2.2.1.of_le (by norm_num))
        (by positivity) (by positivity)
        (fun z hz ↦ (abs_le_spatialC2HolderNorm (hsolOf_c2 v) hz).trans (hsolOf_est v))
        (fun z hz ↦ norm_gradient_le_mul_spatialC2HolderNorm hD (hsolOf_c2 v)
          (hsolOf_est v) (by positivity) hz) x hx y hy).trans_eq (by ring)
  have hmem_θ : ∀ v : HolderSpace αδ (closure Ω) ℝ, MemSpatialHolder (αθ : ℝ) Ω (solOf v) :=
    fun v ↦ MemSpatialHolder.of_lipschitzOnWith hθ0 hθ1 hD.isBounded (hlip_sol v)
  have huniq : ∀ (v : HolderSpace αδ (closure Ω) ℝ) {f u : _},
      IsClassicalScreenedNeumannSolution D 1 f u →
      (∀ x (hx : x ∈ Ω), f x = v ⟨x, subset_closure hx⟩) → EqOn (solOf v) u (closure Ω) :=
    fun v {f u} hu hf ↦ by
      obtain ⟨hc2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hu
      exact hD.eqOn_of_isClassicalScreenedNeumannSolution zero_lt_one (hsolOf_sol v)
        (isClassicalScreenedNeumannSolution_iff.mpr ⟨hc2, fun x hx ↦ (hpde x hx).trans
          ((hf x hx).trans (extendByZero_apply_of_mem _ (subset_closure hx)).symm), hbc⟩)
  set C_lift := 2 * (C_ell + C_lip * ((1 + (n : ℝ)) * C_ell) * Metric.diam (closure Ω) ^ (1 - θ))
  let Rθ : HolderSpace αδ (closure Ω) ℝ →L[ℝ] HolderSpace αθ (closure Ω) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ holderSpaceOfMemSpatialHolder (hmem_θ v)
        map_add' := fun v₁ v₂ ↦ by
          have heq := huniq (v₁ + v₂) ((hsolOf_sol v₁).add (hsolOf_sol v₂)) fun x hx ↦ by
            simp only [extendByZero_apply_of_mem _ (subset_closure hx), HolderSpace.add_apply]
          ext x; simp only [holderSpaceOfMemSpatialHolder_apply, HolderSpace.add_apply]
          exact heq x.2
        map_smul' := fun c v ↦ by
          have heq := huniq (c • v) ((hsolOf_sol v).smul c) fun x hx ↦ by
            simp only [extendByZero_apply_of_mem _ (subset_closure hx), HolderSpace.smul_apply,
              smul_eq_mul]
          ext x; simp only [holderSpaceOfMemSpatialHolder_apply, RingHom.id_apply,
            HolderSpace.smul_apply, smul_eq_mul]; exact heq x.2 }
      C_lift fun v ↦ by
        have h1 : ‖holderSpaceOfMemSpatialHolder (hmem_θ v)‖ ≤
            2 * spatialHolderNorm θ Ω (solOf v) := norm_holderSpaceOfMemSpatialHolder_le (hmem_θ v)
        have h2 := spatialHolderNorm_le_of_lipschitzOnWith hθ1 hD.isBounded (hlip_sol v)
        rw [Real.coe_toNNReal _ (by positivity)] at h2
        have hc0 : spatialC0Norm Ω (solOf v) ≤ C_ell * ‖v‖ := by
          rw [spatialC0Norm_apply]
          refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
          rw [spatialC0ENorm_apply]
          exact iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal
            ((abs_le_spatialC2HolderNorm (hsolOf_c2 v) hx).trans (hsolOf_est v))
        change ‖holderSpaceOfMemSpatialHolder (hmem_θ v)‖ ≤ C_lift * ‖v‖
        dsimp only [C_lift, Ω] at h1 hc0 ⊢; linarith
  have hα_lt : αδ < αθ := hαθ
  exact ⟨(HolderSpace.inclusionL (X := closure Ω) (Y := ℝ) hα_lt.le).comp Rθ, solOf,
    (HolderSpace.isCompactOperator_inclusionL (X := closure Ω) (Y := ℝ) hα_lt).comp_clm Rθ,
    hsolOf_sol, fun v x ↦ (HolderSpace.inclusionL_apply _ _ _).trans
      (holderSpaceOfMemSpatialHolder_apply (hmem_θ v) x)⟩

/-- **Unscreened Neumann Poisson existence in $C^{2,\theta}(\overline{\Omega})$ via the Fredholm
alternative**: on every connected smooth $C^{2,\theta}$ Neumann domain $D$, every source
$f \in C^\theta(\overline{\Omega})$ with $\int_\Omega f = 0$ admits a classical Neumann Poisson
solution $u \in C^{2,\theta}(\overline{\Omega})$. -/
@[megatheorem_corollary]
theorem neumannPoisson_exists_c2Holder {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hconn : IsConnected D.interiorSet)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemSpatialHolder θ D.interiorSet f)
    (hmean : ∫ x in D.interiorSet, f x = 0) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      MemSpatialC2Holder θ D.interiorSet u ∧ IsClassicalNeumannPoissonSolution D f u := by
  classical
  set Ω := D.interiorSet; have hθ0 := hD.theta_pos; have hθ1 := hD.theta_lt_one
  set δ := θ / 2; have hδ0 : 0 < δ := half_pos hθ0; have hδθ : δ < θ := half_lt_self hθ0
  let αδ : ℝ≥0 := ⟨δ, hδ0.le⟩
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hD.isBounded.isCompact_closure
  have : Nonempty (closure Ω) := hD.nonempty.closure.to_subtype
  obtain ⟨K_op, solOf, hK_cpt, hsolOf_sol, hK_apply⟩ :=
    exists_compact_screenedNeumann_resolvent hD (αδ := αδ) hδ0 hδθ
  let T : HolderSpace αδ (closure Ω) ℝ →L[ℝ] HolderSpace αδ (closure Ω) ℝ := 1 - K_op
  have hT_fred := TauCeti.isFredholm_one_sub hK_cpt
  have := hT_fred.finite_ker; have := hT_fred.finite_coker
  let e1 : HolderSpace αδ (closure Ω) ℝ := HolderSpace.const 1
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty (closure Ω)›
    have h0 := congrArg (fun g : HolderSpace αδ (closure Ω) ℝ ↦ g x₀) h; simp [e1] at h0
  have hker_eq : LinearMap.ker T.toLinearMap = Submodule.span ℝ {e1} := by
    refine le_antisymm (fun v hv ↦ ?_) ?_
    · have hKv : K_op v = v := (sub_eq_zero.mp (by simpa [T] using hv)).symm
      have hpoiss : IsClassicalNeumannPoissonSolution D (fun _ ↦ 0) (solOf v) := by
        obtain ⟨hc2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp (hsolOf_sol v)
        refine isClassicalNeumannPoissonSolution_iff.mpr ⟨hc2, fun x hx ↦ ?_, hbc⟩
        have h1 := hpde x hx; rw [extendByZero_apply_of_mem _ (subset_closure hx)] at h1
        have h2 : solOf v x = v ⟨x, subset_closure hx⟩ := by
          rw [← hK_apply v ⟨x, subset_closure hx⟩, hKv]
        linarith
      obtain ⟨c, hc⟩ := hD.exists_const_eqOn_of_isClassicalNeumannPoissonSolution hconn
        hpoiss (IsClassicalNeumannPoissonSolution.const D 0)
      have hv_eq : v = c • e1 := by
        ext x; have hcx : solOf v x.1 = c := by simpa using hc x.2
        rw [← hKv, hK_apply, hcx, HolderSpace.smul_apply, smul_eq_mul]; simp [e1]
      rw [hv_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span (mem_singleton e1))
    · rw [Submodule.span_singleton_le_iff_mem]
      have h1 := (isClassicalScreenedNeumannSolution_const hD zero_lt_one 1).1; rw [div_one] at h1
      obtain ⟨hc2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp h1
      have heq1 := hD.eqOn_of_isClassicalScreenedNeumannSolution zero_lt_one (hsolOf_sol e1)
        (isClassicalScreenedNeumannSolution_iff.mpr ⟨hc2, fun x hx ↦ by
          rw [extendByZero_apply_of_mem _ (subset_closure hx), hpde x hx]; simp [e1], hbc⟩)
      change T e1 = 0; ext x; change e1 x - K_op e1 x = 0; rw [hK_apply, heq1 x.2]; simp [e1]
  have hcoker_dim : Module.finrank ℝ
      (HolderSpace αδ (closure Ω) ℝ ⧸ LinearMap.range T.toLinearMap) = 1 := by
    have hidx := ContinuousLinearMap.index_eq_finrank_sub T
    rw [ContinuousLinearMap.index_one_sub_eq_zero hK_cpt, hker_eq,
      finrank_span_singleton he1_ne] at hidx; omega
  have hint_ext : ∀ g : HolderSpace αδ (closure Ω) ℝ,
      IntegrableOn (extendByZero (g : closure Ω → ℝ)) Ω volume := fun g ↦
    ((memSpatialHolder_iff.mp (memSpatialHolder_extendByZero (α := αδ) hδ0 (hδθ.trans hθ1)
      g).1).2.2.1.integrableOn_compact hD.isBounded.isCompact_closure).mono_set subset_closure
  let IΩ : HolderSpace αδ (closure Ω) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ x in Ω, extendByZero (g : closure Ω → ℝ) x
      map_add' := fun g₁ g₂ ↦ by
        rw [← integral_add (hint_ext g₁) (hint_ext g₂)]
        exact setIntegral_congr_fun hD.isOpen.measurableSet fun x hx ↦ by
          simp only [extendByZero_apply_of_mem _ (subset_closure hx), HolderSpace.add_apply]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact setIntegral_congr_fun hD.isOpen.measurableSet fun x hx ↦ by
          simp only [extendByZero_apply_of_mem _ (subset_closure hx), HolderSpace.smul_apply,
            smul_eq_mul] }
  have hrange_le : LinearMap.range T.toLinearMap ≤ LinearMap.ker IΩ := by
    rintro _ ⟨v, rfl⟩
    change ∫ x in Ω, extendByZero ((T v : HolderSpace αδ (closure Ω) ℝ) : closure Ω → ℝ) x = 0
    obtain ⟨hc2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp (hsolOf_sol v)
    refine hD.integral_eq_zero_of_isClassicalNeumannPoissonSolution
      (isClassicalNeumannPoissonSolution_iff.mpr ⟨hc2, fun x hx ↦ ?_, hbc⟩)
    have h1 := hpde x hx; rw [extendByZero_apply_of_mem _ (subset_closure hx)] at h1 ⊢
    have hTv : T v ⟨x, subset_closure hx⟩ = v ⟨x, subset_closure hx⟩ - solOf v x := by
      change v ⟨x, subset_closure hx⟩ - K_op v ⟨x, subset_closure hx⟩ = _; rw [hK_apply]
    rw [hTv]; linarith
  have hI_e1_pos : 0 < IΩ e1 := by
    have hval : IΩ e1 = volume.real Ω := by
      rw [show IΩ e1 = ∫ _ in Ω, (1 : ℝ) from setIntegral_congr_fun hD.isOpen.measurableSet
        fun x hx ↦ by rw [extendByZero_apply_of_mem _ (subset_closure hx)]; simp [e1],
        setIntegral_const, smul_eq_mul, mul_one]
    rw [hval]; exact ENNReal.toReal_pos (hD.isOpen.measure_pos volume hD.nonempty).ne'
      hD.isBounded.measure_lt_top.ne
  have hquot_equiv := IΩ.quotKerEquivOfSurjective fun r ↦
    ⟨(r / IΩ e1) • e1, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hI_e1_pos.ne']⟩
  have : FiniteDimensional ℝ (HolderSpace αδ (closure Ω) ℝ ⧸ LinearMap.ker IΩ) :=
    hquot_equiv.symm.finiteDimensional
  have hrange_eq := eq_of_le_of_finrank_quotient_eq hrange_le
    (hcoker_dim.trans (by rw [hquot_equiv.finrank_eq, Module.finrank_self]))
  have hf_δ : MemSpatialHolder (αδ : ℝ) Ω f := hf.mono_exponent hδ0 hδθ.le hD.isBounded
  let fE : HolderSpace αδ (closure Ω) ℝ := holderSpaceOfMemSpatialHolder hf_δ
  obtain ⟨v, hv⟩ := hrange_eq.symm ▸ (show fE ∈ LinearMap.ker IΩ from
    (setIntegral_congr_fun hD.isOpen.measurableSet fun x hx ↦ by
      rw [extendByZero_apply_of_mem _ (subset_closure hx)]
      exact holderSpaceOfMemSpatialHolder_apply hf_δ ⟨x, subset_closure hx⟩).trans hmean)
  have hu₀_poiss : IsClassicalNeumannPoissonSolution D f (solOf v) := by
    obtain ⟨hc2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp (hsolOf_sol v)
    refine isClassicalNeumannPoissonSolution_iff.mpr ⟨hc2, fun x hx ↦ ?_, hbc⟩
    have h1 := hpde x hx; rw [extendByZero_apply_of_mem _ (subset_closure hx)] at h1
    have hTv := congrArg (fun g : HolderSpace αδ (closure Ω) ℝ ↦ g ⟨x, subset_closure hx⟩) hv
    change v ⟨x, subset_closure hx⟩ - K_op v ⟨x, subset_closure hx⟩ =
      fE ⟨x, subset_closure hx⟩ at hTv
    rw [hK_apply, holderSpaceOfMemSpatialHolder_apply hf_δ] at hTv; linarith
  have hsrc_θ := memSpatialHolder_add hf (MemSpatialHolder.of_contDiff hθ0 hθ1 hD.isBounded
    ((isClassicalNeumannPoissonSolution_iff.mp hu₀_poiss).1.of_le (by norm_num)))
  obtain ⟨_, _, hsol_θ⟩ := screenedElliptic_neumann_existsUnique hD zero_lt_one
  obtain ⟨u, hu_c2, hu_scr, _, hu_uniq⟩ := hsol_θ _ hsrc_θ
  have hu_eq : EqOn (solOf v) u (closure Ω) := hu_uniq (solOf v) (by
    obtain ⟨hc2, hpde, hbc⟩ := isClassicalNeumannPoissonSolution_iff.mp hu₀_poiss
    exact isClassicalScreenedNeumannSolution_iff.mpr
      ⟨hc2, fun x hx ↦ by rw [one_mul, hpde x hx], hbc⟩)
  obtain ⟨hc2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hu_scr
  exact ⟨u, hu_c2, isClassicalNeumannPoissonSolution_iff.mpr
    ⟨hc2, fun x hx ↦ by linarith [hpde x hx, hu_eq (subset_closure hx)], hbc⟩⟩

/-- **Unscreened Neumann Poisson existence for Lipschitz forcing**: specializes
`neumannPoisson_exists_c2Holder` to Lipschitz sources on $\overline{\Omega}$. -/
@[megatheorem_corollary]
theorem neumannPoisson_exists_of_lipschitzOnWith {θ : ℝ} {K : ℝ≥0} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hconn : IsConnected D.interiorSet)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzOnWith K f (closure D.interiorSet))
    (hmean : ∫ x in D.interiorSet, f x = 0) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      MemSpatialC2Holder θ D.interiorSet u ∧ IsClassicalNeumannPoissonSolution D f u :=
  neumannPoisson_exists_c2Holder hD hconn
    (MemSpatialHolder.of_lipschitzOnWith hD.theta_pos hD.theta_lt_one hD.isBounded hf) hmean

private lemma spatialC2HolderENorm_congr_of_eventuallyEq {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hev : u₁ =ᶠ[𝓝ˢ (closure Ω)] u₂) :
    spatialC2HolderENorm θ Ω u₁ = spatialC2HolderENorm θ Ω u₂ := by
  have hev_pt : ∀ x ∈ closure Ω, u₁ =ᶠ[𝓝 x] u₂ := fun x hx ↦ mem_nhdsSet_iff_forall.mp hev x hx
  have hcongr : ∀ {g₁ g₂ : _}, EqOn g₁ g₂ (closure Ω) →
      spatialHolderENorm θ Ω g₁ = spatialHolderENorm θ Ω g₂ := fun hg ↦ by
    rw [spatialHolderENorm_apply, spatialHolderENorm_apply,
      spatialC0ENorm_apply, spatialC0ENorm_apply]
    exact congrArg₂ (· + ·) (iSup_congr fun x ↦ iSup_congr fun hx ↦ by rw [hg hx])
      (iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun y ↦ iSup_congr fun hy ↦ by
        rw [hg hx, hg hy.1])
  rw [spatialC2HolderENorm_apply, spatialC2HolderENorm_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (hcongr fun x hx ↦ (hev_pt x hx).eq_of_nhds)
      (Finset.sum_congr rfl fun i _ ↦ hcongr fun x hx ↦
        congrArg (fun g ↦ g i) (gradient_eq_of_eventuallyEq (hev_pt x hx))))
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcongr fun x hx ↦ by
      rw [spatialSecondPartial_apply, spatialSecondPartial_apply,
        fderiv_gradient_comp_eq_of_eventuallyEq (hev_pt x hx) j])

/-- **Multi-component unscreened Neumann Poisson existence**: given finitely many connected smooth
$C^{2,\theta}$ Neumann domains $D_i$ with pairwise disjoint closures and a source $f$ with
$f \in C^\theta(\overline{\Omega_i})$ and $\int_{\Omega_i} f = 0$ on every component, there exists
a global $u \in C^2(\mathbb{R}^n)$ lying in $C^{2,\theta}(\overline{\Omega_i})$ and solving the
classical Neumann Poisson problem on every component. -/
@[megatheorem_corollary]
theorem neumannPoisson_exists_multiComponent {ι : Type*} [Finite ι] {θ : ℝ}
    {D : ι → GaussGreenBundle n} (hD : ∀ i, IsSmoothNeumannDomain θ (D i))
    (hconn : ∀ i, IsConnected (D i).interiorSet)
    (hdisj : Pairwise fun i j ↦ Disjoint (closure (D i).interiorSet) (closure (D j).interiorSet))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, MemSpatialHolder θ (D i).interiorSet f)
    (hmean : ∀ i, ∫ x in (D i).interiorSet, f x = 0) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 u ∧ (∀ i, MemSpatialC2Holder θ (D i).interiorSet u) ∧
      (∀ i, IsClassicalNeumannPoissonSolution (D i) f u) := by
  choose uComp huComp_c2 huComp_sol using fun i ↦
    neumannPoisson_exists_c2Holder (hD i) (hconn i) (hf i) (hmean i)
  obtain ⟨u, hu_c2, hu_ev⟩ := exists_contDiff_glued_of_pairwise_disjoint_closure
    (U := fun i ↦ (D i).interiorSet) (fun i ↦ (hD i).isBounded) hdisj (k := 2)
    (fun i ↦ (isClassicalNeumannPoissonSolution_iff.mp (huComp_sol i)).1)
  refine ⟨u, hu_c2, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hθ0, hθ1, _, hlt⟩ := memSpatialC2Holder_iff.mp (huComp_c2 i)
    exact memSpatialC2Holder_iff.mpr
      ⟨hθ0, hθ1, hu_c2, (spatialC2HolderENorm_congr_of_eventuallyEq (hu_ev i)).trans_lt hlt⟩
  · obtain ⟨hu_i2, hpde_i, hbc_i⟩ := isClassicalNeumannPoissonSolution_iff.mp (huComp_sol i)
    refine isClassicalNeumannPoissonSolution_iff.mpr ⟨hu_c2, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [laplacian_eq_of_eventuallyEq hu_c2 hu_i2
        (mem_nhdsSet_iff_forall.mp (hu_ev i) x (subset_closure hx))]; exact hpde_i x hx
    · have hx_cl : x ∈ closure (D i).interiorSet := by
        rw [(hD i).boundarySet_eq] at hx; exact frontier_subset_closure hx
      rw [gradient_eq_of_eventuallyEq (mem_nhdsSet_iff_forall.mp (hu_ev i) x hx_cl)]
      exact hbc_i x hx

/-- **Multi-component unscreened Neumann Poisson existence for Lipschitz forcing**: specializes
`neumannPoisson_exists_multiComponent` to a source Lipschitz on each component closure. -/
@[megatheorem_corollary]
theorem neumannPoisson_exists_multiComponent_of_lipschitzOnWith {ι : Type*} [Finite ι] {θ : ℝ}
    {K : ℝ≥0} {D : ι → GaussGreenBundle n} (hD : ∀ i, IsSmoothNeumannDomain θ (D i))
    (hconn : ∀ i, IsConnected (D i).interiorSet)
    (hdisj : Pairwise fun i j ↦ Disjoint (closure (D i).interiorSet) (closure (D j).interiorSet))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, LipschitzOnWith K f (closure (D i).interiorSet))
    (hmean : ∀ i, ∫ x in (D i).interiorSet, f x = 0) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 u ∧ (∀ i, MemSpatialC2Holder θ (D i).interiorSet u) ∧
      (∀ i, IsClassicalNeumannPoissonSolution (D i) f u) :=
  neumannPoisson_exists_multiComponent hD hconn hdisj
    (fun i ↦ MemSpatialHolder.of_lipschitzOnWith (hD i).theta_pos (hD i).theta_lt_one
      (hD i).isBounded (hf i)) hmean

end TauCeti.PDE
end
