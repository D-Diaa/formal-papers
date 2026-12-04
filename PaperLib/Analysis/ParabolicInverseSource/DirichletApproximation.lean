module

public import PaperLib.Analysis.ParabolicInverseSource.DirichletTrace

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import PaperLib.Analysis.PDE.HestenesPoissonExtension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Smooth $C^2(\mathbb{R}^n)$ Dirichlet Approximation from Weak Green's Identity

Given a smooth bounded connected domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) with
Gauss--Green bundle $D$ and weak Dirichlet data $(u, g, L, h)$ satisfying $u \in L^2(\Omega)$,
$g \in L^2(\Omega; \mathbb{R}^n)$, $L \in L^2(\Omega)$, $h \in L^2(\sigma)$, global divergence
integration by parts (putting $(u, g)$ in $W^{1,2}_0(\Omega)$), and Green's first identity
$\int_\Omega (L \psi + \langle g, \nabla \psi \rangle) = \int_{\partial\Omega} \psi h\,d\sigma$
for all $\psi \in C^1(\mathbb{R}^n)$, this module constructs globally $C^2(\mathbb{R}^n)$ functions
$v_k$ vanishing on $\partial\Omega$ such that $v_k \to u$ in $L^2(\Omega)$, $\nabla v_k \to g$ in
$L^2(\Omega; \mathbb{R}^n)$, $\Delta v_k \to L$ in $L^2(\Omega)$, and
$\langle \nabla v_k, \nu \rangle \to h$ in $L^2(\partial\Omega)$.

It also transfers the elliptic $H^1$ energy bound and the Rellich boundary normal-trace bound to
all such weak Green's-identity tuples $(u, g, L, h)$ with the same domain-only constants.

## Main declarations

* `ParabolicInverseSource.exists_contDiff_two_dirichlet_approx_of_green`
* `ParabolicInverseSource.elliptic_h1_energy_le_of_green`
* `ParabolicInverseSource.boundary_norm_gradient_sq_le_of_green`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open TopologicalSpace (Opens)
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Topology

namespace ParabolicInverseSource

section DirichletApprox

private lemma exists_testFunction_seq_tendsto_memLp {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : MemLp L 2 (volume.restrict Ω)) :
    ∃ ψ : ℕ → 𝓓((⟨Ω, hΩ_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      Tendsto (fun k ↦ ∫ x in Ω, ((ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x - L x) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ TauCeti.testFunctionLp (mu := volume) 2 (ψ k)) atTop (𝓝 (hL.toLp L)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωo : Opens E := ⟨Ω, hΩ_open⟩
  let L_lp : Lp ℝ 2 (volume.restrict Ωo) := hL.toLp L
  have hex : ∀ k : ℕ, ∃ φ : 𝓓(Ωo, ℝ),
      ‖TauCeti.testFunctionLp (mu := volume) 2 φ - L_lp‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    let r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by positivity
    have hdense := TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := Ωo)
    obtain ⟨y_k, ⟨u_k, rfl⟩, hu_k⟩ := Metric.mem_closure_iff.mp
      (hdense.closure_range ▸ Set.mem_univ L_lp) (r / 2) (half_pos hr)
    have hu_mem : (u_k : TauCeti.W1p volume Ωo 2) ∈
        closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2)) := by
      rw [← TauCeti.coe_w1p0Submodule]
      exact u_k.2
    obtain ⟨w_k, ⟨φ, rfl⟩, hw_dist⟩ := Metric.mem_closure_iff.mp hu_mem (r / 2) (half_pos hr)
    refine ⟨φ, ?_⟩
    have hval_le : ‖TauCeti.testFunctionLp (mu := volume) 2 φ - TauCeti.W1p0.valueL u_k‖ <
        r / 2 := by
      have heq : TauCeti.testFunctionLp (mu := volume) 2 φ - TauCeti.W1p0.valueL u_k =
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ -
            (u_k : TauCeti.W1p volume Ωo 2)) := by
        rw [TauCeti.W1p0.valueL_apply,
          ← TauCeti.W1p.value_ofTestFunctionₗ (mu := volume) (Omega := Ωo) (p := 2) φ,
          ← TauCeti.W1p.valueL_apply (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ),
          ← TauCeti.W1p.valueL_apply (u_k : TauCeti.W1p volume Ωo 2),
          ← map_sub, TauCeti.W1p.valueL_apply]
      rw [heq]
      refine (TauCeti.W1p.norm_value_le _).trans_lt ?_
      rw [← dist_eq_norm, dist_comm]
      exact hw_dist
    have hu_lt : ‖TauCeti.W1p0.valueL u_k - L_lp‖ < r / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact hu_k
    calc ‖TauCeti.testFunctionLp (mu := volume) 2 φ - L_lp‖
        ≤ ‖TauCeti.testFunctionLp (mu := volume) 2 φ - TauCeti.W1p0.valueL u_k‖ +
            ‖TauCeti.W1p0.valueL u_k - L_lp‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < r / 2 + r / 2 := add_lt_add hval_le hu_lt
      _ = r := add_halves r
  choose ψ hψ_lt using hex
  have hlim_lp : Tendsto (fun k ↦ TauCeti.testFunctionLp (mu := volume) 2 (ψ k))
      atTop (𝓝 L_lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hψ_lt k).le) ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨ψ, ?_, hlim_lp⟩
  have hnorm_sq : Tendsto (fun k ↦ ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ k) - L_lp‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 := ((tendsto_iff_norm_sub_tendsto_zero).mp hlim_lp).pow 2
    simpa using h0
  refine hnorm_sq.congr fun k ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.testFunctionLp (mu := volume) 2 (ψ k) - L_lp)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.testFunctionLp (mu := volume) 2 (ψ k)) L_lp,
    TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 (ψ k),
    hL.coeFn_toLp] with x hx_sub hx_ψ hx_L
  rw [hx_sub, Pi.sub_apply, hx_ψ, hx_L, Real.norm_eq_abs, sq_abs]

private lemma memLp_boundaryNormal {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) :
    MemLp (fun x ↦ ⟪gradient v x, D.outwardNormal x⟫_ℝ) 2 D.boundaryMeasure := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, hfin_bd, hcompl_zero, hmeas_nu, hunit_nu, _⟩
  have : IsFiniteMeasure D.boundaryMeasure := hfin_bd
  have hgv : Continuous (gradient v) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv.continuous_fderiv (by norm_num)))
  obtain ⟨x_m, _, hx_m⟩ := hΩ.isSmoothBoundedDomain.isCompact_closure.exists_isMaxOn
    (hΩ.nonempty.mono subset_closure) hgv.norm.continuousOn
  let M : ℝ := max 0 ‖gradient v x_m‖
  have hmeas : Measurable (fun x ↦ ⟪gradient v x, D.outwardNormal x⟫_ℝ) :=
    continuous_inner.measurable.comp (hgv.measurable.prodMk hmeas_nu)
  refine MemLp.of_bound hmeas.aestronglyMeasurable M ?_
  have hae_fr : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω := ae_iff.mpr hcompl_zero
  filter_upwards [hae_fr] with x hx_fr
  rw [Real.norm_eq_abs]
  have h1 : |⟪gradient v x, D.outwardNormal x⟫_ℝ| ≤
      ‖gradient v x‖ * ‖D.outwardNormal x‖ := abs_real_inner_le_norm _ _
  rw [hunit_nu x hx_fr, mul_one] at h1
  exact h1.trans ((hx_m (frontier_subset_closure hx_fr)).trans (le_max_right _ _))

private lemma contDiff_memLp_boundary {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {D : GaussGreenBundle n}
    (hGG : IsGaussGreenBoundaryDomain Ω D) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) :
    MemLp ψ 2 D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, hfin_bd, hcompl_zero, _, _, _⟩
  have : IsFiniteMeasure D.boundaryMeasure := hfin_bd
  obtain ⟨x_m, _, hx_m⟩ := hΩ.isSmoothBoundedDomain.isCompact_closure.exists_isMaxOn
    (hΩ.nonempty.mono subset_closure) hψ.continuous.abs.continuousOn
  refine MemLp.of_bound hψ.continuous.measurable.aestronglyMeasurable (max 0 |ψ x_m|) ?_
  filter_upwards [ae_iff.mpr hcompl_zero] with x hx_fr
  rw [Real.norm_eq_abs]
  exact (hx_m (frontier_subset_closure hx_fr)).trans (le_max_right _ _)

private lemma contDiff_memLp_bulk {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  rcases (closure Ω).eq_empty_or_nonempty with h_emp | h_ne
  · have hΩe : Ω = ∅ := eq_empty_of_subset subset_closure (by simp [h_emp])
    refine MemLp.of_bound hf.continuous.measurable.aestronglyMeasurable 0 (by simp [hΩe])
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn h_ne hf.continuous.abs.continuousOn
    refine MemLp.of_bound hf.continuous.measurable.aestronglyMeasurable (max 0 |f x₀|) ?_
    exact ae_restrict_of_ae_restrict_of_subset subset_closure
      ((ae_restrict_iff' measurableSet_closure).mpr
        (Eventually.of_forall fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact (hx₀ hx).trans (le_max_right _ _)))

private lemma contDiff_gradient_memLp_bulk {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    MemLp (gradient f) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  let E := EuclideanSpace ℝ (Fin n)
  have hgf : Continuous (gradient f) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero))
  rcases (closure Ω).eq_empty_or_nonempty with h_emp | h_ne
  · have hΩe : Ω = ∅ := eq_empty_of_subset subset_closure (by simp [h_emp])
    refine MemLp.of_bound hgf.measurable.aestronglyMeasurable 0 (by simp [hΩe])
  · obtain ⟨x₀, _, hx₀⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn h_ne hgf.norm.continuousOn
    refine MemLp.of_bound hgf.measurable.aestronglyMeasurable (max 0 ‖gradient f x₀‖) ?_
    exact ae_restrict_of_ae_restrict_of_subset subset_closure
      ((ae_restrict_iff' measurableSet_closure).mpr
        (Eventually.of_forall fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)))

private lemma w1p0_eq_of_green_diff {m : ℕ}
    (Ωo : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (hΩ_bdd : Bornology.IsBounded (Ωo : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {D : GaussGreenBundle (m + 1)} (hGG : IsGaussGreenBoundaryDomain (Ωo : Set _) D)
    {L : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {h₁ h₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hL : MemLp L 2 (volume.restrict (Ωo : Set _)))
    (hg₁ : MemLp g₁ 2 (volume.restrict (Ωo : Set _)))
    (hgreen₁ : ∀ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ 1 ψ →
      ∫ x in (Ωo : Set _), (L x * ψ x + ⟪g₁ x, gradient ψ x⟫_ℝ) =
        ∫ x, ψ x * h₁ x ∂D.boundaryMeasure)
    (hgreen₂ : ∀ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ 1 ψ →
      ∫ x in (Ωo : Set _), (L x * ψ x + ⟪g₂ x, gradient ψ x⟫_ℝ) =
        ∫ x, ψ x * h₂ x ∂D.boundaryMeasure)
    {w₁ w₂ : TauCeti.W1p volume Ωo 2}
    (hw₁_mem : w₁ ∈ TauCeti.w1p0Submodule volume Ωo 2)
    (hw₂_mem : w₂ ∈ TauCeti.w1p0Submodule volume Ωo 2)
    (hw₁_grad : TauCeti.W1p.gradient w₁ =ᵐ[volume.restrict (Ωo : Set _)] g₁)
    (hw₂_grad : TauCeti.W1p.gradient w₂ =ᵐ[volume.restrict (Ωo : Set _)] g₂) :
    w₁ = w₂ := by
  have hcompl_zero : D.boundaryMeasure (frontier (Ωo : Set _))ᶜ = 0 :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.1
  let w_diff : TauCeti.W1p volume Ωo 2 := w₁ - w₂
  have hw_diff_mem : w_diff ∈ TauCeti.w1p0Submodule volume Ωo 2 :=
    (TauCeti.w1p0Submodule volume Ωo 2).sub_mem hw₁_mem hw₂_mem
  have hgrad_orth : ∀ φ : 𝓓(Ωo, ℝ),
      ⟪TauCeti.W1p.gradient w_diff,
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ)⟫_ℝ = 0 := fun φ ↦ by
    have hφ_cd1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
      φ.contDiff.of_le (by simp)
    have hφ_fr : ∀ x ∈ frontier (Ωo : Set _),
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 :=
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
        (disjoint_frontier_iff_isOpen.mpr Ωo.isOpen).notMem_of_mem_right
          (φ.tsupport_subset hmem) hx
    have hbd₁ :
        ∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x * h₁ x ∂D.boundaryMeasure = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr hcompl_zero] with x hx
      rw [hφ_fr x hx, zero_mul, Pi.zero_apply]
    have hbd₂ :
        ∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x * h₂ x ∂D.boundaryMeasure = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr hcompl_zero] with x hx
      rw [hφ_fr x hx, zero_mul, Pi.zero_apply]
    have hg1 := hgreen₁ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) hφ_cd1
    have hg2 := hgreen₂ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) hφ_cd1
    rw [hbd₁] at hg1
    rw [hbd₂] at hg2
    have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) 2
        (volume.restrict (Ωo : Set _)) :=
      contDiff_memLp_bulk hΩ_bdd hφ_cd1
    have hgφ_mem : MemLp (gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) 2
        (volume.restrict (Ωo : Set _)) :=
      contDiff_gradient_memLp_bulk hΩ_bdd hφ_cd1
    have hi_L : IntegrableOn (fun x ↦ L x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
        (Ωo : Set _) volume := hL.integrable_mul hφ_mem
    have hi_g1 : IntegrableOn (fun x ↦
        ⟪g₁ x, gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ) (Ωo : Set _) volume :=
      hg₁.integrable_inner hgφ_mem
    have hi_g2 : IntegrableOn (fun x ↦
        ⟪g₂ x, gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ) (Ωo : Set _) volume := by
      have hg₂_mem : MemLp g₂ 2 (volume.restrict (Ωo : Set _)) :=
        (Lp.memLp (TauCeti.W1p.gradient w₂)).ae_eq hw₂_grad
      exact hg₂_mem.integrable_inner hgφ_mem
    rw [integral_add hi_L hi_g1] at hg1
    rw [integral_add hi_L hi_g2] at hg2
    have hint_eq : ∫ x in (Ωo : Set _), ⟪TauCeti.W1p.gradient w_diff x,
        gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ = 0 := by
      have hsub : (fun x ↦ ⟪TauCeti.W1p.gradient w_diff x,
            gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ)
          =ᵐ[volume.restrict (Ωo : Set _)]
          fun x ↦ ⟪g₁ x, gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ -
            ⟪g₂ x, gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ := by
        have hgs : (TauCeti.W1p.gradient w_diff :
            EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
            =ᵐ[volume.restrict (Ωo : Set _)]
            fun x ↦ TauCeti.W1p.gradient w₁ x - TauCeti.W1p.gradient w₂ x := by
          dsimp only [w_diff]; rw [TauCeti.W1p.gradient_sub]
          exact Lp.coeFn_sub (TauCeti.W1p.gradient w₁) (TauCeti.W1p.gradient w₂)
        filter_upwards [hgs, hw₁_grad, hw₂_grad] with x hx hx1 hx2
        rw [hx, hx1, hx2, inner_sub_left]
      rw [integral_congr_ae hsub, integral_sub hi_g1 hi_g2]
      linarith
    rw [L2.inner_def, ← hint_eq]
    refine integral_congr_ae ?_
    have hgφ_ae : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ) :
        EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
        =ᵐ[volume.restrict (Ωo : Set _)]
        gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 φ
    filter_upwards [hgφ_ae] with x hxg
    rw [hxg, real_inner_comm]
  let S : Set (TauCeti.W1p volume Ωo 2) :=
    {f | ⟪TauCeti.W1p.gradient w_diff, TauCeti.W1p.gradient f⟫_ℝ = 0}
  have heq_g : (fun f : TauCeti.W1p volume Ωo 2 ↦ TauCeti.W1p.gradient f) =
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ωo) (p := 2)) :=
    funext fun f ↦ (TauCeti.W1p.gradientL_apply f).symm
  have hcont_g : Continuous
      (fun f : TauCeti.W1p volume Ωo 2 ↦ TauCeti.W1p.gradient f) := by
    rw [heq_g]
    exact (TauCeti.W1p.gradientL (mu := volume) (Omega := Ωo) (p := 2)).continuous
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_const.inner hcont_g) continuous_const
  have hS_sub : (TauCeti.w1p0Submodule volume Ωo 2 : Set (TauCeti.W1p volume Ωo 2)) ⊆ S :=
    TauCeti.w1p0Submodule_subset_of_isClosed hS_closed hgrad_orth
  have hself0 : ⟪TauCeti.W1p.gradient w_diff, TauCeti.W1p.gradient w_diff⟫_ℝ = 0 :=
    hS_sub hw_diff_mem
  have hg0 : TauCeti.W1p.gradient w_diff = 0 := inner_self_eq_zero.mp hself0
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR₀ hw_diff_mem
  rw [hg0, norm_zero, mul_zero] at hpoinc
  have hv0 : TauCeti.W1p.value w_diff = 0 := norm_le_zero_iff.mp hpoinc
  have hv0' : TauCeti.W1p.value w_diff = TauCeti.W1p.value 0 :=
    hv0.trans (by rw [← TauCeti.W1p.valueL_apply, map_zero])
  have hg0' : TauCeti.W1p.gradient w_diff = TauCeti.W1p.gradient 0 :=
    hg0.trans (by rw [← TauCeti.W1p.gradientL_apply, map_zero])
  exact sub_eq_zero.mp (TauCeti.W1p.ext hv0' hg0')

/-- **Smooth $C^2(\mathbb{R}^n)$ Dirichlet approximation from global divergence IBP and Green's
first identity.** Given a smooth bounded connected domain $\Omega \subset \mathbb{R}^n$ ($n \ge
1$) with Gauss--Green bundle $D$ and weak data $(u, g, L, h)$ satisfying $(u, g) \in W^{1,2}_0$
(via divergence integration by parts) and Green's first identity for $(g, L, h)$ against all $C^1$
test functions, there exists a sequence $v_k \in C^2(\mathbb{R}^n)$ with $v_k|_{\partial\Omega} =
0$ converging simultaneously in $H^1(\Omega)$, $L^2(\Omega)$ Laplacian, and $L^2(\partial\Omega)$
normal trace to $(u, g, L, h)$. -/
theorem exists_contDiff_two_dirichlet_approx_of_green {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {u L h : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hL : MemLp L 2 (volume.restrict Ω)) (hh : MemLp h 2 D.boundaryMeasure)
    (hibp : ∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
      ∫ x in Ω, u x * fderivDivergence W x = -∫ x in Ω, ⟪g x, W x⟫_ℝ)
    (hgreen : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
      ∫ x in Ω, (L x * ψ x + ⟪g x, gradient ψ x⟫_ℝ) =
        ∫ x, ψ x * h x ∂D.boundaryMeasure) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, ContDiff ℝ 2 (v k)) ∧
      (∀ k, ∀ x ∈ frontier Ω, v k x = 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω, (v k x - u x) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω, ‖gradient (v k) x - g x‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω, (Δ (v k) x - L x) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x,
        (⟪gradient (v k) x, D.outwardNormal x⟫_ℝ - h x) ^ 2 ∂D.boundaryMeasure) atTop (𝓝 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfin_bd : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  have hcompl_zero : D.boundaryMeasure (frontier Ω)ᶜ = 0 :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.1
  have hdiv_thm := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.2
  obtain ⟨ψ, hψ_L2, hψ_lp⟩ :=
    exists_testFunction_seq_tendsto_memLp hΩ.isSmoothBoundedDomain.isOpen hL
  have hsol : ∀ k : ℕ, ∃ v_k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ 2 v_k ∧ (∀ x ∈ frontier Ω, v_k x = 0) ∧ ∀ x ∈ Ω, Δ v_k x = ψ k x :=
    fun k ↦ PaperLib.PDE.exists_contDiff_two_dirichlet_poisson_extension hn hΩ (ψ k)
  choose v hv_cd hv_fr hv_Δ using hsol
  have hw_v_ex : ∀ k : ℕ,
      ∃ w_k : TauCeti.W1p volume ⟨Ω, hΩ.isSmoothBoundedDomain.isOpen⟩ 2,
      w_k ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ.isSmoothBoundedDomain.isOpen⟩ 2 ∧
      TauCeti.W1p.value w_k =ᵐ[volume.restrict Ω] v k ∧
      TauCeti.W1p.gradient w_k =ᵐ[volume.restrict Ω] gradient (v k) := fun k ↦ by
    obtain ⟨w_k, hw_val, hw_grad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
        (mu := volume) (Omega := ⟨Ω, hΩ.isSmoothBoundedDomain.isOpen⟩) (p := 2) isOpen_univ
        ((hv_cd k).of_le one_le_two).contDiffOn hΩ.isSmoothBoundedDomain.isCompact_closure
        subset_closure (subset_univ _)
    exact ⟨w_k, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      hΩ.isBounded (hv_cd k).continuous.continuousOn (hv_fr k) hw_val, hw_val, hw_grad⟩
  choose w_v hw_v_mem hw_v_val hw_v_grad using hw_v_ex
  let b_lp : ℕ → Lp ℝ 2 D.boundaryMeasure := fun k ↦
    (memLp_boundaryNormal hΩ hGG (hv_cd k)).toLp
      (fun x ↦ ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ)
  have hb_lp_ae : ∀ k, (b_lp k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[D.boundaryMeasure]
      fun x ↦ ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ := fun k ↦
    (memLp_boundaryNormal hΩ hGG (hv_cd k)).coeFn_toLp
  obtain ⟨C_bulk, hC_bulk_pos, hbulk_est⟩ :=
    elliptic_h1_energy_le_of_contDiff_two_dirichlet hn hΩ hGG
  obtain ⟨C_tr, hC_tr_pos, htr_est⟩ :=
    boundary_norm_gradient_sq_le_mul_laplacian_sq hn hΩ hGG
  have hdiff_Δ : ∀ j k : ℕ, (∫ x in Ω, Δ (v j - v k) x ^ 2) =
      ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
        TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ ^ 2 := fun j k ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
      TauCeti.testFunctionLp (mu := volume) 2 (ψ k))]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet,
      Lp.coeFn_sub (TauCeti.testFunctionLp (mu := volume) 2 (ψ j))
        (TauCeti.testFunctionLp (mu := volume) 2 (ψ k)),
      TauCeti.testFunctionLp_apply_ae (mu := volume)
        (Omega := ⟨Ω, hΩ.isSmoothBoundedDomain.isOpen⟩) 2 (ψ j),
      TauCeti.testFunctionLp_apply_ae (mu := volume)
        (Omega := ⟨Ω, hΩ.isSmoothBoundedDomain.isOpen⟩) 2 (ψ k)]
      with x hxΩ hx_sub hx_j hx_k
    have hΔ_sub : Δ (v j - v k) x = Δ (v j) x - Δ (v k) x :=
      (hv_cd j).contDiffAt.laplacian_sub (hv_cd k).contDiffAt
    rw [hΔ_sub, hv_Δ j x hxΩ, hv_Δ k x hxΩ, hx_sub, Pi.sub_apply, hx_j, hx_k,
      Real.norm_eq_abs, sq_abs]
  have hw_diff_norm : ∀ j k : ℕ, ‖w_v j - w_v k‖ ^ 2 ≤
      C_bulk * ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
        TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ ^ 2 := fun j k ↦ by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hv_eq : (∫ x in Ω, (TauCeti.W1p.value (w_v j - w_v k) x) ^ 2) =
        ∫ x in Ω, (v j x - v k x) ^ 2 := by
      refine integral_congr_ae ?_
      have hsub_ae := TauCeti.W1p.value_sub_ae (w_v j) (w_v k)
      filter_upwards [hsub_ae, hw_v_val j, hw_v_val k] with x hx hx_j hx_k
      rw [hx, Pi.sub_apply, hx_j, hx_k]
    have hgv_eq : (∫ x in Ω, ‖TauCeti.W1p.gradient (w_v j - w_v k) x‖ ^ 2) =
        ∫ x in Ω, ‖gradient (v j - v k) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      have hsub_ae : (TauCeti.W1p.gradient (w_v j - w_v k) :
          EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) =ᵐ[volume.restrict Ω]
          fun x ↦ TauCeti.W1p.gradient (w_v j) x - TauCeti.W1p.gradient (w_v k) x := by
        rw [TauCeti.W1p.gradient_sub]
        exact Lp.coeFn_sub (TauCeti.W1p.gradient (w_v j)) (TauCeti.W1p.gradient (w_v k))
      filter_upwards [hsub_ae, hw_v_grad j, hw_v_grad k] with x hx hx_j hx_k
      have hg_sub : gradient (v j - v k) x = gradient (v j) x - gradient (v k) x :=
        TauCeti.gradient_sub ((hv_cd j).differentiable (by norm_num) x)
          ((hv_cd k).differentiable (by norm_num) x)
      rw [hx, hx_j, hx_k, hg_sub]
    change (∫ x in Ω, (TauCeti.W1p.value (w_v j - w_v k) x) ^ 2) +
        (∫ x in Ω, ‖TauCeti.W1p.gradient (w_v j - w_v k) x‖ ^ 2) ≤ _
    rw [hv_eq, hgv_eq, ← hdiff_Δ j k]
    exact hbulk_est (v j - v k) ((hv_cd j).sub (hv_cd k)) fun x hx ↦ by
      simp [hv_fr j x hx, hv_fr k x hx]
  have hb_diff_norm : ∀ j k : ℕ, ‖b_lp j - b_lp k‖ ^ 2 ≤
      C_tr * ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
        TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ ^ 2 := fun j k ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq (b_lp j - b_lp k)]
    have hbd_eq : (∫ x, ‖(b_lp j - b_lp k) x‖ ^ 2 ∂D.boundaryMeasure) =
        ∫ x in frontier Ω, ⟪gradient (v j - v k) x, D.outwardNormal x⟫_ℝ ^ 2
          ∂D.boundaryMeasure := by
      rw [← integral_indicator isClosed_frontier.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hcompl_zero, Lp.coeFn_sub (b_lp j) (b_lp k),
        hb_lp_ae j, hb_lp_ae k] with x hx_fr hx hx_j hx_k
      have hg_sub : gradient (v j - v k) x = gradient (v j) x - gradient (v k) x :=
        TauCeti.gradient_sub ((hv_cd j).differentiable (by norm_num) x)
          ((hv_cd k).differentiable (by norm_num) x)
      rw [indicator_of_mem hx_fr, hx, Pi.sub_apply, hx_j, hx_k, hg_sub, inner_sub_left,
        Real.norm_eq_abs, sq_abs]
    rw [hbd_eq, ← hdiff_Δ j k]
    exact htr_est (v j - v k) ((hv_cd j).sub (hv_cd k)) fun x hx ↦ by
      simp [hv_fr j x hx, hv_fr k x hx]
  have hψ_cauchy : CauchySeq (fun k ↦ TauCeti.testFunctionLp (mu := volume) 2 (ψ k)) :=
    hψ_lp.cauchySeq
  have hw_cauchy : CauchySeq w_v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε / Real.sqrt C_bulk := div_pos hε (Real.sqrt_pos.mpr hC_bulk_pos)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hψ_cauchy _ hε'
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hnjk : ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
        TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ < ε / Real.sqrt C_bulk := by
      rw [← dist_eq_norm]; exact hN j hj k hk
    have hsq_le := hw_diff_norm j k
    have hsqrt : ‖w_v j - w_v k‖ ≤ Real.sqrt C_bulk *
        ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
          TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ := by
      calc ‖w_v j - w_v k‖ = Real.sqrt (‖w_v j - w_v k‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (C_bulk * ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
              TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt C_bulk * ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
              TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ := by
            rw [Real.sqrt_mul hC_bulk_pos.le, Real.sqrt_sq (norm_nonneg _)]
    rw [dist_eq_norm]
    calc ‖w_v j - w_v k‖ ≤ Real.sqrt C_bulk *
          ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
            TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ := hsqrt
      _ < Real.sqrt C_bulk * (ε / Real.sqrt C_bulk) :=
          mul_lt_mul_of_pos_left hnjk (Real.sqrt_pos.mpr hC_bulk_pos)
      _ = ε := mul_div_cancel₀ ε (Real.sqrt_pos.mpr hC_bulk_pos).ne'
  have hb_cauchy : CauchySeq b_lp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε / Real.sqrt C_tr := div_pos hε (Real.sqrt_pos.mpr hC_tr_pos)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hψ_cauchy _ hε'
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hnjk : ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
        TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ < ε / Real.sqrt C_tr := by
      rw [← dist_eq_norm]; exact hN j hj k hk
    have hsq_le := hb_diff_norm j k
    have hsqrt : ‖b_lp j - b_lp k‖ ≤ Real.sqrt C_tr *
        ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
          TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ := by
      calc ‖b_lp j - b_lp k‖ = Real.sqrt (‖b_lp j - b_lp k‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (C_tr * ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
              TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt C_tr * ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
              TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ := by
            rw [Real.sqrt_mul hC_tr_pos.le, Real.sqrt_sq (norm_nonneg _)]
    rw [dist_eq_norm]
    calc ‖b_lp j - b_lp k‖ ≤ Real.sqrt C_tr *
          ‖TauCeti.testFunctionLp (mu := volume) 2 (ψ j) -
            TauCeti.testFunctionLp (mu := volume) 2 (ψ k)‖ := hsqrt
      _ < Real.sqrt C_tr * (ε / Real.sqrt C_tr) :=
          mul_lt_mul_of_pos_left hnjk (Real.sqrt_pos.mpr hC_tr_pos)
      _ = ε := mul_div_cancel₀ ε (Real.sqrt_pos.mpr hC_tr_pos).ne'
  obtain ⟨w_inf, hw_inf_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  obtain ⟨b_inf, hb_inf_lim⟩ := cauchySeq_tendsto_of_complete hb_cauchy
  have hw_inf_mem : w_inf ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ.isSmoothBoundedDomain.isOpen⟩ 2 :=
    (TauCeti.w1p0Submodule volume ⟨Ω, hΩ.isSmoothBoundedDomain.isOpen⟩ 2).isClosed.mem_of_tendsto
      hw_inf_lim (Eventually.of_forall hw_v_mem)
  obtain ⟨w, hw_mem, hw_val, hw_grad⟩ :=
    mem_w1p0Submodule_of_div_ibp hΩ.isSmoothBoundedDomain hu hg hibp
  have hw_val_lim :
      Tendsto (fun k ↦ TauCeti.W1p.value (w_v k)) atTop (𝓝 (TauCeti.W1p.value w_inf)) :=
    (TauCeti.W1p.tendsto_iff_value_gradient.mp hw_inf_lim).1
  have hw_grad_lim :
      Tendsto (fun k ↦ TauCeti.W1p.gradient (w_v k)) atTop (𝓝 (TauCeti.W1p.gradient w_inf)) :=
    (TauCeti.W1p.tendsto_iff_value_gradient.mp hw_inf_lim).2
  have hgreen_v : ∀ k : ℕ, ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ 1 φ →
      ∫ x in Ω, (Δ (v k) x * φ x + ⟪gradient (v k) x, gradient φ x⟫_ℝ) =
        ∫ x, φ x * ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure :=
    fun k φ hφ ↦ by
      have hgv_cd : ContDiff ℝ 1 (gradient (v k)) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.contDiff.comp
          ((hv_cd k).fderiv_right (m := 1) (by norm_num))
      let F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
        fun x ↦ φ x • gradient (v k) x
      have hgg := (hdiv_thm F (hφ.smul hgv_cd)).2.2
      have hdiv_F : ∀ x, fderivDivergence F x =
          Δ (v k) x * φ x + ⟪gradient (v k) x, gradient φ x⟫_ℝ := fun x ↦ by
        rw [TauCeti.PDE.fderivDivergence_smul_eq hφ hgv_cd x,
          TauCeti.PDE.fderivDivergence_gradient_eq_laplacian (hv_cd k) x, real_inner_comm]
        ring
      simp_rw [hdiv_F] at hgg
      have hres : D.boundaryMeasure.restrict (frontier Ω) = D.boundaryMeasure :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero)
      rw [hgg, hres]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [F, real_inner_smul_left])
  have hgreen_pass : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ 1 φ →
      ∫ x in Ω, (L x * φ x + ⟪TauCeti.W1p.gradient w_inf x, gradient φ x⟫_ℝ) =
        ∫ x, φ x * b_inf x ∂D.boundaryMeasure := fun φ hφ ↦ by
    let hφ_bulk := contDiff_memLp_bulk hΩ.isBounded hφ
    let hgφ_bulk := contDiff_gradient_memLp_bulk hΩ.isBounded hφ
    let hφ_bd := contDiff_memLp_boundary hΩ hGG hφ
    let φ_lp : Lp ℝ 2 (volume.restrict Ω) := hφ_bulk.toLp φ
    let gφ_lp : Lp (EuclideanSpace ℝ (Fin (m + 1))) 2 (volume.restrict Ω) :=
      hgφ_bulk.toLp (gradient φ)
    let φ_bd_lp : Lp ℝ 2 D.boundaryMeasure := hφ_bd.toLp φ
    have hL_pair : Tendsto (fun k ↦ ⟪TauCeti.testFunctionLp (mu := volume) 2 (ψ k), φ_lp⟫_ℝ)
        atTop (𝓝 ⟪hL.toLp L, φ_lp⟫_ℝ) :=
      (hψ_lp.inner tendsto_const_nhds)
    have hG_pair : Tendsto (fun k ↦ ⟪TauCeti.W1p.gradient (w_v k), gφ_lp⟫_ℝ)
        atTop (𝓝 ⟪TauCeti.W1p.gradient w_inf, gφ_lp⟫_ℝ) :=
      (hw_grad_lim.inner tendsto_const_nhds)
    have hB_pair : Tendsto (fun k ↦ ⟪b_lp k, φ_bd_lp⟫_ℝ) atTop (𝓝 ⟪b_inf, φ_bd_lp⟫_ℝ) :=
      (hb_inf_lim.inner tendsto_const_nhds)
    have hk_eq : ∀ k : ℕ,
        ⟪TauCeti.testFunctionLp (mu := volume) 2 (ψ k), φ_lp⟫_ℝ +
          ⟪TauCeti.W1p.gradient (w_v k), gφ_lp⟫_ℝ = ⟪b_lp k, φ_bd_lp⟫_ℝ := fun k ↦ by
      have h1 : ⟪TauCeti.testFunctionLp (mu := volume) 2 (ψ k), φ_lp⟫_ℝ =
          ∫ x in Ω, Δ (v k) x * φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet,
          TauCeti.testFunctionLp_apply_ae (mu := volume)
            (Omega := ⟨Ω, hΩ.isSmoothBoundedDomain.isOpen⟩) 2 (ψ k),
          hφ_bulk.coeFn_toLp] with x hxΩ hx_ψ hx_φ
        rw [RCLike.inner_apply, conj_trivial, hx_ψ, hx_φ, hv_Δ k x hxΩ, mul_comm]
      have h2 : ⟪TauCeti.W1p.gradient (w_v k), gφ_lp⟫_ℝ =
          ∫ x in Ω, ⟪gradient (v k) x, gradient φ x⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hw_v_grad k, hgφ_bulk.coeFn_toLp] with x hx_g hx_gφ
        rw [hx_g, hx_gφ, real_inner_comm]
      have h3 : ⟪b_lp k, φ_bd_lp⟫_ℝ =
          ∫ x, φ x * ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hb_lp_ae k, hφ_bd.coeFn_toLp] with x hx_b hx_φ
        rw [RCLike.inner_apply, conj_trivial, hx_b, hx_φ]
      have hi1 : IntegrableOn (fun x ↦ Δ (v k) x * φ x) Ω volume := by
        have hcon : Continuous (fun x ↦ Δ (v k) x * φ x) :=
          (hv_cd k).continuous_laplacian.mul hφ.continuous
        exact (hcon.continuousOn.integrableOn_compact
          hΩ.isSmoothBoundedDomain.isCompact_closure).mono_set subset_closure
      have hi2 : IntegrableOn (fun x ↦ ⟪gradient (v k) x, gradient φ x⟫_ℝ) Ω volume := by
        have hgv : Continuous (gradient (v k)) :=
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp
            ((hv_cd k).continuous_fderiv (by norm_num)))
        have hgφ : Continuous (gradient φ) :=
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp
            (hφ.continuous_fderiv one_ne_zero))
        exact ((hgv.inner hgφ).continuousOn.integrableOn_compact
          hΩ.isSmoothBoundedDomain.isCompact_closure).mono_set subset_closure
      rw [h1, h2, h3, ← integral_add hi1 hi2]
      exact hgreen_v k φ hφ
    have hlim_eq : ⟪hL.toLp L, φ_lp⟫_ℝ + ⟪TauCeti.W1p.gradient w_inf, gφ_lp⟫_ℝ =
        ⟪b_inf, φ_bd_lp⟫_ℝ :=
      tendsto_nhds_unique ((hL_pair.add hG_pair).congr fun k ↦ hk_eq k) hB_pair
    have hlhs1 : ⟪hL.toLp L, φ_lp⟫_ℝ = ∫ x in Ω, L x * φ x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hL.coeFn_toLp, hφ_bulk.coeFn_toLp] with x hxL hxφ
      rw [RCLike.inner_apply, conj_trivial, hxL, hxφ, mul_comm]
    have hlhs2 : ⟪TauCeti.W1p.gradient w_inf, gφ_lp⟫_ℝ =
        ∫ x in Ω, ⟪TauCeti.W1p.gradient w_inf x, gradient φ x⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgφ_bulk.coeFn_toLp] with x hxg
      rw [hxg, real_inner_comm]
    have hrhs : ⟪b_inf, φ_bd_lp⟫_ℝ = ∫ x, φ x * b_inf x ∂D.boundaryMeasure := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ_bd.coeFn_toLp] with x hxφ
      rw [RCLike.inner_apply, conj_trivial, hxφ]
    have hi1 : IntegrableOn (fun x ↦ L x * φ x) Ω volume :=
      hL.integrable_mul hφ_bulk
    have hi2 : IntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient w_inf x, gradient φ x⟫_ℝ) Ω volume :=
      (Lp.memLp (TauCeti.W1p.gradient w_inf)).integrable_inner hgφ_bulk
    rw [integral_add hi1 hi2, ← hlhs1, ← hlhs2, hlim_eq, hrhs]
  have hw_eq : w = w_inf :=
    w1p0_eq_of_green_diff ⟨Ω, hΩ.isSmoothBoundedDomain.isOpen⟩ hΩ.isBounded hGG
      hL hg hgreen hgreen_pass hw_mem hw_inf_mem hw_grad EventuallyEq.rfl
  have hb_eq : b_inf = hh.toLp h := by
    let diff_lp : Lp ℝ 2 D.boundaryMeasure := b_inf - hh.toLp h
    have hloc : LocallyIntegrable (diff_lp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        D.boundaryMeasure :=
      ((Lp.memLp diff_lp).integrable one_le_two).locallyIntegrable
    have hzero_int : ∀ ψ_c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContDiff ℝ ∞ ψ_c → HasCompactSupport ψ_c →
        ∫ x, ψ_c x • (diff_lp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x ∂D.boundaryMeasure = 0 :=
      fun ψ_c hψ_cd _ ↦ by
        have h1 := hgreen ψ_c (hψ_cd.of_le (by simp))
        have h2 := hgreen_pass ψ_c (hψ_cd.of_le (by simp))
        have h_lhs_eq : ∫ x in Ω, (L x * ψ_c x + ⟪g x, gradient ψ_c x⟫_ℝ) =
            ∫ x in Ω, (L x * ψ_c x + ⟪TauCeti.W1p.gradient w_inf x, gradient ψ_c x⟫_ℝ) := by
          refine integral_congr_ae ?_
          have hgw : TauCeti.W1p.gradient w_inf =ᵐ[volume.restrict Ω] g := by
            rw [← hw_eq]; exact hw_grad
          filter_upwards [hgw] with x hx; rw [hx]
        have hi1 : Integrable (fun x ↦ ψ_c x * b_inf x) D.boundaryMeasure :=
          (contDiff_memLp_boundary hΩ hGG (hψ_cd.of_le (by simp))).integrable_mul (Lp.memLp b_inf)
        have hi2 : Integrable (fun x ↦ ψ_c x * h x) D.boundaryMeasure :=
          (contDiff_memLp_boundary hΩ hGG (hψ_cd.of_le (by simp))).integrable_mul hh
        have hcongr : ∫ x, ψ_c x •
              (diff_lp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x ∂D.boundaryMeasure =
            ∫ x, (ψ_c x * b_inf x - ψ_c x * h x) ∂D.boundaryMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub b_inf (hh.toLp h), hh.coeFn_toLp] with x hx_sub hx_h
          rw [smul_eq_mul, hx_sub, Pi.sub_apply, hx_h]; ring
        rw [hcongr, integral_sub hi1 hi2]
        linarith
    have hae0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero_int
    have hae0' : (diff_lp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[D.boundaryMeasure]
        ((0 : Lp ℝ 2 D.boundaryMeasure) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
      filter_upwards [hae0, Lp.coeFn_zero ℝ 2 D.boundaryMeasure] with x hx1 hx2
      rw [hx1, hx2, Pi.zero_apply]
    exact sub_eq_zero.mp (Lp.ext hae0')
  refine ⟨v, hv_cd, hv_fr, ?_, ?_, ?_, ?_⟩
  · have hlim_sq : Tendsto (fun k ↦ ‖TauCeti.W1p.value (w_v k) - TauCeti.W1p.value w‖ ^ 2)
        atTop (𝓝 0) := by
      rw [hw_eq]
      have h0 := ((tendsto_iff_norm_sub_tendsto_zero).mp hw_val_lim).pow 2
      simpa using h0
    refine hlim_sq.congr fun k ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value (w_v k) - TauCeti.W1p.value w)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (w_v k)) (TauCeti.W1p.value w),
      hw_v_val k, hw_val] with x hx_sub hxv hxw
    rw [hx_sub, Pi.sub_apply, hxv, hxw, Real.norm_eq_abs, sq_abs]
  · have hlim_sq :
        Tendsto (fun k ↦ ‖TauCeti.W1p.gradient (w_v k) - TauCeti.W1p.gradient w‖ ^ 2)
          atTop (𝓝 0) := by
      rw [hw_eq]
      have h0 := ((tendsto_iff_norm_sub_tendsto_zero).mp hw_grad_lim).pow 2
      simpa using h0
    refine hlim_sq.congr fun k ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient (w_v k) - TauCeti.W1p.gradient w)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (w_v k)) (TauCeti.W1p.gradient w),
      hw_v_grad k, hw_grad] with x hx_sub hxv hxw
    rw [hx_sub, Pi.sub_apply, hxv, hxw]
  · refine hψ_L2.congr fun k ↦ ?_
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    rw [hv_Δ k x hx]
  · have hlim_sq : Tendsto (fun k ↦ ‖b_lp k - hh.toLp h‖ ^ 2) atTop (𝓝 0) := by
      rw [← hb_eq]
      have h0 := ((tendsto_iff_norm_sub_tendsto_zero).mp hb_inf_lim).pow 2
      simpa using h0
    refine hlim_sq.congr fun k ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq (b_lp k - hh.toLp h)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (b_lp k) (hh.toLp h), hb_lp_ae k, hh.coeFn_toLp]
      with x hx_sub hxb hxh
    rw [hx_sub, Pi.sub_apply, hxb, hxh, Real.norm_eq_abs, sq_abs]

/-- **Elliptic $L^2$ and $H^1$ energy bound for weak Green's-identity Dirichlet tuples.** -/
theorem elliptic_h1_energy_le_of_green {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    ∃ C_bulk > 0, ∀ (u L h : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      MemLp u 2 (volume.restrict Ω) → MemLp g 2 (volume.restrict Ω) →
      MemLp L 2 (volume.restrict Ω) → MemLp h 2 D.boundaryMeasure →
      (∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
        ∫ x in Ω, u x * fderivDivergence W x = -∫ x in Ω, ⟪g x, W x⟫_ℝ) →
      (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
        ∫ x in Ω, (L x * ψ x + ⟪g x, gradient ψ x⟫_ℝ) =
          ∫ x, ψ x * h x ∂D.boundaryMeasure) →
      (∫ x in Ω, u x ^ 2) + (∫ x in Ω, ‖g x‖ ^ 2) ≤ C_bulk * (∫ x in Ω, L x ^ 2) := by
  obtain ⟨C_bulk, hC_bulk_pos, hbulk_all⟩ :=
    elliptic_h1_energy_le_of_contDiff_two_dirichlet hn hΩ hGG
  refine ⟨C_bulk, hC_bulk_pos, fun u L h g hu hg hL hh hibp hgreen ↦ ?_⟩
  obtain ⟨v, hv_cd, hv_fr, hv_u, hv_g, hv_L, _⟩ :=
    exists_contDiff_two_dirichlet_approx_of_green hn hΩ hGG hu hg hL hh hibp hgreen
  let E := EuclideanSpace ℝ (Fin n)
  let hv_bulk : ∀ k, MemLp (v k) 2 (volume.restrict Ω) := fun k ↦
    contDiff_memLp_bulk hΩ.isBounded ((hv_cd k).of_le one_le_two)
  let hgv_bulk : ∀ k, MemLp (gradient (v k)) 2 (volume.restrict Ω) := fun k ↦
    contDiff_gradient_memLp_bulk hΩ.isBounded ((hv_cd k).of_le one_le_two)
  let hΔv_bulk : ∀ k, MemLp (Δ (v k)) 2 (volume.restrict Ω) := fun k ↦ by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
    have hcont := (hv_cd k).continuous_laplacian
    rcases (closure Ω).eq_empty_or_nonempty with h_emp | h_ne
    · have hΩe : Ω = ∅ := eq_empty_of_subset subset_closure (by simp [h_emp])
      exact MemLp.of_bound hcont.measurable.aestronglyMeasurable 0 (by simp [hΩe])
    · obtain ⟨x₀, _, hx₀⟩ :=
        hΩ.isSmoothBoundedDomain.isCompact_closure.exists_isMaxOn h_ne hcont.abs.continuousOn
      refine MemLp.of_bound hcont.measurable.aestronglyMeasurable (max 0 |Δ (v k) x₀|) ?_
      exact ae_restrict_of_ae_restrict_of_subset subset_closure
        ((ae_restrict_iff' measurableSet_closure).mpr
          (Eventually.of_forall fun x hx ↦ by
            rw [Real.norm_eq_abs]; exact (hx₀ hx).trans (le_max_right _ _)))
  have hlim_u : Tendsto (fun k ↦ ∫ x in Ω, v k x ^ 2) atTop (𝓝 (∫ x in Ω, u x ^ 2)) := by
    have hnorm : Tendsto (fun k ↦ (hv_bulk k).toLp (v k)) atTop (𝓝 (hu.toLp u)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun k ↦ ‖(hv_bulk k).toLp (v k) - hu.toLp u‖ ^ 2) atTop (𝓝 0) := by
        refine hv_u.congr fun k ↦ ?_
        rw [← Lp.integral_norm_sq_eq_norm_sq ((hv_bulk k).toLp (v k) - hu.toLp u)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hv_bulk k).toLp (v k)) (hu.toLp u),
          (hv_bulk k).coeFn_toLp, hu.coeFn_toLp] with x hx hxv hxu
        rw [hx, Pi.sub_apply, hxv, hxu, Real.norm_eq_abs, sq_abs]
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at h0
      exact h0.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have hnsq : Tendsto (fun k ↦ ‖(hv_bulk k).toLp (v k)‖ ^ 2) atTop (𝓝 (‖hu.toLp u‖ ^ 2)) :=
      ((continuous_norm.tendsto (hu.toLp u)).comp hnorm).pow 2
    have hlhs : ∀ k, ∫ x in Ω, v k x ^ 2 = ‖(hv_bulk k).toLp (v k)‖ ^ 2 := fun k ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq ((hv_bulk k).toLp (v k))]
      refine integral_congr_ae ?_
      filter_upwards [(hv_bulk k).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hrhs : ∫ x in Ω, u x ^ 2 = ‖hu.toLp u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (hu.toLp u)]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [← hrhs] at hnsq
    exact hnsq.congr fun k ↦ (hlhs k).symm
  have hlim_g :
      Tendsto (fun k ↦ ∫ x in Ω, ‖gradient (v k) x‖ ^ 2) atTop (𝓝 (∫ x in Ω, ‖g x‖ ^ 2)) := by
    have hnorm :
        Tendsto (fun k ↦ (hgv_bulk k).toLp (gradient (v k))) atTop (𝓝 (hg.toLp g)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto
          (fun k ↦ ‖(hgv_bulk k).toLp (gradient (v k)) - hg.toLp g‖ ^ 2) atTop (𝓝 0) := by
        refine hv_g.congr fun k ↦ ?_
        rw [← Lp.integral_norm_sq_eq_norm_sq ((hgv_bulk k).toLp (gradient (v k)) - hg.toLp g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hgv_bulk k).toLp (gradient (v k))) (hg.toLp g),
          (hgv_bulk k).coeFn_toLp, hg.coeFn_toLp] with x hx hxv hxg
        rw [hx, Pi.sub_apply, hxv, hxg]
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at h0
      exact h0.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have hnsq : Tendsto (fun k ↦ ‖(hgv_bulk k).toLp (gradient (v k))‖ ^ 2) atTop
        (𝓝 (‖hg.toLp g‖ ^ 2)) :=
      ((continuous_norm.tendsto (hg.toLp g)).comp hnorm).pow 2
    have hlhs : ∀ k,
        ∫ x in Ω, ‖gradient (v k) x‖ ^ 2 = ‖(hgv_bulk k).toLp (gradient (v k))‖ ^ 2 :=
      fun k ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq ((hgv_bulk k).toLp (gradient (v k)))]
        refine integral_congr_ae ?_
        filter_upwards [(hgv_bulk k).coeFn_toLp] with x hx; rw [hx]
    have hrhs : ∫ x in Ω, ‖g x‖ ^ 2 = ‖hg.toLp g‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (hg.toLp g)]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx; rw [hx]
    rw [← hrhs] at hnsq
    exact hnsq.congr fun k ↦ (hlhs k).symm
  have hlim_L : Tendsto (fun k ↦ ∫ x in Ω, Δ (v k) x ^ 2) atTop (𝓝 (∫ x in Ω, L x ^ 2)) := by
    have hnorm : Tendsto (fun k ↦ (hΔv_bulk k).toLp (Δ (v k))) atTop (𝓝 (hL.toLp L)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun k ↦ ‖(hΔv_bulk k).toLp (Δ (v k)) - hL.toLp L‖ ^ 2) atTop (𝓝 0) := by
        refine hv_L.congr fun k ↦ ?_
        rw [← Lp.integral_norm_sq_eq_norm_sq ((hΔv_bulk k).toLp (Δ (v k)) - hL.toLp L)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hΔv_bulk k).toLp (Δ (v k))) (hL.toLp L),
          (hΔv_bulk k).coeFn_toLp, hL.coeFn_toLp] with x hx hxv hxL
        rw [hx, Pi.sub_apply, hxv, hxL, Real.norm_eq_abs, sq_abs]
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at h0
      exact h0.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have hnsq : Tendsto (fun k ↦ ‖(hΔv_bulk k).toLp (Δ (v k))‖ ^ 2) atTop (𝓝 (‖hL.toLp L‖ ^ 2)) :=
      ((continuous_norm.tendsto (hL.toLp L)).comp hnorm).pow 2
    have hlhs : ∀ k, ∫ x in Ω, Δ (v k) x ^ 2 = ‖(hΔv_bulk k).toLp (Δ (v k))‖ ^ 2 := fun k ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq ((hΔv_bulk k).toLp (Δ (v k)))]
      refine integral_congr_ae ?_
      filter_upwards [(hΔv_bulk k).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hrhs : ∫ x in Ω, L x ^ 2 = ‖hL.toLp L‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (hL.toLp L)]
      refine integral_congr_ae ?_
      filter_upwards [hL.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [← hrhs] at hnsq
    exact hnsq.congr fun k ↦ (hlhs k).symm
  exact le_of_tendsto_of_tendsto (hlim_u.add hlim_g) (hlim_L.const_mul C_bulk)
    (Eventually.of_forall fun k ↦ hbulk_all (v k) (hv_cd k) (hv_fr k))

/-- **Global Rellich boundary-trace inequality for weak Green's-identity Dirichlet tuples.** -/
theorem boundary_norm_gradient_sq_le_of_green {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    ∃ C_tr > 0, ∀ (u L h : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      MemLp u 2 (volume.restrict Ω) → MemLp g 2 (volume.restrict Ω) →
      MemLp L 2 (volume.restrict Ω) → MemLp h 2 D.boundaryMeasure →
      (∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
        ∫ x in Ω, u x * fderivDivergence W x = -∫ x in Ω, ⟪g x, W x⟫_ℝ) →
      (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
        ∫ x in Ω, (L x * ψ x + ⟪g x, gradient ψ x⟫_ℝ) =
          ∫ x, ψ x * h x ∂D.boundaryMeasure) →
      (∫ x, h x ^ 2 ∂D.boundaryMeasure) ≤ C_tr * (∫ x in Ω, L x ^ 2) := by
  obtain ⟨C_tr, hC_tr_pos, htr_all⟩ :=
    boundary_norm_gradient_sq_le_mul_laplacian_sq hn hΩ hGG
  have hcompl_zero : D.boundaryMeasure (frontier Ω)ᶜ = 0 :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.1
  refine ⟨C_tr, hC_tr_pos, fun u L h g hu hg hL hh hibp hgreen ↦ ?_⟩
  obtain ⟨v, hv_cd, hv_fr, _, _, hv_L, hv_h⟩ :=
    exists_contDiff_two_dirichlet_approx_of_green hn hΩ hGG hu hg hL hh hibp hgreen
  let hΔv_bulk : ∀ k, MemLp (Δ (v k)) 2 (volume.restrict Ω) := fun k ↦ by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
    have hcont := (hv_cd k).continuous_laplacian
    rcases (closure Ω).eq_empty_or_nonempty with h_emp | h_ne
    · have hΩe : Ω = ∅ := eq_empty_of_subset subset_closure (by simp [h_emp])
      exact MemLp.of_bound hcont.measurable.aestronglyMeasurable 0 (by simp [hΩe])
    · obtain ⟨x₀, _, hx₀⟩ :=
        hΩ.isSmoothBoundedDomain.isCompact_closure.exists_isMaxOn h_ne hcont.abs.continuousOn
      refine MemLp.of_bound hcont.measurable.aestronglyMeasurable (max 0 |Δ (v k) x₀|) ?_
      exact ae_restrict_of_ae_restrict_of_subset subset_closure
        ((ae_restrict_iff' measurableSet_closure).mpr
          (Eventually.of_forall fun x hx ↦ by
            rw [Real.norm_eq_abs]; exact (hx₀ hx).trans (le_max_right _ _)))
  have hlim_h : Tendsto (fun k ↦
      ∫ x, ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure)
      atTop (𝓝 (∫ x, h x ^ 2 ∂D.boundaryMeasure)) := by
    have hnorm : Tendsto (fun k ↦ (memLp_boundaryNormal hΩ hGG (hv_cd k)).toLp
        (fun x ↦ ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ)) atTop (𝓝 (hh.toLp h)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun k ↦ ‖(memLp_boundaryNormal hΩ hGG (hv_cd k)).toLp
          (fun x ↦ ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ) - hh.toLp h‖ ^ 2) atTop (𝓝 0) := by
        refine hv_h.congr fun k ↦ ?_
        rw [← Lp.integral_norm_sq_eq_norm_sq ((memLp_boundaryNormal hΩ hGG (hv_cd k)).toLp
          (fun x ↦ ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ) - hh.toLp h)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((memLp_boundaryNormal hΩ hGG (hv_cd k)).toLp
            (fun x ↦ ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ)) (hh.toLp h),
          (memLp_boundaryNormal hΩ hGG (hv_cd k)).coeFn_toLp, hh.coeFn_toLp]
          with x hx hxv hxh
        rw [hx, Pi.sub_apply, hxv, hxh, Real.norm_eq_abs, sq_abs]
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at h0
      exact h0.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have hnsq : Tendsto (fun k ↦ ‖(memLp_boundaryNormal hΩ hGG (hv_cd k)).toLp
        (fun x ↦ ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ)‖ ^ 2) atTop (𝓝 (‖hh.toLp h‖ ^ 2)) :=
      ((continuous_norm.tendsto (hh.toLp h)).comp hnorm).pow 2
    have hlhs : ∀ k, ∫ x, ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure =
        ‖(memLp_boundaryNormal hΩ hGG (hv_cd k)).toLp
          (fun x ↦ ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ)‖ ^ 2 := fun k ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq ((memLp_boundaryNormal hΩ hGG (hv_cd k)).toLp
        (fun x ↦ ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ))]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_boundaryNormal hΩ hGG (hv_cd k)).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hrhs : ∫ x, h x ^ 2 ∂D.boundaryMeasure = ‖hh.toLp h‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (hh.toLp h)]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [← hrhs] at hnsq
    exact hnsq.congr fun k ↦ (hlhs k).symm
  have hlim_L : Tendsto (fun k ↦ ∫ x in Ω, Δ (v k) x ^ 2) atTop (𝓝 (∫ x in Ω, L x ^ 2)) := by
    have hnorm : Tendsto (fun k ↦ (hΔv_bulk k).toLp (Δ (v k))) atTop (𝓝 (hL.toLp L)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun k ↦ ‖(hΔv_bulk k).toLp (Δ (v k)) - hL.toLp L‖ ^ 2) atTop (𝓝 0) := by
        refine hv_L.congr fun k ↦ ?_
        rw [← Lp.integral_norm_sq_eq_norm_sq ((hΔv_bulk k).toLp (Δ (v k)) - hL.toLp L)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hΔv_bulk k).toLp (Δ (v k))) (hL.toLp L),
          (hΔv_bulk k).coeFn_toLp, hL.coeFn_toLp] with x hx hxv hxL
        rw [hx, Pi.sub_apply, hxv, hxL, Real.norm_eq_abs, sq_abs]
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at h0
      exact h0.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have hnsq : Tendsto (fun k ↦ ‖(hΔv_bulk k).toLp (Δ (v k))‖ ^ 2) atTop (𝓝 (‖hL.toLp L‖ ^ 2)) :=
      ((continuous_norm.tendsto (hL.toLp L)).comp hnorm).pow 2
    have hlhs : ∀ k, ∫ x in Ω, Δ (v k) x ^ 2 = ‖(hΔv_bulk k).toLp (Δ (v k))‖ ^ 2 := fun k ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq ((hΔv_bulk k).toLp (Δ (v k)))]
      refine integral_congr_ae ?_
      filter_upwards [(hΔv_bulk k).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hrhs : ∫ x in Ω, L x ^ 2 = ‖hL.toLp L‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (hL.toLp L)]
      refine integral_congr_ae ?_
      filter_upwards [hL.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [← hrhs] at hnsq
    exact hnsq.congr fun k ↦ (hlhs k).symm
  refine le_of_tendsto_of_tendsto hlim_h (hlim_L.const_mul C_tr) (Eventually.of_forall fun k ↦ ?_)
  calc ∫ x, ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure
      = ∫ x in frontier Ω,
          ⟪gradient (v k) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure := by
        rw [← integral_indicator isClosed_frontier.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr hcompl_zero] with x hx
        rw [indicator_of_mem hx]
    _ ≤ C_tr * (∫ x in Ω, Δ (v k) x ^ 2) := htr_all (v k) (hv_cd k) (hv_fr k)

end DirichletApprox

end ParabolicInverseSource

end
