module

public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.Perron.Poisson
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.MetricSpace.Holder

/-!
# Interior Regularity and Bootstrapping for Poisson and Semilinear Biharmonic Equations

This module develops textbook weak-to-classical interior Poisson regularity, higher-order
Schauder and $C^k$ / $C^\infty$ bootstrapping, and smooth interior regularity for weak and
classical solutions of semilinear biharmonic equations $\Delta^2 u = g \circ u$ on open subsets of
`EuclideanSpace ℝ (Fin (n + 1))`, proved under standard Lean axioms.

## Main declarations

* `InnerProductSpace.weakly_poisson_testFunction_to_contDiffOn_two` and
  `InnerProductSpace.weakly_poisson_to_contDiffOn_two`: weak-to-classical lift upgrading a
  continuous distributional solution of `Δ u = f` with locally `α`-Hölder right-hand side
  (`0 < α < 1`) to a classical `C²` solution.
* `InnerProductSpace.contDiffOn_of_laplacian_holderOnWith`,
  `InnerProductSpace.contDiffOn_add_two_of_iteratedFDeriv_laplacian_holderOnWith`,
  `InnerProductSpace.contDiffOn_add_two_of_contDiffOn_laplacian`, and
  `InnerProductSpace.contDiffOn_top_of_contDiffOn_top_laplacian`: higher-order interior
  Schauder and `C^k` / `C^∞` regularity bootstrap for Poisson's equation.
* `InnerProductSpace.contDiffOn_top_of_biharmonic_eq_comp` and
  `InnerProductSpace.contDiffOn_top_of_weaklyBiharmonic_comp`: `C^∞` interior regularity bootstrap
  for classical and coupled weak solutions of `biharmonic u = g ∘ u`.
* `InnerProductSpace.biharmonic_sin_coord`: explicit smooth sinusoidal biharmonic eigenfunction
  witness on `ℝ^{n+1}`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Theorem 6.17.
* F. Gazzola, H.-C. Grunau, and G. Sweers, *Polyharmonic Boundary Value Problems*, Lecture
  Notes in Mathematics, Vol. 1991, Springer, 2010, Chapter 2.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian LineDeriv MeasureTheory Metric
  PaperLib.Analysis.PDE Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace InnerProductSpace

/-! ### 1. Weak-to-Classical Poisson Lift and Higher-Order Interior Bootstrap -/

section PoissonBootstrap

private lemma liftTestFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V U : Opens E} (hVU : V ≤ U) (ψ : 𝓓(V, ℝ)) :
    ∃ φ : 𝓓(U, ℝ), (φ : E → ℝ) = (ψ : E → ℝ) :=
  ⟨⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩, rfl⟩

private lemma holderOnWith_congr_eqOn {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {K α : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith K α f s) (hfg : EqOn g f s) :
    HolderOnWith K α g s := fun x hx y hy ↦ by
  rw [hfg hx, hfg hy]; exact hf x hx y hy

private lemma holderOnWith_zero_const {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (s : Set X) (c : Y) (α : ℝ≥0) : HolderOnWith 0 α (fun _ : X ↦ c) s :=
  fun _ _ _ _ ↦ by simp

/-- **Weak-to-classical interior lift for Poisson's equation (test-function form).**
If `u` is continuous on an open set `U ⊆ ℝ^{n+1}`, `f` is locally `α`-Hölder on `U` with
`0 < α < 1`, and `∫ u * Δ φ = ∫ f * φ` for every smooth compactly supported test function
`φ ∈ 𝓓(⟨U, hU⟩, ℝ)`, then `u` is of class `C²` on `U` and satisfies `Δ u = f` pointwise on `U`. -/
theorem weakly_poisson_testFunction_to_contDiffOn_two {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {u f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContinuousOn u U)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T)
    (hweak : ∀ φ : 𝓓(⟨U, hU⟩, ℝ),
      ∫ x, u x * Δ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = ∫ x, f x * φ x) :
    ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, Δ u x = f x := by
  have hloc : ∀ x₀ ∈ U, ContDiffAt ℝ 2 u x₀ ∧ Δ u x₀ = f x₀ := by
    intro x₀ hx₀
    obtain ⟨T, hT, K₀, hK₀⟩ := hfH x₀ hx₀
    obtain ⟨r, hr, hrUT⟩ :=
      nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (hU.mem_nhds hx₀) hT)
    have hrU : closedBall x₀ r ⊆ U := hrUT.trans inter_subset_left
    have hrT : closedBall x₀ r ⊆ T := hrUT.trans inter_subset_right
    let B : Set (EuclideanSpace ℝ (Fin (n + 1))) := ball x₀ r
    have hBU : B ⊆ U := ball_subset_closedBall.trans hrU
    have hf_cont_cl : ContinuousOn f (closedBall x₀ r) := (hK₀.continuousOn hα).mono hrT
    have hfb : Bornology.IsBounded (f '' B) :=
      ((isCompact_closedBall x₀ r).image_of_continuousOn hf_cont_cl).isBounded.subset
        (image_mono ball_subset_closedBall)
    obtain ⟨w, hw, -, hΔw⟩ := exists_contDiffOn_continuousOn_closure_laplacian_eq
      hα hα1 isOpen_ball isBounded_ball hfb fun x hx ↦ hfH x (hBU hx)
    let B_op : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨B, isOpen_ball⟩
    have hu_B : ContinuousOn u B := hu.mono hBU
    have hw_c : ContinuousOn w B := hw.continuousOn
    have hdiff_c : ContinuousOn (u - w) B := hu_B.sub hw_c
    have hwh : WeaklyHarmonicOn volume B_op (u - w) := by
      rw [weaklyHarmonicOn_iff]
      refine ⟨hdiff_c.locallyIntegrableOn isOpen_ball.measurableSet, fun ψ ↦ ?_⟩
      obtain ⟨φ, hφψ⟩ := liftTestFunction (U := ⟨U, hU⟩) hBU ψ
      have hts_Δ : tsupport (Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) ⊆ B :=
        (tsupport_laplacian_subset _).trans ψ.tsupport_subset
      have hc_Δ : HasCompactSupport (Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
        ψ.hasCompactSupport.laplacian
      have hcd_Δ : ContDiff ℝ ∞ (Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
        ψ.contDiff.laplacian (by simp)
      have hint_u : Integrable (fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • u x) :=
        (hcd_Δ.continuous.continuousOn.smul (hu_B.mono hts_Δ)).integrableOn_compact hc_Δ
          |>.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport hx]
      have hint_w : Integrable (fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • w x) :=
        (hcd_Δ.continuous.continuousOn.smul (hw_c.mono hts_Δ)).integrableOn_compact hc_Δ
          |>.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport hx]
      have h_ibp_w := hw.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
      have h_rhs_eq : ∫ x, (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • Δ w x =
          ∫ x, f x * ψ x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        · simp only [smul_eq_mul, hΔw x (ψ.tsupport_subset hx), mul_comm]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have h_u_eq : ∫ x, Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • u x =
          ∫ x, f x * ψ x := by
        have h1 := hweak φ
        simp only [hφψ] at h1
        simpa only [smul_eq_mul, mul_comm] using h1
      have hsub : (fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • (u - w) x) =
          fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • u x -
            Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • w x := by
        funext x; simp [Pi.sub_apply, smul_eq_mul, mul_sub]
      rw [hsub, integral_sub hint_u hint_w, h_u_eq, h_ibp_w, h_rhs_eq, sub_self]
    have hharm : HarmonicOnNhd (u - w) B :=
      (harmonicOnNhd_iff_weaklyHarmonicOn hdiff_c).2 hwh
    have hx₀B : x₀ ∈ B := mem_ball_self hr
    have hu_eq : u = w + (u - w) := by funext y; simp
    have hw_at : ContDiffAt ℝ 2 w x₀ := hw.contDiffAt (isOpen_ball.mem_nhds hx₀B)
    have hh_at : ContDiffAt ℝ 2 (u - w) x₀ := (hharm x₀ hx₀B).1
    exact ⟨hu_eq ▸ hw_at.add hh_at, by
      rw [hu_eq, hw_at.laplacian_add hh_at, hΔw x₀ hx₀B,
        (hharm x₀ hx₀B).2.self_of_nhds, Pi.zero_apply, add_zero]⟩
  exact ⟨fun x hx ↦ (hloc x hx).1.contDiffWithinAt, fun x hx ↦ (hloc x hx).2⟩

/-- **Weak-to-classical interior lift for Poisson's equation.**
If `u` is continuous on an open set `U ⊆ ℝ^{n+1}`, `f` is locally `α`-Hölder on `U` with
`0 < α < 1`, and `∫ u * Δ φ = ∫ f * φ` for every smooth compactly supported function `φ`
with `tsupport φ ⊆ U`, then `u` is of class `C²` on `U` and `Δ u = f` pointwise on `U`. -/
theorem weakly_poisson_to_contDiffOn_two {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {u f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContinuousOn u U)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * Δ φ x = ∫ x, f x * φ x) :
    ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, Δ u x = f x :=
  weakly_poisson_testFunction_to_contDiffOn_two hU hu hα hα1 hfH fun φ ↦
    hweak φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset

/-- **Classical `C^{2, α}` regularity for weak Poisson solutions.**
A continuous distributional solution of `Δ u = f` on an open set `U ⊆ ℝ^{n+1}` with locally
`α`-Hölder right-hand side (`0 < α < 1`) is `C²` on `U`, satisfies `Δ u = f` pointwise on `U`,
and has locally `α`-Hölder second derivative `iteratedFDeriv ℝ 2 u` on `U`. -/
theorem contDiffOn_of_laplacian_holderOnWith {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {u f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContinuousOn u U)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * Δ φ x = ∫ x, f x * φ x) :
    ContDiffOn ℝ 2 u U ∧ (∀ x ∈ U, Δ u x = f x) ∧
      ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) T := by
  obtain ⟨hu2, hΔ⟩ := weakly_poisson_to_contDiffOn_two hU hu hα hα1 hfH hweak
  refine ⟨hu2, hΔ, fun x hx ↦
    exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian hα1 hU hu2 (fun y hy ↦ ?_) hx⟩
  obtain ⟨T, hT, K, hK⟩ := hfH y hy
  refine ⟨T ∩ U, Filter.inter_mem hT (hU.mem_nhds hy), K, fun a ha b hb ↦ ?_⟩
  rw [hΔ a ha.2, hΔ b hb.2]; exact hK a ha.1 b hb.1

private lemma localHolder_of_contDiffOn_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {g : E → F} (hg : ContDiffOn ℝ 1 g U)
    {α : ℝ≥0} (hα1 : α ≤ 1) {x : E} (hx : x ∈ U) :
    ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α g T := by
  have hcd : ContDiffAt ℝ 1 g x := hg.contDiffAt (hU.mem_nhds hx)
  obtain ⟨T₁, hT₁, hLip⟩ :=
    hcd.exists_lipschitzOnWith_of_nnNorm_lt (‖fderiv ℝ g x‖₊ + 1) (lt_add_one _)
  obtain ⟨r, hr, hrUT⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (hU.mem_nhds hx) hT₁)
  have hrU : closedBall x r ⊆ U := hrUT.trans inter_subset_left
  have hrT : closedBall x r ⊆ T₁ := hrUT.trans inter_subset_right
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall x r).exists_bound_of_continuousOn (hg.continuousOn.mono hrU)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  refine ⟨closedBall x r, closedBall_mem_nhds x hr, _,
    (hLip.mono hrT).holderOnWith_of_norm_le (M := M.toNNReal) (fun y hy ↦ ?_) hα1⟩
  rw [Real.coe_toNNReal _ hM0]; exact hM y hy

private lemma holderOnWith_clm_comp {X Y Z : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) {C α : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C α f s) :
    HolderOnWith (‖L‖₊ * C) α (fun x ↦ L (f x)) s :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [dist_eq_norm, ← map_sub]
    calc ‖L (f x - f y)‖ ≤ ‖L‖ * ‖f x - f y‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (C * dist x y ^ (α : ℝ)) := by
          gcongr; simpa only [dist_eq_norm] using hf.dist_le hx hy
      _ = ((‖L‖₊ * C : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

private lemma integral_fderiv_apply_mul_testFunction {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (φ : 𝓓(⟨U, hU⟩, ℝ)) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x, fderiv ℝ g x v * φ x =
      -∫ x, g x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x v := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨U, hU⟩
  have hfg : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx ↦
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hwf : HasWeakFDerivOn volume Ω g (fderiv ℝ g) :=
    hasWeakFDerivOn_of_differentiableOn (hfg.locallyIntegrableOn hU.measurableSet) hdiff
  have hibp := (hwf.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have h1 : (fun x ↦ fderiv ℝ g x v * φ x) =
      fun x ↦ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • fderiv ℝ g x v := by
    funext x; simp [smul_eq_mul, mul_comm]
  have h2 : (fun x ↦ g x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x v) =
      fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x v • g x := by
    funext x
    rw [← TestFunction.lineDerivOp_apply_eq_fderiv φ v x, TestFunction.lineDerivOp_apply]
    simp [smul_eq_mul, mul_comm]
  rw [h1, h2, hibp, neg_neg]

private lemma clm_eq_sum_apply_innerSL {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :
    L = ∑ i : Fin (n + 1),
      L (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) •
        innerSL ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  ext w
  conv_lhs => rw [← b.sum_repr w]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, innerSL_apply_apply, b.repr_apply_apply, real_inner_comm]
  ring

/-- **Higher-order interior Schauder regularity bootstrap for Poisson's equation.**
If `u ∈ C²(U)` on an open set `U ⊆ ℝ^{n+1}`, `Δ u ∈ C^k(U)`, and `iteratedFDeriv ℝ k (Δ u)` is
locally `α`-Hölder on `U` (`0 < α < 1`), then `u ∈ C^{k+2}(U)` and `iteratedFDeriv ℝ (k + 2) u`
is locally `α`-Hölder on `U`. -/
theorem contDiffOn_add_two_of_iteratedFDeriv_laplacian_holderOnWith {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∀ (k : ℕ) {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      ContDiffOn ℝ 2 u U → ContDiffOn ℝ k (Δ u) U →
      (∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k (Δ u)) T) →
      ContDiffOn ℝ (k + 2 : ℕ) u U ∧
        ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (k + 2) u) T
  | 0, u, hu2, _, hΔH => by
      refine ⟨hu2, fun x hx ↦
        exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian hα1 hU hu2
          (fun y hy ↦ ?_) hx⟩
      obtain ⟨T, hT, K, hK⟩ := hΔH y hy
      let iso0 := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ
      refine ⟨T, hT, K, ?_⟩
      have heq : Δ u = iso0 ∘ iteratedFDeriv ℝ 0 (Δ u) := by
        funext z; simp [iso0, iteratedFDeriv_zero_eq_comp]
      rw [heq]; exact iso0.isometry.comp_holderOnWith hK
  | k + 1, u, hu2, hΔk1, hΔH => by
      let E := EuclideanSpace ℝ (Fin (n + 1))
      let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
      let v : Fin (n + 1) → E → ℝ := fun i x ↦ fderiv ℝ u x (b i)
      let f : Fin (n + 1) → E → ℝ := fun i x ↦ fderiv ℝ (Δ u) x (b i)
      have hv_c1 : ∀ i, ContDiffOn ℝ 1 (v i) U := fun i ↦
        (hu2.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
      have hf_ck : ∀ i, ContDiffOn ℝ k (f i) U := fun i ↦
        (hΔk1.fderiv_of_isOpen hU (by norm_cast)).clm_apply contDiffOn_const
      have hf_DkH : ∀ i, ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
          HolderOnWith K α (iteratedFDeriv ℝ k (f i)) T := by
        intro i x hx
        obtain ⟨T, hT, K, hK⟩ := hΔH x hx
        let evL : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b i)
        let cur := continuousMultilinearCurryRightEquiv' ℝ k E ℝ
        let L : (E [×(k + 1)]→L[ℝ] ℝ) →L[ℝ] (E [×k]→L[ℝ] ℝ) :=
          (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E)
            (E →L[ℝ] ℝ) ℝ evL).comp cur.toContinuousLinearEquiv.toContinuousLinearMap
        refine ⟨T ∩ U, Filter.inter_mem hT (hU.mem_nhds hx), ‖L‖₊ * K, ?_⟩
        have hEqOn : EqOn (iteratedFDeriv ℝ k (f i))
            (fun y ↦ L (iteratedFDeriv ℝ (k + 1) (Δ u) y)) (T ∩ U) := by
          intro y hy
          have hcd_fderiv : ContDiffAt ℝ k (fderiv ℝ (Δ u)) y :=
            (hΔk1.fderiv_of_isOpen hU (by norm_cast)).contDiffAt (hU.mem_nhds hy.2)
          have h1 : iteratedFDeriv ℝ k (f i) y =
              evL.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ (Δ u)) y) := by
            change iteratedFDeriv ℝ k (⇑evL ∘ fderiv ℝ (Δ u)) y = _
            exact evL.iteratedFDeriv_comp_left hcd_fderiv le_rfl
          have h2 : cur (iteratedFDeriv ℝ (k + 1) (Δ u) y) =
              iteratedFDeriv ℝ k (fderiv ℝ (Δ u)) y := by
            rw [iteratedFDeriv_succ_eq_comp_right]; simp [cur]
          simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv, h1, ← h2,
            ContinuousLinearMap.compContinuousMultilinearMapL_apply]
        exact holderOnWith_congr_eqOn (holderOnWith_clm_comp L (hK.mono inter_subset_left)) hEqOn
      have hf_H : ∀ i, ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (f i) T := by
        intro i x hx
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · obtain ⟨T, hT, K, hK⟩ := hf_DkH i x hx
          let iso0 := continuousMultilinearCurryFin0 ℝ E ℝ
          refine ⟨T, hT, K, ?_⟩
          have heq : f i = iso0 ∘ iteratedFDeriv ℝ 0 (f i) := by
            funext z; simp [iso0, iteratedFDeriv_zero_eq_comp]
          rw [heq]; exact iso0.isometry.comp_holderOnWith hK
        · exact localHolder_of_contDiffOn_one hU
            ((hf_ck i).of_le (by exact_mod_cast hkpos)) hα1.le hx
      have hv_sol : ∀ i, ContDiffOn ℝ 2 (v i) U ∧ ∀ x ∈ U, Δ (v i) x = f i x := by
        intro i
        refine weakly_poisson_testFunction_to_contDiffOn_two hU (hv_c1 i).continuousOn
          hα hα1 (hf_H i) fun φ ↦ ?_
        let ψ_Δ : 𝓓(⟨U, hU⟩, ℝ) := laplacianCLM ℝ E 𝓓(⟨U, hU⟩, ℝ) φ
        let ψ_i : 𝓓(⟨U, hU⟩, ℝ) := ∂_{b i} φ
        have hψ_Δ_coe : (ψ_Δ : E → ℝ) = Δ (φ : E → ℝ) :=
          funext (TestFunction.laplacianCLM_apply φ)
        have h_step1 : ∫ x, v i x * Δ (φ : E → ℝ) x =
            -∫ x, u x * fderiv ℝ (Δ (φ : E → ℝ)) x (b i) := by
          have h := integral_fderiv_apply_mul_testFunction hU (hu2.of_le one_le_two) ψ_Δ (b i)
          rwa [hψ_Δ_coe] at h
        have h_comm : ∀ x, fderiv ℝ (Δ (φ : E → ℝ)) x (b i) = Δ (ψ_i : E → ℝ) x := by
          intro x
          have hc := congrArg (fun η : 𝓓(⟨U, hU⟩, ℝ) ↦ (η : E → ℝ) x)
            (TestFunction.lineDerivOp_laplacianCLM φ (b i))
          simp only [TestFunction.lineDerivOp_apply_eq_fderiv,
            TestFunction.laplacianCLM_apply] at hc
          change fderiv ℝ (ψ_Δ : E → ℝ) x (b i) = Δ (ψ_i : E → ℝ) x at hc
          rwa [hψ_Δ_coe] at hc
        have h_step2 : ∫ x, u x * Δ (ψ_i : E → ℝ) x = ∫ x, Δ u x * (ψ_i : E → ℝ) x := by
          have h := hu2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ_i
          simpa only [smul_eq_mul, mul_comm] using h
        have h_step3 : -∫ x, Δ u x * (ψ_i : E → ℝ) x = ∫ x, f i x * φ x := by
          have hΔ_c1 : ContDiffOn ℝ 1 (Δ u) U := hΔk1.of_le (by norm_cast; omega)
          have h := integral_fderiv_apply_mul_testFunction hU hΔ_c1 φ (b i)
          have hψ : ∀ x, (ψ_i : E → ℝ) x = fderiv ℝ (φ : E → ℝ) x (b i) :=
            TestFunction.lineDerivOp_apply_eq_fderiv φ (b i)
          simp_rw [hψ]; linarith
        simp_rw [h_comm] at h_step1
        rw [h_step1, h_step2, h_step3]
      have hv_ih : ∀ i, ContDiffOn ℝ (k + 2 : ℕ) (v i) U ∧
          ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (k + 2) (v i)) T := by
        intro i
        have hΔvi_eq : EqOn (Δ (v i)) (f i) U := (hv_sol i).2
        have hΔvi_ck : ContDiffOn ℝ k (Δ (v i)) U := (hf_ck i).congr hΔvi_eq
        have hΔvi_H : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
            HolderOnWith K α (iteratedFDeriv ℝ k (Δ (v i))) T := by
          intro x hx
          obtain ⟨T, hT, K, hK⟩ := hf_DkH i x hx
          refine ⟨T ∩ U, Filter.inter_mem hT (hU.mem_nhds hx), K,
            holderOnWith_congr_eqOn (hK.mono inter_subset_left) fun y hy ↦ ?_⟩
          exact ((Filter.eventuallyEq_of_mem (hU.mem_nhds hy.2) hΔvi_eq).iteratedFDeriv ℝ k
            ).eq_of_nhds
        exact contDiffOn_add_two_of_iteratedFDeriv_laplacian_holderOnWith
          hU hα hα1 k (hv_sol i).1 hΔvi_ck hΔvi_H
      let S : Fin (n + 1) → ℝ →L[ℝ] (E →L[ℝ] ℝ) :=
        fun i ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (innerSL ℝ (b i))
      have hfderiv_eq : fderiv ℝ u = fun x ↦ ∑ i : Fin (n + 1), S i (v i x) :=
        funext fun x ↦ clm_eq_sum_apply_innerSL (fderiv ℝ u x)
      have hfderiv_ck2 : ContDiffOn ℝ (k + 2 : ℕ) (fderiv ℝ u) U := by
        rw [hfderiv_eq]
        exact ContDiffOn.sum fun i _ ↦ (S i).contDiff.comp_contDiffOn (hv_ih i).1
      have hu_ck3 : ContDiffOn ℝ ((k + 1) + 2 : ℕ) u U := by
        change ContDiffOn ℝ ((k + 2 : ℕ) + 1) u U
        rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
        exact ⟨(hu2.of_le (by norm_num)).differentiableOn one_ne_zero,
          fun h ↦ by simp at h, hfderiv_ck2⟩
      refine ⟨hu_ck3, fun x hx ↦ ?_⟩
      choose T_i hT_i K_i hK_i using fun i ↦ (hv_ih i).2 x hx
      let T_all : Set E := U ∩ ⋂ i : Fin (n + 1), T_i i
      have hT_all : T_all ∈ 𝓝 x :=
        Filter.inter_mem (hU.mem_nhds hx) (Filter.iInter_mem.2 hT_i)
      let cur_inv := (continuousMultilinearCurryRightEquiv' ℝ (k + 2) E ℝ).symm
      let M_i : Fin (n + 1) → (E [×(k + 2)]→L[ℝ] ℝ) →L[ℝ] (E [×((k + 1) + 2)]→L[ℝ] ℝ) :=
        fun i ↦ cur_inv.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (k + 2) ↦ E)
            ℝ (E →L[ℝ] ℝ) (S i))
      have hsum_H : HolderOnWith (∑ i : Fin (n + 1), ‖M_i i‖₊ * K_i i) α
          (fun y ↦ ∑ i : Fin (n + 1), M_i i (iteratedFDeriv ℝ (k + 2) (v i) y)) T_all := by
        have hind : ∀ s : Finset (Fin (n + 1)),
            HolderOnWith (∑ i ∈ s, ‖M_i i‖₊ * K_i i) α
              (fun y ↦ ∑ i ∈ s, M_i i (iteratedFDeriv ℝ (k + 2) (v i) y)) T_all := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simpa using holderOnWith_zero_const T_all (0 : E [×((k + 1) + 2)]→L[ℝ] ℝ) α
          | cons a s ha ih =>
              simp only [Finset.sum_cons]
              exact (holderOnWith_clm_comp (M_i a)
                ((hK_i a).mono (inter_subset_right.trans (iInter_subset _ a)))).add ih
        exact hind Finset.univ
      refine ⟨T_all, hT_all, _, holderOnWith_congr_eqOn hsum_H fun y hy ↦ ?_⟩
      have hyU : y ∈ U := hy.1
      have h1 : iteratedFDeriv ℝ ((k + 2) + 1) u y =
          cur_inv (iteratedFDeriv ℝ (k + 2) (fderiv ℝ u) y) := by
        rw [iteratedFDeriv_succ_eq_comp_right]; rfl
      have h2 : iteratedFDeriv ℝ (k + 2) (fderiv ℝ u) y =
          ∑ i : Fin (n + 1), (S i).compContinuousMultilinearMap
            (iteratedFDeriv ℝ (k + 2) (v i) y) := by
        rw [hfderiv_eq]
        have hsum_diff : ∀ s : Finset (Fin (n + 1)),
            iteratedFDeriv ℝ (k + 2) (fun z ↦ ∑ i ∈ s, S i (v i z)) y =
              ∑ i ∈ s, (S i).compContinuousMultilinearMap
                (iteratedFDeriv ℝ (k + 2) (v i) y) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [iteratedFDeriv_const_of_ne (by omega : k + 2 ≠ 0)]
          | cons a s ha ih =>
              simp only [Finset.sum_cons]
              have hca : ContDiffAt ℝ (k + 2 : ℕ) (⇑(S a) ∘ v a) y :=
                (S a).contDiff.contDiffAt.comp y (((hv_ih a).1).contDiffAt (hU.mem_nhds hyU))
              have hcs : ContDiffAt ℝ (k + 2 : ℕ) (fun z ↦ ∑ i ∈ s, S i (v i z)) y :=
                ContDiffAt.sum fun i _ ↦
                  (S i).contDiff.contDiffAt.comp y (((hv_ih i).1).contDiffAt (hU.mem_nhds hyU))
              have hadd : (fun z ↦ S a (v a z) + ∑ i ∈ s, S i (v i z)) =
                  (⇑(S a) ∘ v a) + (fun z ↦ ∑ i ∈ s, S i (v i z)) := rfl
              rw [hadd, iteratedFDeriv_add_apply hca hcs,
                (S a).iteratedFDeriv_comp_left
                  (((hv_ih a).1).contDiffAt (hU.mem_nhds hyU)) le_rfl, ih]
        exact hsum_diff Finset.univ
      change iteratedFDeriv ℝ ((k + 2) + 1) u y = _
      rw [h1, h2, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [M_i]

/-- **Higher-order `C^k` interior bootstrap for Poisson's equation.**
If `u ∈ C²(U)` on an open set `U ⊆ ℝ^{n+1}` and `Δ u ∈ C^{k+1}(U)`, then `u ∈ C^{k+2}(U)`. -/
theorem contDiffOn_add_two_of_contDiffOn_laplacian {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hΔ : ContDiffOn ℝ (k + 1 : ℕ) (Δ u) U) :
    ContDiffOn ℝ (k + 2 : ℕ) u U := by
  have hDk_c1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ k (Δ u)) U := fun x hx ↦
    ((hΔ.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := 1)
      (by norm_cast; omega)).contDiffWithinAt
  exact (contDiffOn_add_two_of_iteratedFDeriv_laplacian_holderOnWith hU
    (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) k hu
    (hΔ.of_le (by norm_cast; omega))
    (fun x hx ↦ localHolder_of_contDiffOn_one hU hDk_c1 (by norm_num) hx)).1

/-- **Smooth (`C^∞`) interior bootstrap for Poisson's equation.**
If `u ∈ C²(U)` on an open set `U ⊆ ℝ^{n+1}` and `Δ u ∈ C^∞(U)`, then `u ∈ C^∞(U)`. -/
theorem contDiffOn_top_of_contDiffOn_top_laplacian {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hΔ : ContDiffOn ℝ ∞ (Δ u) U) :
    ContDiffOn ℝ ∞ u U := by
  rw [contDiffOn_infty]
  exact fun m ↦ (contDiffOn_add_two_of_contDiffOn_laplacian hU (k := m) hu
    (hΔ.of_le (by simp))).of_le (by norm_cast; omega)

end PoissonBootstrap

/-! ### 2. Weak and Classical Nonlinear Biharmonic Bootstrapping -/

section NonlinearBiharmonicBootstrap

private lemma contDiffOn_laplacian_two_of_four {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContDiffOn ℝ 4 u U) :
    ContDiffOn ℝ 2 (Δ u) U := by
  intro x hx
  have h4 : ContDiffAt ℝ 4 u x := hu.contDiffAt (hU.mem_nhds hx)
  have hEq : Δ u =ᶠ[𝓝 x] fun y ↦ ∑ j : Fin (n + 1), partialDeriv j (partialDeriv j u) y := by
    filter_upwards [h4.eventually (by simp)] with y hy
    exact laplacian_eq_sum_partialDeriv_of_contDiffAt (hy.of_le (by norm_num))
  exact ((ContDiffAt.sum fun j _ ↦
    ContDiffAt.partialDeriv (ContDiffAt.partialDeriv h4 (m := 3) (by norm_num) j) (m := 2)
      (by norm_num) j).congr_of_eventuallyEq hEq).contDiffWithinAt

private lemma coupled_biharmonic_contDiffOn_infty {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {V : Set ℝ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g V)
    {u W : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu2 : ContDiffOn ℝ 2 u U) (hW2 : ContDiffOn ℝ 2 W U)
    (huV : ∀ x ∈ U, u x ∈ V)
    (hΔu : ∀ x ∈ U, Δ u x = W x) (hΔW : ∀ x ∈ U, Δ W x = g (u x)) :
    ContDiffOn ℝ ∞ u U := by
  have hind : ∀ m : ℕ, ContDiffOn ℝ (m + 2 : ℕ) u U ∧ ContDiffOn ℝ (m + 2 : ℕ) W U := by
    intro m
    induction m with
    | zero => exact ⟨hu2, hW2⟩
    | succ m ih =>
        have hu_next : ContDiffOn ℝ ((m + 1) + 2 : ℕ) u U :=
          contDiffOn_add_two_of_contDiffOn_laplacian hU hu2 (ih.2.congr hΔu)
        have hgu_m : ContDiffOn ℝ ((m + 1) + 2 : ℕ) (g ∘ u) U :=
          (hg.of_le (by simp)).comp hu_next huV
        have hW_next : ContDiffOn ℝ ((m + 1) + 2 : ℕ) W U :=
          contDiffOn_add_two_of_contDiffOn_laplacian hU hW2
            ((hgu_m.of_le (by norm_cast; omega)).congr hΔW)
        exact ⟨hu_next, hW_next⟩
  rw [contDiffOn_infty]
  exact fun m ↦ (hind m).1.of_le (by norm_cast; omega)

/-- **Smooth interior regularity for classical semilinear biharmonic solutions.**
If `u ∈ C⁴(U)` on an open set `U ⊆ ℝ^{n+1}` takes values in an open set `V ⊆ ℝ`, `g ∈ C^∞(V)`,
and `biharmonic u x = g (u x)` for every `x ∈ U`, then `u ∈ C^∞(U)`. -/
theorem contDiffOn_top_of_biharmonic_eq_comp {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {V : Set ℝ} (_hV : IsOpen V) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g V)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContDiffOn ℝ 4 u U)
    (huV : ∀ x ∈ U, u x ∈ V) (heq : ∀ x ∈ U, biharmonic u x = g (u x)) :
    ContDiffOn ℝ ∞ u U :=
  coupled_biharmonic_contDiffOn_infty hU hg (hu.of_le (by norm_num))
    (contDiffOn_laplacian_two_of_four hU hu) huV (fun _ _ ↦ rfl)
    fun x hx ↦ by rw [← biharmonic_apply, heq x hx]

/-- **Smooth interior regularity for coupled weak semilinear biharmonic solutions.**
Suppose `U ⊆ ℝ^{n+1}` and `V ⊆ ℝ` are open, `g ∈ C^∞(V)`, `u` is locally `α`-Hölder on `U`
(`0 < α < 1`) with `u x ∈ V` for all `x ∈ U`, and `W ∈ L¹_{loc}(U)` satisfies
`∫ u * Δ φ = ∫ W * φ` and `∫ W * Δ φ = ∫ g (u x) * φ` for every smooth compactly supported
`φ` with `tsupport φ ⊆ U`. Then `u ∈ C^∞(U)` and `biharmonic u x = g (u x)` for all `x ∈ U`. -/
theorem contDiffOn_top_of_weaklyBiharmonic_comp {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {V : Set ℝ} (hV : IsOpen V) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g V)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (huH : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α u T)
    (huV : ∀ x ∈ U, u x ∈ V)
    {W : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hW : LocallyIntegrableOn W U volume)
    (hweak_u : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * Δ φ x = ∫ x, W x * φ x)
    (hweak_W : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, W x * Δ φ x = ∫ x, g (u x) * φ x) :
    ContDiffOn ℝ ∞ u U ∧ ∀ x ∈ U, biharmonic u x = g (u x) := by
  have hu_cont : ContinuousOn u U := fun x hx ↦ by
    obtain ⟨T, hT, K, hK⟩ := huH x hx
    exact ((hK.continuousOn hα).continuousAt hT).continuousWithinAt
  have hgu_H : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (g ∘ u) T := by
    intro x hx
    have hg_at : ContDiffAt ℝ 1 g (u x) :=
      (hg.of_le (by simp)).contDiffAt (hV.mem_nhds (huV x hx))
    obtain ⟨S, hS, hLip_g⟩ :=
      hg_at.exists_lipschitzOnWith_of_nnNorm_lt (‖fderiv ℝ g (u x)‖₊ + 1) (lt_add_one _)
    obtain ⟨T₁, hT₁, K, hK⟩ := huH x hx
    have hpre : u ⁻¹' S ∈ 𝓝 x := (hu_cont.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds hS
    refine ⟨T₁ ∩ u ⁻¹' S, Filter.inter_mem hT₁ hpre,
      (‖fderiv ℝ g (u x)‖₊ + 1) * K, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    calc dist (g (u y)) (g (u z))
        ≤ (‖fderiv ℝ g (u x)‖₊ + 1 : ℝ≥0) * dist (u y) (u z) :=
          hLip_g.dist_le_mul (u y) hy.2 (u z) hz.2
      _ ≤ (‖fderiv ℝ g (u x)‖₊ + 1 : ℝ≥0) * (K * dist y z ^ (α : ℝ)) := by
          gcongr; exact hK.dist_le hy.1 hz.1
      _ = (((‖fderiv ℝ g (u x)‖₊ + 1) * K : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by push_cast; ring
  have hloc : ∀ x₀ ∈ U, ContDiffAt ℝ ∞ u x₀ ∧ biharmonic u x₀ = g (u x₀) := by
    intro x₀ hx₀
    obtain ⟨T, hT, K₀, hK₀⟩ := hgu_H x₀ hx₀
    obtain ⟨r, hr, hrUT⟩ :=
      nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (hU.mem_nhds hx₀) hT)
    have hrU : closedBall x₀ r ⊆ U := hrUT.trans inter_subset_left
    have hrT : closedBall x₀ r ⊆ T := hrUT.trans inter_subset_right
    let B : Set (EuclideanSpace ℝ (Fin (n + 1))) := ball x₀ r
    have hBU : B ⊆ U := ball_subset_closedBall.trans hrU
    have hgu_bdd : Bornology.IsBounded ((g ∘ u) '' B) :=
      ((isCompact_closedBall x₀ r).image_of_continuousOn
        ((hK₀.continuousOn hα).mono hrT)).isBounded.subset (image_mono ball_subset_closedBall)
    obtain ⟨w₀, hw₀, -, hΔw₀⟩ := exists_contDiffOn_continuousOn_closure_laplacian_eq
      hα hα1 isOpen_ball isBounded_ball hgu_bdd (fun y hy ↦ hgu_H y (hBU hy))
    let B_op : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨B, isOpen_ball⟩
    have hW_locB : LocallyIntegrableOn W B volume := hW.mono_set hBU
    have hw₀_locB : LocallyIntegrableOn w₀ B volume :=
      hw₀.continuousOn.locallyIntegrableOn isOpen_ball.measurableSet
    have hwh : WeaklyHarmonicOn volume B_op (W - w₀) := by
      rw [weaklyHarmonicOn_iff]
      refine ⟨hW_locB.sub hw₀_locB, fun ψ ↦ ?_⟩
      have hts_Δ : tsupport (Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) ⊆ B :=
        (tsupport_laplacian_subset _).trans ψ.tsupport_subset
      have hc_Δ : HasCompactSupport (Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
        ψ.hasCompactSupport.laplacian
      have hcd_Δ : ContDiff ℝ ∞ (Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
        ψ.contDiff.laplacian (by simp)
      have hint_W : Integrable (fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • W x) := by
        have h1 : Integrable (fun x ↦ W x • Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) :=
          ((hW_locB.integrableOn_compact_subset hts_Δ hc_Δ).smul_continuousOn
            hcd_Δ.continuous.continuousOn hc_Δ).integrable_of_forall_notMem_eq_zero fun x hx ↦ by
              simp [image_eq_zero_of_notMem_tsupport hx]
        exact h1.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
      have hint_w₀ : Integrable (fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • w₀ x) :=
        (hcd_Δ.continuous.continuousOn.smul
          (hw₀.continuousOn.mono hts_Δ)).integrableOn_compact hc_Δ
          |>.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport hx]
      have h_ibp := hw₀.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
      have h_rhs : ∫ x, (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • Δ w₀ x =
          ∫ x, g (u x) * ψ x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        · simp only [smul_eq_mul, hΔw₀ x (ψ.tsupport_subset hx), Function.comp_apply, mul_comm]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have h_W : ∫ x, Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • W x =
          ∫ x, g (u x) * ψ x := by
        simpa only [smul_eq_mul, mul_comm] using
          hweak_W ψ ψ.contDiff ψ.hasCompactSupport (ψ.tsupport_subset.trans hBU)
      have hsub : (fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • (W - w₀) x) =
          fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • W x -
            Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • w₀ x := by
        funext x; simp [Pi.sub_apply, smul_eq_mul, mul_sub]
      rw [hsub, integral_sub hint_W hint_w₀, h_W, h_ibp, h_rhs, sub_self]
    obtain ⟨H₁, hH₁_harm, hH₁_ae⟩ := hwh.exists_harmonicOnNhd_ae_eq
    let W_reg : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := w₀ + H₁
    have hW_reg_c2 : ContDiffOn ℝ 2 W_reg B := hw₀.add (hH₁_harm.contDiffOn.of_le (by simp))
    have hΔW_reg : ∀ x ∈ B, Δ W_reg x = g (u x) := by
      intro x hx
      rw [show W_reg = w₀ + H₁ from rfl,
        (hw₀.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_add (hH₁_harm x hx).1,
        hΔw₀ x hx, (hH₁_harm x hx).2.self_of_nhds, Pi.zero_apply, add_zero]; rfl
    have hW_ae : W =ᵐ[volume.restrict B] W_reg := by
      filter_upwards [hH₁_ae] with x hx
      simp only [W_reg, Pi.add_apply, Pi.sub_apply] at hx ⊢; linarith
    have hu_weak_reg : ∀ ψ : 𝓓(B_op, ℝ),
        ∫ x, u x * Δ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = ∫ x, W_reg x * ψ x := by
      intro ψ
      rw [hweak_u ψ ψ.contDiff ψ.hasCompactSupport (ψ.tsupport_subset.trans hBU)]
      have hsupp : ∀ x ∉ B, W x * ψ x = 0 ∧ W_reg x * ψ x = 0 := fun x hx ↦ by
        have hx' : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
          fun h ↦ hx (ψ.tsupport_subset h)
        simp [image_eq_zero_of_notMem_tsupport hx']
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ (hsupp x hx).1),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ (hsupp x hx).2)]
      refine integral_congr_ae ?_
      filter_upwards [hW_ae] with x hx; rw [hx]
    obtain ⟨hu2_B, hΔu_B⟩ := weakly_poisson_testFunction_to_contDiffOn_two isOpen_ball
      (hu_cont.mono hBU) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
      (fun y hy ↦ localHolder_of_contDiffOn_one isOpen_ball
        (hW_reg_c2.of_le one_le_two) (by norm_num) hy) hu_weak_reg
    have hu_inf_B : ContDiffOn ℝ ∞ u B :=
      coupled_biharmonic_contDiffOn_infty isOpen_ball hg hu2_B hW_reg_c2
        (fun y hy ↦ huV y (hBU hy)) hΔu_B hΔW_reg
    have hx₀B : x₀ ∈ B := mem_ball_self hr
    refine ⟨hu_inf_B.contDiffAt (isOpen_ball.mem_nhds hx₀B), ?_⟩
    rw [biharmonic_apply,
      (laplacian_congr_nhds
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx₀B) hΔu_B)).eq_of_nhds,
      hΔW_reg x₀ hx₀B]
  exact ⟨fun x hx ↦ (hloc x hx).1.contDiffWithinAt, fun x hx ↦ (hloc x hx).2⟩

end NonlinearBiharmonicBootstrap

/-! ### 3. Sinusoidal Biharmonic Eigenfunction Witness -/

section Witness

private lemma proj0_single {n : ℕ} (i : Fin (n + 1)) :
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) (EuclideanSpace.single i (1 : ℝ)) =
      if i = 0 then 1 else 0 := by
  change (EuclideanSpace.single i (1 : ℝ)) 0 = _
  rw [PiLp.single_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · have h0i : (0 : Fin (n + 1)) ≠ i := Ne.symm hi
    simp [hi, h0i]

/-- **Bounded sinusoidal biharmonic eigenfunction witness.**
On `EuclideanSpace ℝ (Fin (n + 1))`, `u x = Real.sin (x 0)` is smooth, takes values in `[-1, 1]`,
and satisfies `Δ u x = -Real.sin (x 0)` and `biharmonic u x = u x` for all `x`. -/
theorem biharmonic_sin_coord (n : ℕ) :
    let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ Real.sin (x 0)
    ContDiff ℝ ∞ u ∧ (∀ x, u x ∈ Icc (-1 : ℝ) 1) ∧
      (∀ x, Δ u x = -Real.sin (x 0)) ∧ ∀ x, biharmonic u x = u x := by
  intro u
  let p0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
  have hu_cd : ContDiff ℝ ∞ u := Real.contDiff_sin.comp p0.contDiff
  have hpd1 : ∀ (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))),
      partialDeriv i u x = if i = 0 then Real.cos (x 0) else 0 := by
    intro i x
    rw [partialDeriv_apply]
    have hcomp : HasFDerivAt u (Real.cos (x 0) • p0) x :=
      (Real.hasDerivAt_sin (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt
    rw [hcomp.fderiv, smul_apply, smul_eq_mul, proj0_single i]
    split_ifs <;> ring
  have hpd2 : ∀ (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))),
      partialDeriv i (partialDeriv i u) x = if i = 0 then -Real.sin (x 0) else 0 := by
    intro i x
    have hfun : partialDeriv i u =
        fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ if i = 0 then Real.cos (y 0) else 0 :=
      funext (hpd1 i)
    rw [hfun]
    split_ifs with hi
    · subst hi
      rw [partialDeriv_apply]
      have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.cos (y 0))
          ((-Real.sin (x 0)) • p0) x :=
        (Real.hasDerivAt_cos (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt
      rw [hcomp.fderiv, smul_apply, smul_eq_mul, proj0_single 0]
      simp
    · simp [partialDeriv_const]
  have hΔu : ∀ x, Δ u x = -Real.sin (x 0) := by
    intro x
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hu_cd.contDiffAt.of_le (by simp))]
    simp [hpd2]
  refine ⟨hu_cd, fun x ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩, hΔu, fun x ↦ ?_⟩
  rw [biharmonic_apply]
  have hfun : Δ u = -u := funext hΔu
  rw [hfun, laplacian_neg, Pi.neg_apply, hΔu x, neg_neg]

end Witness

end InnerProductSpace
