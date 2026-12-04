module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSpectrum
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainTrace
import PaperLib.Analysis.PDE.BoxSteklov
import PaperLib.Analysis.PDE.CurvilinearCubeH2
import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Sobolev.WkpReflexive
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Global $H^2$ Regularity of Dirichlet Eigenfunctions on Curvilinear Cubes

This module proves global $H^2(\Omega)$ regularity (`MemLp` of all second partial derivatives) for
weak Dirichlet Laplacian eigenfunctions on smooth curvilinear cubes $\Omega = F((0, 1)^d)$
($d \ge 2$) under standard Lean axioms, by solving smooth Dirichlet Poisson problems $-\Delta v_m =
\lambda g$ on the smooth exhaustion domains $\Omega_m \nearrow \Omega$, applying the uniform
Grisvard--Reilly $H^2$ bound from `PaperLib.Analysis.PDE.CurvilinearCubeH2`, and passing to the
weak $H^1_0(\Omega)$ and $L^2(\Omega)$ limit.

## Main results

* `PaperLib.memLp_sndFDeriv_of_dirichlet_eigenfun_curvilinearCube`: global $H^2(\Omega)$
  regularity (`MemLp` of all second partial derivatives) for weak Dirichlet Laplacian
  eigenfunctions on smooth curvilinear cubes ($d \ge 2$).
-/

public section

noncomputable section

namespace PaperLib

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

section Helpers

variable {d : ℕ}

/-- Poincaré inequality on any bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
private lemma poincare_bounded_open {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2,
      ‖W1p.value (z : W1p volume Ω 2)‖ ≤ C * ‖W1p.gradient (z : W1p volume Ω 2)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
  set R_p : ℝ := max R 0 + 1
  have hball : (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Metric.ball 0 R_p :=
    fun x hx ↦ by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp (hR hx)).trans_lt
        (by dsimp only [R_p]; linarith [le_max_left R 0])
  refine ⟨2 * R_p, by dsimp only [R_p]; positivity, fun z ↦ ?_⟩
  exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball z.2

/-- Equality of weak `W^{1,2}_0` solutions with the same `energyFormH1` pairing given a Poincaré
inequality. Parameterizing over an abstract Haar measure `μ` avoids unfolding `volume`. -/
private lemma eq_of_energyFormH1_eq_of_poincare
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hpoinc : ∀ z : W1p0 μ Ω 2,
      ‖W1p.value (z : W1p μ Ω 2)‖ ≤ C * ‖W1p.gradient (z : W1p μ Ω 2)‖)
    {u₁ u₂ : W1p0 μ Ω 2}
    (heq : ∀ v : W1p0 μ Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u₁ : W1p μ Ω 2) (v : W1p μ Ω 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (u₂ : W1p μ Ω 2) (v : W1p μ Ω 2)) :
    u₁ = u₂ := by
  have hsub : W1p.gradient ((u₁ - u₂ : W1p0 μ Ω 2) : W1p μ Ω 2) =
      W1p.gradient (u₁ : W1p μ Ω 2) - W1p.gradient (u₂ : W1p μ Ω 2) := by
    rw [Submodule.coe_sub, W1p.gradient_sub]
  have h1 := heq (u₁ - u₂)
  rw [energyFormH1_one_zero_zero_eq_inner, energyFormH1_one_zero_zero_eq_inner] at h1
  have hg0 : W1p.gradient ((u₁ - u₂ : W1p0 μ Ω 2) : W1p μ Ω 2) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hsub, inner_sub_left, ← hsub, h1, sub_self]
  have hle := hpoinc (u₁ - u₂)
  rw [hg0, norm_zero, mul_zero] at hle
  have hval0 : W1p.value ((u₁ - u₂ : W1p0 μ Ω 2) : W1p μ Ω 2) = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hw0 : (u₁ - u₂ : W1p0 μ Ω 2) = 0 := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    exact W1p.ext_value (by rw [W1p.value_zero]; exact hval0)
  exact sub_eq_zero.mp hw0

/-- Equality of weak `W^{1,2}_0` solutions on a bounded open set `Ω` with the same `energyFormH1`
pairing against all `W^{1,2}_0` test functions. -/
private lemma eq_of_energyFormH1_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u₁ u₂ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2}
    (heq : ∀ v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u₁ : W1p volume Ω 2) (v : W1p volume Ω 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (u₂ : W1p volume Ω 2) (v : W1p volume Ω 2)) :
    u₁ = u₂ := by
  obtain ⟨_, _, hpoinc⟩ := poincare_bounded_open hd hΩ
  exact eq_of_energyFormH1_eq_of_poincare hpoinc heq

/-- Pointwise PDE `-Δ v = f` on `closure Ω₀` for a smooth function `v` representing a weak
`W^{1,2}_0(Ω₀)` solution of `-Δ w = f`. -/
private lemma smooth_poisson_classical_laplacian
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : IsSmoothBoundedDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    {v f : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v)
    (hf_cd : ContDiff ℝ ∞ f)
    {w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2}
    (hwv_ae : (W1p.value (w : W1p volume Ω₀ 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω₀ : Set _)] v)
    (hw_weak : ∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω₀ 2) (φ : W1p volume Ω₀ 2) =
        ∫ x in (Ω₀ : Set _), f x * W1p.value (φ : W1p volume Ω₀ 2) x) :
    ∀ x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d))), Laplacian.laplacian v x = -f x := by
  have hΔ_cont : Continuous (Laplacian.laplacian v) :=
    (hv_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_laplacian
  have hΔ_mem : MemLp (Laplacian.laplacian v) 2 (volume.restrict (Ω₀ : Set _)) :=
    hΔ_cont.continuousOn.memLp_restrict_of_subset_isCompact
      hΩ₀.isCompact_closure Ω₀.isOpen.measurableSet subset_closure 2
  have hf_mem : MemLp f 2 (volume.restrict (Ω₀ : Set _)) :=
    hf_cd.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      hΩ₀.isCompact_closure Ω₀.isOpen.measurableSet subset_closure 2
  have hΩ₀_fin : IsFiniteMeasure (volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ₀.isBounded.measure_lt_top⟩
  have hΔ_eq_Ω₀ : EqOn (Laplacian.laplacian v) (fun x ↦ -f x) (Ω₀ : Set _) := by
    have hae : (fun x ↦ -Laplacian.laplacian v x - f x) =ᵐ[volume.restrict (Ω₀ : Set _)] 0 := by
      let err : Lp ℝ 2 (volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :=
        -(hΔ_mem.toLp (Laplacian.laplacian v)) - hf_mem.toLp f
      have herr_ae : (err : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω₀ : Set _)]
          fun x ↦ -Laplacian.laplacian v x - f x := by
        filter_upwards [Lp.coeFn_sub (-(hΔ_mem.toLp (Laplacian.laplacian v))) (hf_mem.toLp f),
          Lp.coeFn_neg (hΔ_mem.toLp (Laplacian.laplacian v)),
          hΔ_mem.coeFn_toLp, hf_mem.coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h3, h4]
      have herr0 : (err : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω₀ : Set _)] 0 := by
        refine ae_eq_of_forall_integral_inner_eq
          (IntegrableOn.locallyIntegrableOn ((Lp.memLp err).integrable one_le_two))
          locallyIntegrableOn_zero fun η ↦ ?_
        have hzero : ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x,
            (0 : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0 := by simp
        rw [hzero]
        let η_w1 : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2 :=
          ⟨W1p.ofTestFunctionₗ volume Ω₀ 2 η, W1p.ofTestFunctionₗ_mem_w1p0Submodule η⟩
        have hgreen := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
          ((hv_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn) hwv_ae hΔ_mem η_w1
        have hwk := hw_weak η_w1
        have hint_eq : ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x, err x⟫_ℝ =
            ∫ x in (Ω₀ : Set _), (-Laplacian.laplacian v x - f x) *
              W1p.value (η_w1 : W1p volume Ω₀ 2) x := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            have : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hx (η.tsupport_subset h)
            simp [this]]
          refine integral_congr_ae ?_
          filter_upwards [herr_ae, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) η]
            with x h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hint_eq]
        have hi1 : IntegrableOn
            (fun x ↦ -Laplacian.laplacian v x * W1p.value (η_w1 : W1p volume Ω₀ 2) x)
            (Ω₀ : Set _) :=
          (L2.integrable_inner (-(hΔ_mem.toLp (Laplacian.laplacian v)))
            (W1p.value (η_w1 : W1p volume Ω₀ 2))).congr (by
              filter_upwards [Lp.coeFn_neg (hΔ_mem.toLp (Laplacian.laplacian v)),
                hΔ_mem.coeFn_toLp] with x h1 h2
              rw [RCLike.inner_apply, conj_trivial, h1, Pi.neg_apply, h2]; ring)
        have hi2 : IntegrableOn
            (fun x ↦ f x * W1p.value (η_w1 : W1p volume Ω₀ 2) x) (Ω₀ : Set _) :=
          (L2.integrable_inner (hf_mem.toLp f) (W1p.value (η_w1 : W1p volume Ω₀ 2))).congr (by
            filter_upwards [hf_mem.coeFn_toLp] with x h1
            simp only [RCLike.inner_apply, conj_trivial, h1]; ring)
        have hsub : (fun x ↦ (-Laplacian.laplacian v x - f x) *
            W1p.value (η_w1 : W1p volume Ω₀ 2) x) =
            fun x ↦ (-Laplacian.laplacian v x * W1p.value (η_w1 : W1p volume Ω₀ 2) x) -
              (f x * W1p.value (η_w1 : W1p volume Ω₀ 2) x) := funext fun x ↦ by ring
        rw [hsub, integral_sub hi1 hi2, ← hgreen, hwk, sub_self]
      filter_upwards [herr_ae, herr0] with x h1 h2
      exact h1.symm.trans h2
    exact Measure.eqOn_open_of_ae_eq
      (hae.mono fun x hx ↦ by linarith [show -Laplacian.laplacian v x - f x = 0 from hx])
      Ω₀.isOpen hΔ_cont.continuousOn hf_cd.continuous.neg.continuousOn
  exact fun x hx ↦ closure_minimal hΔ_eq_Ω₀ (isClosed_eq hΔ_cont hf_cd.continuous.neg) hx

/-- Boundary vanishing on `frontier Ω₀` for a continuous representative of a `W^{1,2}_0(Ω₀)`
function on a smooth bounded domain `Ω₀`. -/
private lemma smooth_poisson_boundary_zero
    (hd : 2 ≤ d) {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : IsSmoothBoundedDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cont : Continuous v)
    {w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2}
    (hwv_ae : (W1p.value (w : W1p volume Ω₀ 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω₀ : Set _)] v) :
    ∀ x ∈ frontier (Ω₀ : Set (EuclideanSpace ℝ (Fin d))), v x = 0 := fun x₀ hx₀ ↦ by
  have htr0 : smoothDomainTrace hd hΩ₀ (w : W1p volume Ω₀ 2) = 0 :=
    (mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero hd hΩ₀ _).mp w.2
  have htr_v : (smoothDomainTrace hd hΩ₀ (w : W1p volume Ω₀ 2) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[surfaceMeasure (Ω₀ : Set _)] v :=
    smoothDomainTrace_ae_eq_of_continuousOn hd hΩ₀ hv_cont.continuousOn hwv_ae
  have hv_ae0 : v =ᵐ[surfaceMeasure (Ω₀ : Set _)] 0 := by
    filter_upwards [htr_v,
      (by rw [htr0]; exact Lp.coeFn_zero ℝ 2 _ :
        (smoothDomainTrace hd hΩ₀ (w : W1p volume Ω₀ 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[surfaceMeasure (Ω₀ : Set _)] 0)] with x h1 h2
    exact h1.symm.trans h2
  by_contra hne
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | v x ≠ 0} :=
    (isClosed_eq hv_cont continuous_const).isOpen_compl
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen x₀ hne
  have hpos : 0 < surfaceMeasure (Ω₀ : Set _) (Metric.ball x₀ r) :=
    surfaceMeasure_ball_pos hd hΩ₀ hx₀ hr
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hv_ae0))

/-- Weak gradient identification for a compactly supported `C^∞` representative of a `W^{1,2}(Ω₀)`
function. -/
private lemma w1p_gradient_ae_eq_of_compact_smooth
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v) (hv_cs : HasCompactSupport v)
    {w : W1p μ Ω₀ 2}
    (hwv_ae : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict (Ω₀ : Set _)] v) :
    (W1p.gradient w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[μ.restrict (Ω₀ : Set _)] gradient v := by
  let ψ_v : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := ⟨v, hv_cd, hv_cs, subset_univ _⟩
  let vW1 : W1p μ Ω₀ 2 :=
    W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ μ ⊤ 2 ψ_v)
  have hval_eq : W1p.value w = W1p.value vW1 := by
    refine Lp.ext ?_
    filter_upwards [hwv_ae, W1p.value_restrictL_ae (le_top : Ω₀ ≤ ⊤)
        (W1p.ofTestFunctionₗ μ ⊤ 2 ψ_v),
      ae_restrict_of_ae (s := (Ω₀ : Set _))
        (W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) ψ_v)] with x h1 h2 h3
    exact h1.trans (h2.trans h3).symm
  have hw_eq_vW1 : w = vW1 := W1p.ext_value hval_eq
  rw [hw_eq_vW1]
  filter_upwards [W1p.gradient_restrictL_ae (le_top : Ω₀ ≤ ⊤)
      (W1p.ofTestFunctionₗ μ ⊤ 2 ψ_v),
    ae_restrict_of_ae (s := (Ω₀ : Set _))
      (W1p.gradient_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) ψ_v)] with x h1 h2
  exact h1.trans h2

/-- Almost-everywhere value identification for the restriction of a global test function to `Ω₀` in
`W^{k,2}(Ω₀)`. Parameterized over an abstract Haar measure `μ`. -/
private lemma wkp_restrict_ofTestFunction_value_ae
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (k : ℕ) :
    (Wkp.value k (Wkp.restrictL (le_top : Ω₀ ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := μ) (p := 2) k ψ)) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[μ.restrict (Ω₀ : Set _)] ψ := by
  have h1 := Wkp.value_restrictL_ae (le_top : Ω₀ ≤ ⊤) k
    (Wkp.ofTestFunctionₗ (mu := μ) (p := 2) k ψ)
  have h2_top := Wkp.value_ofTestFunctionₗ_ae (mu := μ) (Omega := ⊤) (p := 2) k ψ
  have h2 : (Wkp.value k (Wkp.ofTestFunctionₗ (mu := μ) (p := 2) k ψ) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict (Ω₀ : Set _)] ψ :=
    ae_restrict_of_ae_restrict_of_subset (subset_univ _) h2_top
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx1.trans hx2

/-- Given a family of higher-order Dirichlet Poisson lifts `uK k ∈ W^{k+2,2}(Ω₀)` solving the same
weak equation, build a consistent `W^{r,2}(Ω₀)` tower for `w = firstOrder (uK 0)`. -/
private lemma wkp_tower_of_dirichlet_lifts
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hpoinc : ∀ z : W1p0 μ Ω₀ 2,
      ‖W1p.value (z : W1p μ Ω₀ 2)‖ ≤ C * ‖W1p.gradient (z : W1p μ Ω₀ 2)‖)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (uK : ∀ k : ℕ, Wkp μ Ω₀ 2 (k + 2))
    (huK_dir : ∀ k : ℕ, Wkp.firstOrder (k + 1) (uK k) ∈ w1p0Submodule μ Ω₀ 2)
    (huK_weak : ∀ (k : ℕ) (φ : W1p0 μ Ω₀ 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (Wkp.firstOrder (k + 1) (uK k)) (φ : W1p μ Ω₀ 2) =
        ∫ x in (Ω₀ : Set _), f x * W1p.value (φ : W1p μ Ω₀ 2) x ∂μ) :
    ∃ (w : W1p0 μ Ω₀ 2) (wTower : ∀ r : ℕ, Wkp μ Ω₀ 2 r),
      (∀ φ : W1p0 μ Ω₀ 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p μ Ω₀ 2) (φ : W1p μ Ω₀ 2) =
          ∫ x in (Ω₀ : Set _), f x * W1p.value (φ : W1p μ Ω₀ 2) x ∂μ) ∧
      (∀ r : ℕ,
        (Wkp.value r (wTower r) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[μ.restrict (Ω₀ : Set _)]
          (W1p.value (w : W1p μ Ω₀ 2) : EuclideanSpace ℝ (Fin d) → ℝ)) := by
  let wK : ∀ k : ℕ, W1p0 μ Ω₀ 2 := fun k ↦ ⟨Wkp.firstOrder (k + 1) (uK k), huK_dir k⟩
  have hwK_eq : ∀ k : ℕ, wK k = wK 0 := fun k ↦
    eq_of_energyFormH1_eq_of_poincare hpoinc fun φ ↦ by
      rw [huK_weak k φ, huK_weak 0 φ]
  refine ⟨wK 0, fun r ↦ Wkp.lowerOrderIter (by omega : r ≤ r + 2) (uK r), huK_weak 0, fun r ↦ ?_⟩
  have h1 : Wkp.value r (Wkp.lowerOrderIter (by omega : r ≤ r + 2) (uK r)) =
      W1p.value (wK 0 : W1p μ Ω₀ 2) := by
    rw [Wkp.value_lowerOrderIter, ← Wkp.value_firstOrder (r + 1) (uK r)]
    exact congrArg (fun z : W1p0 μ Ω₀ 2 ↦ W1p.value (z : W1p μ Ω₀ 2)) (hwK_eq r)
  rw [h1]

/-- Existence of a weak `W^{1,2}_0(Ω₀)` Dirichlet Poisson solution together with a consistent
`W^{r,2}(Ω₀)` tower for a smooth compactly supported right-hand side `f`. -/
private lemma exists_dirichlet_poisson_tower
    (hd : 2 ≤ d)
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : IsSmoothBoundedDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    ∃ (w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2)
      (wTower : ∀ r : ℕ, Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2 r),
      (∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω₀ 2) (φ : W1p volume Ω₀ 2) =
          ∫ x in (Ω₀ : Set _), f x * W1p.value (φ : W1p volume Ω₀ 2) x) ∧
      (∀ r : ℕ,
        (Wkp.value r (wTower r) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Ω₀ : Set _)]
          (W1p.value (w : W1p volume Ω₀ 2) : EuclideanSpace ℝ (Fin d) → ℝ)) := by
  let ψ_f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := ⟨f, hf_cd, hf_cs, subset_univ _⟩
  let fW : ∀ k : ℕ, Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2 k := fun k ↦
    Wkp.restrictL (le_top : Ω₀ ≤ ⊤) k (Wkp.ofTestFunctionₗ k ψ_f)
  choose R hR using PDE.exists_dirichletPoissonWkpLift hd hΩ₀
  let uK : ∀ k : ℕ, Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2 (k + 2) :=
    fun k ↦ R k (fW k)
  have huK_weak_f : ∀ (k : ℕ) (φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (Wkp.firstOrder (k + 1) (uK k)) (φ : W1p volume Ω₀ 2) =
        ∫ x in (Ω₀ : Set _), f x * W1p.value (φ : W1p volume Ω₀ 2) x := fun k φ ↦ by
    rw [(hR k (fW k)).2.2 φ]
    refine integral_congr_ae ?_
    filter_upwards [wkp_restrict_ofTestFunction_value_ae Ω₀ ψ_f k] with x hfx
    rw [hfx]; rfl
  obtain ⟨_, _, hpoinc⟩ := poincare_bounded_open (by omega) hΩ₀.isBounded
  exact wkp_tower_of_dirichlet_lifts hpoinc uK (fun k ↦ (hR k (fW k)).1) huK_weak_f

/-- Smooth compactly supported extension of `lam * g` agreeing with `lam * g` on `closure Ω₀`. -/
private lemma exists_cutoff_rhs
    {Ω Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : IsSmoothBoundedDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (hcl_sub : closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiffOn ℝ ∞ g Ω)
    (lam : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d))), f x = lam * g x := by
  obtain ⟨χ, hχ_cd, -, hχ_one, hχ_cs, hχ_sub⟩ :=
    hΩ₀.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen hcl_sub
  refine ⟨fun x ↦ χ x * (lam * g x), ?_, hχ_cs.mul_right,
    fun x hx ↦ by simp [(hχ_one x hx).self_of_nhds]⟩
  have hlg : ContDiffOn ℝ ∞ (fun x ↦ lam * g x) Ω := contDiffOn_const.mul hg_cd
  simpa only [smul_eq_mul] using
    hlg.contDiff_smul_of_tsupport_subset Ω.isOpen hχ_cd.contDiffOn hχ_sub

/-- Smooth compactly supported Dirichlet Poisson solution on `Ω₀` for a global smooth compactly
supported right-hand side `f`. -/
private lemma smooth_poisson_of_global_rhs
    (hd : 2 ≤ d)
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : IsSmoothBoundedDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2),
      ContDiff ℝ (⊤ : ℕ∞) v ∧
      HasCompactSupport v ∧
      (∀ x ∈ frontier (Ω₀ : Set (EuclideanSpace ℝ (Fin d))), v x = 0) ∧
      (∀ x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        Laplacian.laplacian v x = -f x) ∧
      (W1p.value (w : W1p volume Ω₀ 2) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω₀ : Set _)] v ∧
      (W1p.gradient (w : W1p volume Ω₀ 2) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (Ω₀ : Set _)] gradient v ∧
      (∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω₀ 2) (φ : W1p volume Ω₀ 2) =
          ∫ x in (Ω₀ : Set _), f x * W1p.value (φ : W1p volume Ω₀ 2) x) := by
  obtain ⟨w, wTower, hw_weak_f, hwTower_val⟩ :=
    exists_dirichlet_poisson_tower hd hΩ₀ hf_cd hf_cs
  obtain ⟨_, _, hglob⟩ := exists_globalCompactSmooth_sobolev_bounds hd hΩ₀
  obtain ⟨v, hv_cd, hv_cs, hwv_ae, _⟩ :=
    hglob (W1p.value (w : W1p volume Ω₀ 2)) wTower hwTower_val
  have hΔ_cl := smooth_poisson_classical_laplacian hΩ₀ hv_cd hf_cd hwv_ae hw_weak_f
  have hv_fr := smooth_poisson_boundary_zero hd hΩ₀ hv_cd.continuous hwv_ae
  have hgrad_ae := w1p_gradient_ae_eq_of_compact_smooth hv_cd hv_cs hwv_ae
  exact ⟨v, w, hv_cd, hv_cs, hv_fr, hΔ_cl, hwv_ae, hgrad_ae, hw_weak_f⟩

/-- Smooth compactly supported Dirichlet Poisson approximant on a smooth bounded domain `Ω₀ ⊂⊂ Ω`
for a smooth interior right-hand side `lam * g`. -/
private lemma smooth_poisson_approximant
    (hd : 2 ≤ d)
    {Ω Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : IsSmoothBoundedDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    (hcl_sub : closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiffOn ℝ ∞ g Ω)
    (lam : ℝ) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2),
      ContDiff ℝ (⊤ : ℕ∞) v ∧
      HasCompactSupport v ∧
      (∀ x ∈ frontier (Ω₀ : Set (EuclideanSpace ℝ (Fin d))), v x = 0) ∧
      (∀ x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        Laplacian.laplacian v x = -(lam * g x)) ∧
      (W1p.value (w : W1p volume Ω₀ 2) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω₀ : Set _)] v ∧
      (W1p.gradient (w : W1p volume Ω₀ 2) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (Ω₀ : Set _)] gradient v ∧
      (∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω₀ 2) (φ : W1p volume Ω₀ 2) =
          ∫ x in (Ω₀ : Set _), (lam * g x) * W1p.value (φ : W1p volume Ω₀ 2) x) := by
  obtain ⟨f, hf_cd, hf_cs, hf_eq_cl⟩ := exists_cutoff_rhs hΩ₀ hcl_sub hg_cd lam
  obtain ⟨v, w, hv_cd, hv_cs, hv_fr, hΔ_f, hwv_ae, hgrad_ae, hw_weak_f⟩ :=
    smooth_poisson_of_global_rhs hd hΩ₀ hf_cd hf_cs
  refine ⟨v, w, hv_cd, hv_cs, hv_fr, fun x hx ↦ ?_, hwv_ae, hgrad_ae, fun φ ↦ ?_⟩
  · rw [hΔ_f x hx, hf_eq_cl x hx]
  · rw [hw_weak_f φ]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω₀.isOpen.measurableSet] with x hxΩ₀
    rw [hf_eq_cl x (subset_closure hxΩ₀)]

/-- Two-fold integration by parts for a `C^∞` function `f` on an open set `U` against a test
function `η ∈ 𝓓(U, ℝ)`. -/
private lemma twofold_ibp_contDiffOn {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (η : 𝓓(U, ℝ)) (e₁ e₂ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, fderiv ℝ (fderiv ℝ f) x e₁ e₂ * (η : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x, f x * fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x e₁ e₂ := by
  have hη_cd : ContDiff ℝ ∞ (η : EuclideanSpace ℝ (Fin d) → ℝ) := η.contDiff
  have hη_cs : HasCompactSupport (η : EuclideanSpace ℝ (Fin d) → ℝ) := η.hasCompactSupport
  have hη_lip : ∃ L, LipschitzWith L (η : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (hη_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).lipschitzWith_of_hasCompactSupport
      hη_cs one_ne_zero
  obtain ⟨L₁, hL₁⟩ := hη_lip
  have hdη_cd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂) :=
    (hη_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdη_cs : HasCompactSupport (fun x ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂) := by
    have hsub : tsupport (fun x ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂) ⊆
        tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
      by_contra hnot
      have h0 : fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
        have hev : (η : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        rw [hev.fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
      exact hx (by simp [h0])
    exact hη_cs.of_isClosed_subset isClosed_closure hsub
  have hdη_sub : tsupport (fun x ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂) ⊆ U := by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans η.tsupport_subset
    by_contra hnot
    have h0 : fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      have hev : (η : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    exact hx (by simp [h0])
  obtain ⟨L₂, hL₂⟩ :=
    (hdη_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).lipschitzWith_of_hasCompactSupport
      hdη_cs one_ne_zero
  -- First apply IBP along `e₁` to `f` and `∂_{e₂} η`, then along `e₂` to `∂_{e₁} f` and `η`.
  have hibp_a := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume)
    U.isOpen (hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hL₂ hdη_cs hdη_sub e₁
  have hfd1_f_cd : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ f x e₁) U := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen U.isOpen (by simp)
    exact ((h1.clm_apply contDiffOn_const).of_le (by simp))
  have hibp_b := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume)
    U.isOpen hfd1_f_cd hL₁ hη_cs η.tsupport_subset e₂
  have hline_η : ∀ x, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂ =
      fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂ := fun x ↦
    (hη_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hline_dη : ∀ x,
      lineDeriv ℝ (fun y ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y e₂) x e₁ =
        fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x e₁ e₂ := fun x ↦ by
    rw [(hdη_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hL : HasFDerivAt (fun y ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y e₂)
        ((ContinuousLinearMap.apply ℝ ℝ e₂).comp
          (fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp x
        ((hη_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
    rw [hL.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hf_snd : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))),
      fderiv ℝ (fun y ↦ fderiv ℝ f y e₁) x e₂ = fderiv ℝ (fderiv ℝ f) x e₁ e₂ := fun x hx ↦ by
    have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) f x := hf.contDiffAt (U.isOpen.mem_nhds hx)
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
    have hL : HasFDerivAt (fun y ↦ fderiv ℝ f y e₁)
        ((ContinuousLinearMap.apply ℝ ℝ e₁).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp x hfd_at.hasFDerivAt
    rw [hL.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hf_at.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  have h1 : ∫ x, fderiv ℝ (fderiv ℝ f) x e₁ e₂ * (η : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x, (η : EuclideanSpace ℝ (Fin d) → ℝ) x * fderiv ℝ (fun y ↦ fderiv ℝ f y e₁) x e₂ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ)
    · rw [hf_snd x (η.tsupport_subset hx), mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h2 : ∫ x, f x * fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x e₁ e₂ =
      ∫ x, lineDeriv ℝ (fun y ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y e₂) x e₁ * f x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hline_dη x, mul_comm]
  have h3 : ∫ x, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂ * fderiv ℝ f x e₁ =
      ∫ x, fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂ * fderiv ℝ f x e₁ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hline_η x])
  rw [h1, h2]
  linarith [hibp_a, hibp_b, h3]

/-- For a fixed test function `η ∈ 𝓓(Ω, ℝ)`, equate the weak `L²` limit pairing of the smooth
Hessians `D² v_m (b i) (b j)` against `η` with the pairing of `D² g (b i) (b j)` against `η`. -/
private lemma weak_hessian_test_pairing
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Ωm : ℕ → Opens (EuclideanSpace ℝ (Fin d))}
    (hΩm_le : ∀ m, Ωm m ≤ Ω)
    (hΩm_exh : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ Ω →
      ∃ M : ℕ, ∀ m ≥ M, K ⊆ Ωm m)
    {vm : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hvm_cd : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (vm m))
    {wm : ∀ m, W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (Ωm m) 2}
    (hwm_val : ∀ m, (W1p.value (wm m : W1p volume (Ωm m) 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ωm m : Set _)] vm m)
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiffOn ℝ ∞ g Ω)
    (hug : (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict ↑Ω] g)
    {φ ψ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hψ_mono : StrictMono ψ)
    (hv_weak : ∀ L : StrongDual ℝ (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2),
      Tendsto (fun k ↦ L (W1p0.extendByZeroL (hΩm_le (φ k)) (wm (φ k)))) atTop (𝓝 (L u)))
    (i j : Fin d)
    {hH_mem : ∀ m : ℕ, MemLp ((Ωm m : Set (EuclideanSpace ℝ (Fin d))).indicator
      (fun x ↦ fderiv ℝ (fderiv ℝ (vm m)) x
        (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)))
      2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {h_lim : Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 0}
    (hh_eval : ∀ f : StrongDual ℝ (Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 0),
      Tendsto (fun n ↦ f ((hH_mem (φ (ψ n))).toLp _)) atTop (𝓝 (f h_lim)))
    (η : 𝓓(Ω, ℝ)) :
    ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x,
        (h_lim : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x⟫_ℝ =
      ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x,
        fderiv ℝ (fderiv ℝ g) x
          (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let vtilde : ℕ → W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 :=
    fun m ↦ W1p0.extendByZeroL (hΩm_le m) (wm m)
  let h_limLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := h_lim
  let ηLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := testFunctionLp 2 η
  let Lη_h : StrongDual ℝ (Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 0) :=
    innerSL ℝ ηLp
  have hlim_L := hh_eval Lη_h
  have hL_val : Lη_h h_lim = ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x, h_limLp x⟫_ℝ := by
    dsimp only [Lη_h, h_limLp]
    rw [innerSL_apply_apply, L2.inner_def]
    conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
      fun x hx ↦ by
        have : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (η.tsupport_subset h)
        simp [this]]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 η] with x hx
    rw [hx]
  have hd2η_cd : ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x (b i) (b j)) :=
    (((η.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).clm_apply contDiff_const
  have hd2η_sub : tsupport (fun x ↦ fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ))
      x (b i) (b j)) ⊆ tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
    by_contra hnot
    have h0 : fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x = 0 := by
      have hev : (η : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      have hev1 : fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        (eventually_eventually_nhds.mpr hev).mono fun y hy ↦ by
          rw [Filter.EventuallyEq.fderiv_eq hy]; exact fderiv_const_apply (0 : ℝ)
      rw [hev1.fderiv_eq]
      exact fderiv_const_apply (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    exact hx (by simp [h0])
  let d2η : 𝓓(Ω, ℝ) := ⟨fun x ↦ fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ))
    x (b i) (b j), hd2η_cd, η.hasCompactSupport.of_isClosed_subset isClosed_closure hd2η_sub,
    hd2η_sub.trans η.tsupport_subset⟩
  let d2ηLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    testFunctionLp 2 d2η
  let Lv : StrongDual ℝ (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) :=
    (innerSL ℝ d2ηLp).comp (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
  have hlim_R := (hv_weak Lv).comp hψ_mono.tendsto_atTop
  have hR_val : Lv u =
      ∫ x, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) x, fderiv ℝ (fderiv ℝ g) x (b i) (b j)⟫_ℝ := by
    dsimp only [Lv]
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p0.valueL_apply, L2.inner_def]
    have h1 : ∫ x in (Ω : Set _), ⟪d2ηLp x, W1p.value (u : W1p volume Ω 2) x⟫_ℝ =
        ∫ x, g x * fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x (b i) (b j) := by
      conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
        fun x hx ↦ by
          have : (d2η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (d2η.tsupport_subset h)
          change g x * (d2η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0
          simp [this]]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 d2η, hug] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial]; rfl
    rw [h1, ← twofold_ibp_contDiffOn hg_cd η (b i) (b j)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial]
  obtain ⟨M₀, hM₀⟩ := hΩm_exh (tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ))
    η.hasCompactSupport.isCompact η.tsupport_subset
  have hev_eq : ∀ᶠ n in atTop,
      Lη_h ((hH_mem (φ (ψ n))).toLp _) = Lv (vtilde (φ (ψ n))) := by
    filter_upwards [Filter.eventually_ge_atTop M₀] with n hn
    have hmn : M₀ ≤ φ (ψ n) := hn.trans ((hφ_mono.comp hψ_mono).id_le n)
    have hsupp : tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Ωm (φ (ψ n)) :=
      hM₀ (φ (ψ n)) hmn
    have hsupp2 : tsupport (d2η : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Ωm (φ (ψ n)) :=
      hd2η_sub.trans hsupp
    let m := φ (ψ n)
    have hLHS : Lη_h ((hH_mem m).toLp _) =
        ∫ x, fderiv ℝ (fderiv ℝ (vm m)) x (b i) (b j) * (η : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      dsimp only [Lη_h]
      rw [innerSL_apply_apply, L2.inner_def]
      conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
        fun x hx ↦ by
          have : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (η.tsupport_subset h)
          simp [this]]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 η, (hH_mem m).coeFn_toLp]
        with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      by_cases hx : x ∈ (Ωm m : Set _)
      · rw [Set.indicator_of_mem hx]
      · have h0 : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
        rw [Set.indicator_of_notMem hx, zero_mul, h0, mul_zero]
    have hRHS : Lv (vtilde m) =
        ∫ x, vm m x * fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x (b i) (b j) := by
      dsimp only [Lv]
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p0.valueL_apply, L2.inner_def]
      conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
        fun x hx ↦ by
          have : (d2η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (d2η.tsupport_subset h)
          change vm m x * (d2η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0
          simp [this]]
      have hvt_ae : (W1p.value (vtilde m : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Ω : Set _)]
          (Ωm m : Set _).indicator (vm m) := by
        have h1 : (W1p.value (vtilde m : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Ω : Set _)]
            (Ωm m : Set _).indicator (W1p.value (wm m : W1p volume (Ωm m) 2) : _ → ℝ) := by
          dsimp only [vtilde]
          rw [W1p0.value_extendByZeroL]
          exact coeFn_extendByZeroLpₗᵢ _ _ _ _
        have h2 : ∀ᵐ x ∂(volume.restrict (Ω : Set _)),
            x ∈ (Ωm m : Set _) → W1p.value (wm m : W1p volume (Ωm m) 2) x = vm m x := by
          have := (ae_restrict_iff' (Ωm m).isOpen.measurableSet).mp (hwm_val m)
          exact ae_restrict_of_ae this
        filter_upwards [h1, h2] with x hx1 hx2
        rw [hx1]
        by_cases hx : x ∈ (Ωm m : Set _)
        · simp [hx, hx2 hx]
        · simp [hx]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 d2η, hvt_ae] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      by_cases hx : x ∈ (Ωm m : Set _)
      · rw [Set.indicator_of_mem hx]; rfl
      · have h0 : (d2η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp2 h)
        rw [Set.indicator_of_notMem hx, zero_mul]
        change 0 = vm m x * (d2η : EuclideanSpace ℝ (Fin d) → ℝ) x
        rw [h0, mul_zero]
    rw [hLHS, hRHS]
    exact twofold_ibp_contDiffOn (hvm_cd m).contDiffOn η (b i) (b j)
  rw [← hL_val, ← hR_val]
  exact tendsto_nhds_unique hlim_L (hlim_R.congr' (hev_eq.mono fun _ h ↦ h.symm))

/-- Extract global `L²(Ω)` membership of `D² g (b i) (b j)` from a weakly `W^{1,2}_0(Ω)`-convergent
subsequence of zero-extended smooth Poisson approximants with uniformly bounded `L²` Hessians. -/
private lemma memLp_sndFDeriv_of_exhaustion_approx
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_fin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Ωm : ℕ → Opens (EuclideanSpace ℝ (Fin d))}
    (hΩm_sm : ∀ m, IsSmoothBoundedDomain (Ωm m : Set (EuclideanSpace ℝ (Fin d))))
    (hΩm_le : ∀ m, Ωm m ≤ Ω)
    (hΩm_exh : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ Ω →
      ∃ M : ℕ, ∀ m ≥ M, K ⊆ Ωm m)
    {vm : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hvm_cd : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (vm m))
    {wm : ∀ m, W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (Ωm m) 2}
    (hwm_val : ∀ m, (W1p.value (wm m : W1p volume (Ωm m) 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ωm m : Set _)] vm m)
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiffOn ℝ ∞ g Ω)
    (hug : (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict ↑Ω] g)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hv_weak : ∀ L : StrongDual ℝ (W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2),
      Tendsto (fun k ↦ L (W1p0.extendByZeroL (hΩm_le (φ k)) (wm (φ k)))) atTop (𝓝 (L u)))
    (i j : Fin d) {M_H : ℝ}
    (hH_bd : ∀ m : ℕ,
      ∫ x in (Ωm m : Set _),
        (fderiv ℝ (fderiv ℝ (vm m)) x
          (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2 ≤ M_H) :
    MemLp (fun x ↦ fderiv ℝ (fderiv ℝ g) x
      (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j))
      2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hΩm_sub : ∀ m, (Ωm m : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set _) := fun m ↦ hΩm_le m
  let H : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦
    (Ωm m : Set (EuclideanSpace ℝ (Fin d))).indicator
      (fun x ↦ fderiv ℝ (fderiv ℝ (vm m)) x (b i) (b j))
  have hH_mem : ∀ m : ℕ, MemLp (H m) 2 (volume.restrict (Ω : Set _)) := fun m ↦ by
    have hcont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (vm m)) x (b i) (b j)) := by
      have hd2 : Continuous (fderiv ℝ (fderiv ℝ (vm m))) :=
        (((hvm_cd m).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right
          (m := (⊤ : ℕ∞)) (by simp)).continuous
      exact (hd2.clm_apply continuous_const).clm_apply continuous_const
    have hmem_m : MemLp (fun x ↦ fderiv ℝ (fderiv ℝ (vm m)) x (b i) (b j)) 2
        (volume.restrict (Ωm m : Set _)) :=
      hcont.continuousOn.memLp_restrict_of_subset_isCompact
        (hΩm_sm m).isCompact_closure (Ωm m).isOpen.measurableSet subset_closure 2
    have hrestrict : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        (Ωm m : Set (EuclideanSpace ℝ (Fin d))) =
        volume.restrict (Ωm m : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [Measure.restrict_restrict (Ωm m).isOpen.measurableSet,
        Set.inter_eq_left.mpr (hΩm_sub m)]
    rw [← hrestrict] at hmem_m
    exact (memLp_indicator_iff_restrict (Ωm m).isOpen.measurableSet.nullMeasurableSet).mpr hmem_m
  let HLp : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun m ↦ (hH_mem m).toLp (H m)
  have hH_sq_bd : ∀ m : ℕ, ‖HLp m‖ ^ 2 ≤ M_H := fun m ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : ∫ x in (Ω : Set _), ⟪HLp m x, HLp m x⟫_ℝ =
        ∫ x in (Ωm m : Set _), (fderiv ℝ (fderiv ℝ (vm m)) x (b i) (b j)) ^ 2 := by
      have hcongr : ∫ x in (Ω : Set _), ⟪HLp m x, HLp m x⟫_ℝ =
          ∫ x in (Ω : Set _), (Ωm m : Set _).indicator
            (fun y ↦ (fderiv ℝ (fderiv ℝ (vm m)) y (b i) (b j)) ^ 2) x := by
        refine integral_congr_ae ?_
        filter_upwards [(hH_mem m).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial]
        dsimp only [H]
        by_cases hm : x ∈ (Ωm m : Set _)
        · simp [hm, sq]
        · simp [hm]
      rw [hcongr, setIntegral_indicator (Ωm m).isOpen.measurableSet,
        Set.inter_eq_right.mpr (hΩm_sub m)]
    rw [h1]
    exact hH_bd m
  have hHLp_bdd : IsBounded (range fun k ↦ HLp (φ k)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt M_H, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact Real.le_sqrt_of_sq_le (hH_sq_bd (φ k))
  obtain ⟨h_lim, ψ, hψ_mono, hh_lim⟩ := Wkp.exists_subseq_tendsto_toWeakSpace
    (mu := volume) (Omega := Ω) (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) 0
    (u := fun k ↦ HLp (φ k)) hHLp_bdd
  have hh_eval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hh_lim
  let h_limLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := h_lim
  have hd2g_cont : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ g) x (b i) (b j)) Ω := by
    have hd2 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ g)) Ω :=
      (hg_cd.fderiv_of_isOpen (m := (⊤ : ℕ∞)) Ω.isOpen (by simp)).fderiv_of_isOpen
        Ω.isOpen (by simp)
    exact ((hd2.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn
  have hae_eq : (h_limLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ fderiv ℝ (fderiv ℝ g) x (b i) (b j) :=
    ae_eq_of_forall_integral_inner_eq
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp h_limLp).integrable one_le_two))
      (hd2g_cont.locallyIntegrableOn Ω.isOpen.measurableSet) fun η ↦
        weak_hessian_test_pairing hΩm_le hΩm_exh hvm_cd hwm_val hg_cd hug
          hφ_mono hψ_mono hv_weak i j (hH_mem := hH_mem) hh_eval η
  exact (Lp.memLp h_limLp).ae_eq hae_eq

/-- Uniform `H¹` gradient bound for the zero-extension of a weak Poisson solution on `Ω₀ ≤ Ω`
given a Poincaré constant `C_p` on `Ω`. Parameterized over an abstract Haar measure `μ`. -/
private lemma extendByZero_grad_bound
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω Ω₀ : Opens (EuclideanSpace ℝ (Fin d))} (hle : Ω₀ ≤ Ω)
    {C_p : ℝ} (hCp_pos : 0 < C_p)
    (hpoinc : ∀ z : W1p0 μ Ω 2,
      ‖W1p.value (z : W1p μ Ω 2)‖ ≤ C_p * ‖W1p.gradient (z : W1p μ Ω 2)‖)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_mem : MemLp f 2 (μ.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {w : W1p0 μ Ω₀ 2}
    (hw_weak : energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p μ Ω₀ 2) (w : W1p μ Ω₀ 2) =
      ∫ x in (Ω₀ : Set _), f x * W1p.value (w : W1p μ Ω₀ 2) x ∂μ) :
    ‖W1p.gradient ((W1p0.extendByZeroL hle w : W1p0 μ Ω 2) : W1p μ Ω 2)‖ ≤
      C_p * ‖hf_mem.toLp f‖ := by
  let vt : W1p0 μ Ω 2 := W1p0.extendByZeroL hle w
  have hsub : (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set _) := hle
  have hnorm_grad : ‖W1p.gradient (vt : W1p μ Ω 2)‖ = ‖W1p.gradient (w : W1p μ Ω₀ 2)‖ := by
    dsimp only [vt]
    rw [W1p0.gradient_extendByZeroL, LinearIsometry.norm_map]
  have hsq : ‖W1p.gradient (vt : W1p μ Ω 2)‖ ^ 2 ≤
      ‖hf_mem.toLp f‖ * ‖W1p.value (vt : W1p μ Ω 2)‖ := by
    have hen := energyFormH1_one_zero_zero_eq_inner (w : W1p μ Ω₀ 2) (w : W1p μ Ω₀ 2)
    rw [hnorm_grad, ← real_inner_self_eq_norm_sq, ← hen, hw_weak]
    have hint_eq : ∫ x in (Ω₀ : Set _), f x * W1p.value (w : W1p μ Ω₀ 2) x ∂μ =
        ⟪hf_mem.toLp f, W1p.value (vt : W1p μ Ω 2)⟫_ℝ := by
      rw [L2.inner_def]
      have h1 : ∫ x in (Ω : Set _), ⟪hf_mem.toLp f x, W1p.value (vt : W1p μ Ω 2) x⟫_ℝ ∂μ =
          ∫ x in (Ω : Set _), (Ω₀ : Set _).indicator
            (fun y ↦ f y * W1p.value (w : W1p μ Ω₀ 2) y) x ∂μ := by
        have hvt_ae : (W1p.value (vt : W1p μ Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[μ.restrict (Ω : Set _)]
            (Ω₀ : Set _).indicator (W1p.value (w : W1p μ Ω₀ 2) : _ → ℝ) := by
          dsimp only [vt]
          rw [W1p0.value_extendByZeroL]
          exact coeFn_extendByZeroLpₗᵢ _ _ _ _
        refine integral_congr_ae ?_
        filter_upwards [hf_mem.coeFn_toLp, hvt_ae] with x hfx hvx
        rw [RCLike.inner_apply, conj_trivial, hfx, hvx]
        by_cases hx : x ∈ (Ω₀ : Set _)
        · simp [hx, mul_comm]
        · simp [hx]
      rw [h1, setIntegral_indicator Ω₀.isOpen.measurableSet, Set.inter_eq_right.mpr hsub]
    rw [hint_eq]
    exact real_inner_le_norm _ _
  have hMf_nn : 0 ≤ ‖hf_mem.toLp f‖ := norm_nonneg _
  have hsq2 : ‖W1p.gradient (vt : W1p μ Ω 2)‖ ^ 2 ≤
      (C_p * ‖hf_mem.toLp f‖) * ‖W1p.gradient (vt : W1p μ Ω 2)‖ := by
    calc ‖W1p.gradient (vt : W1p μ Ω 2)‖ ^ 2
        ≤ ‖hf_mem.toLp f‖ * ‖W1p.value (vt : W1p μ Ω 2)‖ := hsq
      _ ≤ ‖hf_mem.toLp f‖ * (C_p * ‖W1p.gradient (vt : W1p μ Ω 2)‖) :=
          mul_le_mul_of_nonneg_left (hpoinc vt) hMf_nn
      _ = (C_p * ‖hf_mem.toLp f‖) * ‖W1p.gradient (vt : W1p μ Ω 2)‖ := by ring
  by_cases h0 : ‖W1p.gradient (vt : W1p μ Ω 2)‖ = 0
  · rw [h0]; exact mul_nonneg hCp_pos.le hMf_nn
  · have hpos : 0 < ‖W1p.gradient (vt : W1p μ Ω 2)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Zero-extending a test function supported in `Ω₀ ≤ Ω` from `W^{1,2}_0(Ω₀)` to `W^{1,2}_0(Ω)`
recovers the canonical test-function embedding in `W^{1,2}_0(Ω)`. -/
private lemma extendByZeroL_ofTestFunction
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω Ω₀ : Opens (EuclideanSpace ℝ (Fin d))} (hle : Ω₀ ≤ Ω)
    (η : 𝓓(Ω, ℝ)) (hsupp : tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Ω₀) :
    let η₀ : 𝓓(Ω₀, ℝ) := ⟨η, η.contDiff, η.hasCompactSupport, hsupp⟩
    W1p0.extendByZeroL hle
      ⟨W1p.ofTestFunctionₗ μ Ω₀ 2 η₀, W1p.ofTestFunctionₗ_mem_w1p0Submodule η₀⟩ =
      ⟨W1p.ofTestFunctionₗ μ Ω 2 η, W1p.ofTestFunctionₗ_mem_w1p0Submodule η⟩ := by
  intro η₀
  apply Subtype.ext
  refine W1p.ext_value (Lp.ext ?_)
  have h1 : (W1p.value (W1p0.extendByZeroL hle
      ⟨W1p.ofTestFunctionₗ μ Ω₀ 2 η₀, W1p.ofTestFunctionₗ_mem_w1p0Submodule η₀⟩ : W1p μ Ω 2) :
      EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[μ.restrict (Ω : Set _)]
      (Ω₀ : Set _).indicator (W1p.value (W1p.ofTestFunctionₗ μ Ω₀ 2 η₀) : _ → ℝ) := by
    rw [W1p0.value_extendByZeroL]; exact coeFn_extendByZeroLpₗᵢ _ _ _ _
  have h2 : ∀ᵐ x ∂(μ.restrict (Ω : Set _)),
      x ∈ (Ω₀ : Set _) → W1p.value (W1p.ofTestFunctionₗ μ Ω₀ 2 η₀) x = (η : _ → ℝ) x :=
    ae_restrict_of_ae ((ae_restrict_iff' Ω₀.isOpen.measurableSet).mp
      (W1p.value_ofTestFunctionₗ_ae (mu := μ) (p := 2) η₀))
  filter_upwards [h1, h2, W1p.value_ofTestFunctionₗ_ae (mu := μ) (p := 2) η]
    with x hx1 hx2 hx3
  rw [hx1, hx3]
  by_cases hx : x ∈ (Ω₀ : Set _)
  · rw [Set.indicator_of_mem hx, hx2 hx]
  · have h0 : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
    rw [Set.indicator_of_notMem hx, h0]

/-- Gradient pairing of a zero-extended subdomain Poisson solution against a test function
supported inside `Ω₀` equals the Dirichlet energy pairing of the eigenfunction `u`. -/
private lemma inner_grad_extendByZeroL_ofTestFunction
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω Ω₀ : Opens (EuclideanSpace ℝ (Fin d))} (hle : Ω₀ ≤ Ω)
    (w : W1p0 μ Ω₀ 2) (u : W1p0 μ Ω 2) (lam : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hug : (W1p.value (u : W1p μ Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict ↑Ω] g)
    (hweak : ∀ v : W1p0 μ Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p μ Ω 2) (v : W1p μ Ω 2) =
        lam * ⟪W1p.value (u : W1p μ Ω 2), W1p.value (v : W1p μ Ω 2)⟫_ℝ)
    (hw_weak : ∀ φ : W1p0 μ Ω₀ 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p μ Ω₀ 2) (φ : W1p μ Ω₀ 2) =
        ∫ x in (Ω₀ : Set _), (lam * g x) * W1p.value (φ : W1p μ Ω₀ 2) x ∂μ)
    (η : 𝓓(Ω, ℝ)) (hsupp : tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Ω₀) :
    let η_w1 : W1p0 μ Ω 2 :=
      ⟨W1p.ofTestFunctionₗ μ Ω 2 η, W1p.ofTestFunctionₗ_mem_w1p0Submodule η⟩
    ⟪W1p.gradient (η_w1 : W1p μ Ω 2),
      W1p.gradient (W1p0.extendByZeroL hle w : W1p μ Ω 2)⟫_ℝ =
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p μ Ω 2) (η_w1 : W1p μ Ω 2) := by
  intro η_w1
  let η₀ : 𝓓(Ω₀, ℝ) := ⟨η, η.contDiff, η.hasCompactSupport, hsupp⟩
  let η₀_w1 : W1p0 μ Ω₀ 2 :=
    ⟨W1p.ofTestFunctionₗ μ Ω₀ 2 η₀, W1p.ofTestFunctionₗ_mem_w1p0Submodule η₀⟩
  have hext : W1p0.extendByZeroL hle η₀_w1 = η_w1 :=
    extendByZeroL_ofTestFunction hle η hsupp
  have hL : ⟪W1p.gradient (η_w1 : W1p μ Ω 2),
      W1p.gradient (W1p0.extendByZeroL hle w : W1p μ Ω 2)⟫_ℝ =
      energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p μ Ω₀ 2) (η₀_w1 : W1p μ Ω₀ 2) := by
    rw [← hext, W1p0.gradient_extendByZeroL, W1p0.gradient_extendByZeroL,
      LinearIsometry.inner_map_map, real_inner_comm,
      ← energyFormH1_one_zero_zero_eq_inner (w : W1p μ Ω₀ 2) (η₀_w1 : W1p μ Ω₀ 2)]
  rw [hL, hw_weak η₀_w1, hweak η_w1, L2.inner_def]
  have hcongr : ∫ x in (Ω₀ : Set _), (lam * g x) * W1p.value (η₀_w1 : W1p μ Ω₀ 2) x ∂μ =
      ∫ x in (Ω₀ : Set _), (lam * g x) * (η : EuclideanSpace ℝ (Fin d) → ℝ) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := μ) (p := 2) η₀] with x hx
    rw [hx]; rfl
  have hint1 : ∫ x in (Ω₀ : Set _), (lam * g x) * W1p.value (η₀_w1 : W1p μ Ω₀ 2) x ∂μ =
      ∫ x in (Ω : Set _), (lam * g x) * (η : EuclideanSpace ℝ (Fin d) → ℝ) x ∂μ := by
    rw [hcongr,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
        simp [h0],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _)) fun x hx ↦ by
        have h0 : (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (η.tsupport_subset h)
        simp [h0]]
  rw [hint1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hug, W1p.value_ofTestFunctionₗ_ae (mu := μ) (p := 2) η] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring

/-- Identify the weak `W^{1,2}_0(Ω)` limit `vstar` of zero-extended exhaustion Poisson solutions
with the eigenfunction `u`. Parameterized over an abstract Haar measure `μ`. -/
private lemma weakLimit_eq_eigenfun
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C_p : ℝ}
    (hpoinc : ∀ z : W1p0 μ Ω 2,
      ‖W1p.value (z : W1p μ Ω 2)‖ ≤ C_p * ‖W1p.gradient (z : W1p μ Ω 2)‖)
    {Ωm : ℕ → Opens (EuclideanSpace ℝ (Fin d))}
    (hΩm_le : ∀ m, Ωm m ≤ Ω)
    (hΩm_exh : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ Ω →
      ∃ M : ℕ, ∀ m ≥ M, K ⊆ Ωm m)
    {wm : ∀ m, W1p0 μ (Ωm m) 2}
    {u vstar : W1p0 μ Ω 2} {lam : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hug : (W1p.value (u : W1p μ Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict ↑Ω] g)
    (hweak : ∀ v : W1p0 μ Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p μ Ω 2) (v : W1p μ Ω 2) =
        lam * ⟪W1p.value (u : W1p μ Ω 2), W1p.value (v : W1p μ Ω 2)⟫_ℝ)
    (hwm_weak : ∀ (m : ℕ) (φ : W1p0 μ (Ωm m) 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (wm m : W1p μ (Ωm m) 2) (φ : W1p μ (Ωm m) 2) =
        ∫ x in (Ωm m : Set _), (lam * g x) * W1p.value (φ : W1p μ (Ωm m) 2) x ∂μ)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hvstar_eval : ∀ L : StrongDual ℝ (W1p0 μ Ω 2),
      Tendsto (fun k ↦ L (W1p0.extendByZeroL (hΩm_le (φ k)) (wm (φ k)))) atTop (𝓝 (L vstar))) :
    vstar = u := by
  refine eq_of_energyFormH1_eq_of_poincare hpoinc fun z ↦ ?_
  have htest : ∀ η : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ 1) 0 0 (vstar : W1p μ Ω 2) (W1p.ofTestFunctionₗ μ Ω 2 η) =
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p μ Ω 2) (W1p.ofTestFunctionₗ μ Ω 2 η) := fun η ↦ by
    let η_w1 : W1p0 μ Ω 2 :=
      ⟨W1p.ofTestFunctionₗ μ Ω 2 η, W1p.ofTestFunctionₗ_mem_w1p0Submodule η⟩
    let Lη : StrongDual ℝ (W1p0 μ Ω 2) :=
      (innerSL ℝ (W1p.gradient (η_w1 : W1p μ Ω 2))).comp
        (W1p0.gradientL (mu := μ) (Omega := Ω) (p := 2))
    have hlim := hvstar_eval Lη
    obtain ⟨M₀, hM₀⟩ := hΩm_exh (tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ))
      η.hasCompactSupport.isCompact η.tsupport_subset
    have hev : ∀ᶠ k in atTop, Lη (W1p0.extendByZeroL (hΩm_le (φ k)) (wm (φ k))) =
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p μ Ω 2) (η_w1 : W1p μ Ω 2) := by
      filter_upwards [Filter.eventually_ge_atTop M₀] with k hk
      have hsupp_k : tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Ωm (φ k) :=
        hM₀ (φ k) (hk.trans (hφ_mono.id_le k))
      dsimp only [Lη]
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p0.gradientL_apply]
      exact inner_grad_extendByZeroL_ofTestFunction (hΩm_le (φ k)) (wm (φ k)) u lam hug hweak
        (hwm_weak (φ k)) η hsupp_k
    have hL_star : Lη vstar =
        energyFormH1 (fun _ ↦ 1) 0 0 (vstar : W1p μ Ω 2) (η_w1 : W1p μ Ω 2) := by
      dsimp only [Lη]
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p0.gradientL_apply,
        real_inner_comm, energyFormH1_one_zero_zero_eq_inner]
    rw [← hL_star]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hclosed : IsClosed {w : W1p μ Ω 2 |
      energyFormH1 (fun _ ↦ 1) 0 0 (vstar : W1p μ Ω 2) w =
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p μ Ω 2) w} := by
    have hgrad_cont : Continuous (fun w : W1p μ Ω 2 ↦ W1p.gradient w) := by
      have heq : (fun w : W1p μ Ω 2 ↦ W1p.gradient w) =
          (W1p.gradientL (mu := μ) (Omega := Ω) (p := 2)) :=
        funext fun w ↦ (W1p.gradientL_apply (mu := μ) (Omega := Ω) (p := 2) w).symm
      rw [heq]
      exact (W1p.gradientL (mu := μ) (Omega := Ω) (p := 2)).continuous
    simp_rw [energyFormH1_one_zero_zero_eq_inner]
    exact isClosed_eq
      ((innerSL ℝ (W1p.gradient (vstar : W1p μ Ω 2))).continuous.comp hgrad_cont)
      ((innerSL ℝ (W1p.gradient (u : W1p μ Ω 2))).continuous.comp hgrad_cont)
  exact w1p0Submodule_subset_of_isClosed hclosed htest z.2

/-- Uniform `L²` bound on an individual Hessian entry `D² v (b i) (b j)` from the Grisvard–Reilly
`H²` estimate on a smooth subdomain `Ω₀ ≤ Ω`. -/
private lemma hessian_sq_bound_of_reilly
    {Ω Ω₀ : Opens (EuclideanSpace ℝ (Fin d))} (hle : Ω₀ ≤ Ω)
    (hΩ₀ : IsSmoothBoundedDomain (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))
    {v f : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_fr : ∀ x ∈ frontier (Ω₀ : Set (EuclideanSpace ℝ (Fin d))), v x = 0)
    (hv_lap : ∀ x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
      Laplacian.laplacian v x = -f x)
    (hf_mem : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω₀ 2}
    (hw_grad : (W1p.gradient (w : W1p volume Ω₀ 2) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω₀ : Set _)] gradient v)
    {C_H2 C_p : ℝ} (hC_H2 : 0 < C_H2)
    (hreilly :
      (∫ x in (Ω₀ : Set _), ∑ i' : Fin d, ∑ j' : Fin d,
        (fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.basisFun (Fin d) ℝ i')
          (EuclideanSpace.basisFun (Fin d) ℝ j')) ^ 2) ≤
      C_H2 * ((∫ x in (Ω₀ : Set _), (Laplacian.laplacian v x) ^ 2) +
        ∫ x in (Ω₀ : Set _), ‖gradient v x‖ ^ 2))
    (hgrad_bd : ‖W1p.gradient (w : W1p volume Ω₀ 2)‖ ≤ C_p * ‖hf_mem.toLp f‖)
    (i j : Fin d) :
    ∫ x in (Ω₀ : Set _),
        (fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.basisFun (Fin d) ℝ i)
          (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2 ≤
      C_H2 * (‖hf_mem.toLp f‖ ^ 2 + (C_p * ‖hf_mem.toLp f‖) ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hsub : (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set _) := hle
  have hpt : ∀ x ∈ (Ω₀ : Set _),
      (fderiv ℝ (fderiv ℝ v) x (b i) (b j)) ^ 2 ≤
        ∑ i' : Fin d, ∑ j' : Fin d, (fderiv ℝ (fderiv ℝ v) x (b i') (b j')) ^ 2 := fun x _ ↦
    (Finset.single_le_sum (f := fun j' ↦ (fderiv ℝ (fderiv ℝ v) x (b i) (b j')) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun i' ↦ ∑ j' : Fin d, (fderiv ℝ (fderiv ℝ v) x (b i') (b j')) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hd2_cont : Continuous (fderiv ℝ (fderiv ℝ v)) :=
    ((hv_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).continuous
  have hsum_cont : ∀ {ι : Type} (s : Finset ι) (F : ι → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ k ∈ s, Continuous (F k)) → Continuous (fun x ↦ ∑ k ∈ s, F k x) := fun s F hF ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simpa only [Finset.sum_cons, Function.comp_def] using continuous_add.comp
        ((hF a (Finset.mem_cons_self a s)).prodMk
          (ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk)))
  have hcont_hess : Continuous (fun x ↦ ∑ i' : Fin d, ∑ j' : Fin d,
      (fderiv ℝ (fderiv ℝ v) x (b i') (b j')) ^ 2) :=
    hsum_cont Finset.univ
      (fun i' x ↦ ∑ j' : Fin d, (fderiv ℝ (fderiv ℝ v) x (b i') (b j')) ^ 2)
      fun i' _ ↦ hsum_cont Finset.univ
        (fun j' x ↦ (fderiv ℝ (fderiv ℝ v) x (b i') (b j')) ^ 2)
        fun j' _ ↦ (continuous_pow 2).comp
          ((hd2_cont.clm_apply continuous_const).clm_apply continuous_const)
  have hcont_ij : Continuous (fun x ↦ (fderiv ℝ (fderiv ℝ v) x (b i) (b j)) ^ 2) :=
    (continuous_pow 2).comp ((hd2_cont.clm_apply continuous_const).clm_apply continuous_const)
  have hmono := setIntegral_mono_on
    ((hcont_ij.continuousOn.integrableOn_compact (μ := volume)
      hΩ₀.isCompact_closure).mono_set subset_closure)
    ((hcont_hess.continuousOn.integrableOn_compact (μ := volume)
      hΩ₀.isCompact_closure).mono_set subset_closure)
    Ω₀.isOpen.measurableSet hpt
  have hlap_le : (∫ x in (Ω₀ : Set _), (Laplacian.laplacian v x) ^ 2) ≤ ‖hf_mem.toLp f‖ ^ 2 := by
    have hlap_eq : ∫ x in (Ω₀ : Set _), (Laplacian.laplacian v x) ^ 2 =
        ∫ x in (Ω₀ : Set _), (f x) ^ 2 := by
      refine setIntegral_congr_fun Ω₀.isOpen.measurableSet fun x hx ↦ ?_
      rw [hv_lap x (subset_closure hx), neg_sq]
    rw [hlap_eq]
    have hMf_sq : ‖hf_mem.toLp f‖ ^ 2 = ∫ x in (Ω : Set _), (f x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [hMf_sq]
    exact setIntegral_mono_set hf_mem.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall fun _ h ↦ hsub h)
  have hgrad_le : (∫ x in (Ω₀ : Set _), ‖gradient v x‖ ^ 2) ≤ (C_p * ‖hf_mem.toLp f‖) ^ 2 := by
    have hge : ∫ x in (Ω₀ : Set _), ‖gradient v x‖ ^ 2 =
        ‖W1p.gradient (w : W1p volume Ω₀ 2)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw_grad] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    rw [hge]
    exact pow_le_pow_left₀ (norm_nonneg _) hgrad_bd 2
  have _ := hv_fr
  exact (hmono.trans hreilly).trans
    (mul_le_mul_of_nonneg_left (add_le_add hlap_le hgrad_le) hC_H2.le)

end Helpers

/-- **Global $H^2$ regularity for Dirichlet Laplacian eigenfunctions on smooth curvilinear cubes**:
for every dimension `d ≥ 2`, global `C^∞` diffeomorphism
`F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`, bounded open curvilinear cube `Ω = F '' (0, 1)^d`,
weak eigenfunction `u ∈ W^{1,2}_0(Ω)` with eigenvalue `lam > 0`, and bounded interior smooth
representative `g ∈ C^∞(Ω)` with `u =ᵐ g` on `Ω`, every second partial derivative
`x ↦ D² g x e_i e_j` belongs to `L²(Ω)`. -/
theorem memLp_sndFDeriv_of_dirichlet_eigenfun_curvilinearCube
    {d : ℕ} (hd : 2 ≤ d)
    (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1})
    {u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2}
    {lam : ℝ} (hlam : 0 < lam)
    (hweak : ∀ v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiffOn ℝ ∞ g Ω)
    (hug : (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict ↑Ω] g)
    {B : ℝ} (hg_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |g x| ≤ B) :
    ∀ i j : Fin d,
      MemLp (fun x ↦ fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j))
        2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  -- Step 1: Boundedness of `Ω` and Poincaré constant on `Ω`.
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hΩ_eq]
    have hsub : F '' {η : Fin d → ℝ | ∀ j : Fin d, η j ∈ Set.Ioo (0 : ℝ) 1} ⊆
        F '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
      rintro x ⟨η, hη, rfl⟩
      exact ⟨η, fun j _ ↦ Set.Ioo_subset_Icc_self (hη j), rfl⟩
    exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image hF.continuous).isBounded.subset hsub
  obtain ⟨C_p, hCp_pos, hpoinc⟩ := poincare_bounded_open (by omega) hΩ_bdd
  -- Step 2: Smooth exhaustion `Ω_m ↗ Ω` with uniform Grisvard–Reilly `H²` bound `C_H2`.
  obtain ⟨Ωm, C_H2, hC_H2, hΩm_sm, hΩm_sub, hΩm_exh, hH2⟩ :=
    exists_curvilinearCube_smooth_exhaustion_with_h2_bound hd F hF hFinv
  have hΩm_cl_sub : ∀ m, closure (Ωm m : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω := fun m ↦ by
    rw [hΩ_eq]; exact hΩm_sub m
  have hΩm_le : ∀ m, Ωm m ≤ Ω := fun m ↦ subset_closure.trans (hΩm_cl_sub m)
  have hΩm_exh' : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ Ω →
      ∃ M : ℕ, ∀ m ≥ M, K ⊆ Ωm m := fun K hK hKsub ↦
    hΩm_exh K hK (by rw [← hΩ_eq]; exact hKsub)
  -- Step 3: Build smooth Poisson approximants `v_m ∈ C_c^∞(ℝ^d)` and `w_m ∈ W^{1,2}_0(Ω_m)`.
  choose vm wm hvm_cd _hvm_cs hvm_fr hvm_lap hwm_val hwm_grad hwm_weak using
    fun m ↦ smooth_poisson_approximant hd (hΩm_sm m) (hΩm_cl_sub m) hg_cd lam
  let vtilde : ℕ → W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 :=
    fun m ↦ W1p0.extendByZeroL (hΩm_le m) (wm m)
  have hΩ_fin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hlg_mem : MemLp (fun x ↦ lam * g x) 2 (volume.restrict (Ω : Set _)) := by
    refine MemLp.of_bound
      ((continuousOn_const.mul hg_cd.continuousOn).aestronglyMeasurable Ω.isOpen.measurableSet)
      (lam * max B 0) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left ((hg_bd x hx).trans (le_max_left B 0)) hlam.le
  set M_f : ℝ := ‖hlg_mem.toLp (fun x ↦ lam * g x)‖
  have hgrad_bd : ∀ m : ℕ, ‖W1p.gradient (vtilde m : W1p volume Ω 2)‖ ≤ C_p * M_f := fun m ↦
    extendByZero_grad_bound (hΩm_le m) hCp_pos hpoinc hlg_mem (hwm_weak m (wm m))
  have hvtilde_bdd : IsBounded (range vtilde) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(C_p + 1) * (C_p * M_f), ?_⟩
    rintro _ ⟨m, rfl⟩
    have hgv := hgrad_bd m
    have hvv := (hpoinc (vtilde m)).trans (mul_le_mul_of_nonneg_left hgv hCp_pos.le)
    have hnorm : ‖vtilde m‖ ≤
        ‖W1p.value (vtilde m : W1p volume Ω 2)‖ + ‖W1p.gradient (vtilde m : W1p volume Ω 2)‖ := by
      change ‖(vtilde m : W1p volume Ω 2)‖ ≤ _
      exact W1p.norm_le_norm_value_add_norm_gradient _
    nlinarith
  -- Step 4: Weak `W^{1,2}_0(Ω)` subsequence `ṽ_{φ(k)} ⇀ v*`, and identify `v* = u`.
  obtain ⟨vstar, φ, hφ_mono, hvstar_lim⟩ := W1p0.exists_subseq_tendsto_toWeakSpace
    (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) hvtilde_bdd
  have hvstar_eval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hvstar_lim
  have hvstar_eq_u : vstar = u :=
    weakLimit_eq_eigenfun hpoinc hΩm_le hΩm_exh' hug hweak hwm_weak hφ_mono hvstar_eval
  rw [hvstar_eq_u] at hvstar_eval
  -- Step 5: Apply the uniform Grisvard–Reilly `H²` bound and pass to the weak `L²(Ω)` limit.
  intro i j
  have hH_bd : ∀ m : ℕ,
      ∫ x in (Ωm m : Set _),
        (fderiv ℝ (fderiv ℝ (vm m)) x
          (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2 ≤
        C_H2 * (M_f ^ 2 + (C_p * M_f) ^ 2) := fun m ↦ by
    have hgm : ‖W1p.gradient (wm m : W1p volume (Ωm m) 2)‖ ≤ C_p * M_f := by
      have hnorm : ‖W1p.gradient (vtilde m : W1p volume Ω 2)‖ =
          ‖W1p.gradient (wm m : W1p volume (Ωm m) 2)‖ := by
        dsimp only [vtilde]; rw [W1p0.gradient_extendByZeroL, LinearIsometry.norm_map]
      rw [← hnorm]; exact hgrad_bd m
    exact hessian_sq_bound_of_reilly (hΩm_le m) (hΩm_sm m) (hvm_cd m) (hvm_fr m) (hvm_lap m)
      hlg_mem (hwm_grad m) hC_H2 (hH2 m (vm m) (hvm_cd m) (hvm_fr m)) hgm i j
  exact memLp_sndFDeriv_of_exhaustion_approx hΩ_fin hΩm_sm hΩm_le hΩm_exh'
    hvm_cd hwm_val hg_cd hug hφ_mono hvstar_eval i j hH_bd

end PaperLib
