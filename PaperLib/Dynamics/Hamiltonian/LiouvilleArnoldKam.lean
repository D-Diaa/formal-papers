/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Arnold
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.ActionAngle
public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import PaperLib.Dynamics.Hamiltonian.Diophantine

import TauCeti.Geometry.Symplectic.Hamiltonian.ReturnMapPerturbation
import PaperLib.Dynamics.Hamiltonian.KamTorusBridge
import PaperLib.Dynamics.Hamiltonian.SmoothKam

/-!
# Liouville–Arnold Integrable Tori, Harmonic Oscillators, and KAM Persistence

This module synthesizes the geometric theory of completely integrable Hamiltonian systems and
action-angle coordinates with real-analytic and smooth ($C^\infty$) Kolmogorov–Arnold–Moser (KAM)
persistence under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Liouville–Arnold Invariant Lagrangian Tori**: every compact connected regular common level
   component of an $n$-DOF integrable system (`TauCeti.SmoothTwoForm.IsIntegrableSystem`) admits
   a discrete rank-$n$ $\mathbb{Z}$-lattice flow stabilizer (`IsZLattice`), a Lagrangian torus
   embedding (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianEmbedding`), homeomorphisms to
   both the stabilizer quotient and the standard $n$-torus `UnitAddTorus ι`, conserved Hamiltonian
   action values on periodic orbits (`TauCeti.SmoothTwoForm.referenceAction`), and quasi-linear
   Hamiltonian flows for every smooth observable in involution with the integrals.
2. **Harmonic Oscillator Action-Angle Coordinates and Arnold Critical Points**: full-parameter
   integrability of `TauCeti.oscillatorHamiltonian` ($m, \nu > 0$), symplectic invariance of
   `TauCeti.oscillatorActionAngle`, exact loop action integral $2\pi I$, closed torus embeddings
   `TauCeti.oscillatorTorusEmbedding` with uniform rotational flows, and the autonomous degenerate
   Arnold critical-point lower bound.
3. **Analytic and Smooth KAM Persistence with Homological Bounds**: unified persistence of
   `Dynamics.IsQuasiperiodicInvariantTorus` for real-analytic and $C^\infty$ Kolmogorov
   non-degenerate Hamiltonians with Diophantine frequencies, paired with Rüssmann Fourier
   homological bounds, hyperbolic Laplace resolvents, and a concrete quadratic witness at
   $(1, \sqrt{2})$.
4. **Sharpness Counterexamples**: failure of Kolmogorov non-degeneracy and persistence under
   arbitrarily small linear perturbations despite a Diophantine frequency $(1, \sqrt{2})$,
   failure of Diophantine nonresonance and persistence at $(1, 1)$ despite Kolmogorov
   non-degeneracy, zero-frequency non-invariance, and localized Hamiltonian twist nondegeneracy in
   all iterates for planar area-preserving periodic orbits.

## Main results

- `PaperLib.Dynamics.Hamiltonian.apply_hamiltonianFlowAction_of_poissonBracket`,
  `PaperLib.Dynamics.Hamiltonian.liouvilleArnold_quasiLinearFlow_of_poissonBracket`,
  `PaperLib.Dynamics.Hamiltonian.liouvilleArnold_stabilizer_referenceAction`,
  `PaperLib.Dynamics.Hamiltonian.liouvilleArnold_invariantLagrangianTorus`: Liouville–Arnold torus
  structure, lattice identification, action evaluation, and quasi-linear flows.
- `PaperLib.Dynamics.Hamiltonian.isIntegrableSystem_oscillatorHamiltonian`,
  `PaperLib.Dynamics.Hamiltonian.oscillatorTorusEmbedding_hasDerivAt_flow`,
  `PaperLib.Dynamics.Hamiltonian.liouvilleArnold_oscillator_actionAngle`: harmonic oscillator
  integrability, action-angle symplecticity, loop action integral, multi-oscillator torus flows,
  and Arnold critical points.
- `PaperLib.Dynamics.Hamiltonian.kam_homological_russmann_and_laplace`,
  `PaperLib.Dynamics.Hamiltonian.kam_analytic_and_smooth_invariantTorus`,
  `PaperLib.Dynamics.Hamiltonian.kam_analytic_kinetic_diophantine_witness`: unified analytic and
  $C^\infty$ KAM persistence, homological solvers, and positive planar witness.
- `PaperLib.Dynamics.Hamiltonian.not_isQuasiperiodicInvariantTorus_diophantineLinear_drift`,
  `PaperLib.Dynamics.Hamiltonian.not_isQuasiperiodicInvariantTorus_kinetic_resonantCos`,
  `PaperLib.Dynamics.Hamiltonian.kam_diophantine_torus_sharpness`: Kolmogorov non-degeneracy,
  Diophantine nonresonance, zero-frequency, and periodic-orbit return-map twist sharpness.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, New York, 1989, ISBN 978-0-387-96890-2.
- A. N. Kolmogorov, *On conservation of conditionally periodic motions for a small change in
  Hamilton's function*, Dokl. Akad. Nauk SSSR **98** (1954), 527–530.
- V. I. Arnold, *Proof of a theorem of A. N. Kolmogorov on the invariance of quasi-periodic
  motions under small perturbations of the Hamiltonian*, Russian Math. Surveys **18** (1963),
  9–36.
- J. Moser, *On invariant curves of area-preserving mappings of an annulus*, Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II (1962), 1–20.
- H. Rüssmann, *On optimal estimates for the solutions of linear partial differential equations of
  first order with constant coefficients on the torus*, in *Dynamical Systems, Theory and
  Applications*, Lecture Notes in Physics 38, Springer, 1975, pp. 598–624, ISBN 3-540-07171-7.
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, ISBN 978-0-19-879489-9.
- [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), 2nd ed. 2013, Springer New York,
  Ch. 22, doi:10.1007/978-1-4419-9982-5.

## Tags

Liouville-Arnold theorem, integrable system, action-angle coordinates, KAM theory,
Diophantine frequency, Rüssmann estimate, Hamiltonian flow, Lagrangian torus
-/

public section

namespace PaperLib.Dynamics.Hamiltonian

open Filter Function MeasureTheory Module Set Topology
open _root_.Dynamics
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Liouville–Arnold Invariant Lagrangian Torus Theorem -/

section LiouvilleArnold

section FlowVectorField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type*} [Fintype ι] {F : M → ι → ℝ}

include hσ in
private lemma contMDiff_hamiltonianVectorField_component
    (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F) (i : ι) :
    ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, σ.hamiltonianVectorField (F · i) y⟩ : TangentBundle I M)) :=
  TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_hamiltonianVectorField hσ.isNondegenerate
    le_rfl (by simpa using contMDiff_pi_module_iff.1 hF i)

include hσ in
private lemma exists_freq_hamiltonianVectorField_eq_sum_at
    (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
    (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
    (hdim : 2 * Fintype.card ι = finrank ℝ E)
    {x : M} (hx : TauCeti.IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x)
    {H_obs : M → ℝ} (hH_comm : ∀ i y, σ.poissonBracket (F · i) H_obs y = 0) :
    ∃ freq : ι → ℝ,
      σ.hamiltonianVectorField H_obs x =
        ∑ i, freq i • σ.hamiltonianVectorField (F · i) x := by
  classical
  have hsurj : Surjective (mfderiv I 𝓘(ℝ, ι → ℝ) F x) := TauCeti.isRegularPoint_iff.1 hx
  choose e he using fun i : ι ↦ hsurj (Pi.single i (1 : ℝ))
  let freq : ι → ℝ := fun i ↦ mvfderiv I H_obs x (e i)
  have hFd : MDifferentiableAt I 𝓘(ℝ, ι → ℝ) F x := hF.mdifferentiableAt (by simp)
  have hker : (mfderiv I 𝓘(ℝ, ι → ℝ) F x).ker =
      Submodule.span ℝ (Set.range fun i ↦ σ.hamiltonianVectorField (F · i) x) :=
    hσ.isNondegenerate.ker_mfderiv_eq_span_hamiltonianVectorField hx (hcomm · · x) hdim
  have hker_le : (mfderiv I 𝓘(ℝ, ι → ℝ) F x).ker ≤ (mvfderiv I H_obs x).ker := by
    rw [hker, Submodule.span_le, Set.range_subset_iff]
    intro i
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hneg : -mvfderiv I H_obs x (σ.hamiltonianVectorField (F · i) x) = 0 :=
      (hσ.isNondegenerate.poissonBracket_eq_neg_mvfderiv (F · i) H_obs x).symm.trans
        (hH_comm i x)
    exact neg_eq_zero.mp hneg
  have hmvf : ∀ w : TangentSpace I x,
      mvfderiv I H_obs x w = ∑ i, freq i * mvfderiv I (F · i) x w := by
    intro w
    let v : TangentSpace I x := w - ∑ i, mvfderiv I (F · i) x w • e i
    have hv_ker : v ∈ (mfderiv I 𝓘(ℝ, ι → ℝ) F x).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      change mvfderiv I F x v = 0
      funext j
      have he' : ∀ i, mvfderiv I F x (e i) = Pi.single i (1 : ℝ) := fun i ↦ by
        rw [mvfderiv_apply_eq_mfderiv_apply]; exact he i
      simp only [v, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, he', Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, TauCeti.mvfderiv_apply hFd j,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sub_self]
    have hv0 : mvfderiv I H_obs x v = 0 := hker_le hv_ker
    have hsub : mvfderiv I H_obs x w -
        ∑ i, mvfderiv I (F · i) x w * mvfderiv I H_obs x (e i) = 0 := by
      simpa only [v, map_sub, map_sum, map_smul, smul_eq_mul] using hv0
    linarith [show ∑ i, freq i * mvfderiv I (F · i) x w =
        ∑ i, mvfderiv I (F · i) x w * mvfderiv I H_obs x (e i) from
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
  refine ⟨freq, (hσ.isNondegenerate.isInvertible_flat x).injective ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rw [map_sum]
  simp only [map_smul, sum_apply, smul_apply, smul_eq_mul,
    TauCeti.SmoothTwoForm.flat_apply, hσ.isNondegenerate.eval₂_hamiltonianVectorField]
  exact hmvf w

end FlowVectorField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type*} [Fintype ι] {F : M → ι → ℝ}

section FlowAction

variable (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
  (hc : ∀ i, TauCeti.IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))

include hσ hF hcomm hc

/-- Every differentiable observable in involution with a Poisson-commuting family `F` is
conserved along the induced Hamiltonian flow action `hamiltonianFlowAction`. -/
theorem apply_hamiltonianFlowAction_of_poissonBracket {H_obs : M → ℝ}
    (hH_diff : MDifferentiable I 𝓘(ℝ) H_obs)
    (hH_comm : ∀ i y, σ.poissonBracket (F · i) H_obs y = 0)
    (v : ι → ℝ) (x : M) :
    H_obs ((hσ.hamiltonianFlowAction hF hcomm hc v).toMul x) = H_obs x := by
  classical
  have key (s : Finset ι) : ∀ y : M,
      H_obs ((hσ.hamiltonianFlowAction hF hcomm hc (∑ i ∈ s, Pi.single i (v i))).toMul y) =
        H_obs y := by
    induction s using Finset.induction_on with
    | empty =>
      intro y
      rw [Finset.sum_empty, hσ.hamiltonianFlowAction_zero_apply hF hcomm hc y]
    | insert j s hj ih =>
      intro y
      rw [Finset.sum_insert hj, hσ.hamiltonianFlowAction_add_apply hF hcomm hc,
        hσ.hamiltonianFlowAction_single_apply hF hcomm hc j (v j)
          ((contMDiff_hamiltonianVectorField_component hσ hF j).of_le (by simp))]
      have hfirst : σ.IsFirstIntegral (F · j) H_obs :=
        TauCeti.SmoothTwoForm.isFirstIntegral_comm.1
          (TauCeti.SmoothTwoForm.isFirstIntegral_iff.2 fun z ↦ hH_comm j z)
      have hFj : ContMDiff I 𝓘(ℝ) 2 (F · j) :=
        (contMDiff_pi_module_iff.1 hF j).of_le (by simp)
      rw [hfirst.apply_globalFlow hσ.isNondegenerate hFj hH_diff
        ((contMDiff_hamiltonianVectorField_component hσ hF j).of_le (by simp)) (hc j) (v j)]
      exact ih y
  simpa only [Finset.univ_sum_single] using key Finset.univ x

private lemma hamiltonianVectorField_hamiltonianFlowAction_eq_sum
    {x : M} {freq : ι → ℝ} {H_obs : M → ℝ}
    (hH_diff : MDifferentiable I 𝓘(ℝ) H_obs)
    (hH_comm : ∀ i y, σ.poissonBracket (F · i) H_obs y = 0)
    (hX_at_x : σ.hamiltonianVectorField H_obs x =
      ∑ i, freq i • σ.hamiltonianVectorField (F · i) x)
    (u : ι → ℝ) :
    σ.hamiltonianVectorField H_obs ((hσ.hamiltonianFlowAction hF hcomm hc u).toMul x) =
      ∑ i, freq i • σ.hamiltonianVectorField (F · i)
        ((hσ.hamiltonianFlowAction hF hcomm hc u).toMul x) := by
  let φ := (hσ.hamiltonianFlowAction hF hcomm hc u).toMul
  have hφ_cont : ContMDiff I I ∞ φ := φ.contMDiff
  have hφ_surj : Surjective (mfderiv I I φ x) :=
    hσ.isNondegenerate.surjective_of_eval₂_map fun a b ↦ by
      rw [← TauCeti.SmoothForm.eval₂_mpullback φ hφ_cont,
        hσ.mpullback_hamiltonianFlowAction hF hcomm hc u]
  have hH_comp : H_obs ∘ φ = H_obs := funext fun y ↦
    apply_hamiltonianFlowAction_of_poissonBracket hσ hF hcomm hc hH_diff hH_comm u y
  have hF_comp : ∀ i, (F · i) ∘ φ = (F · i) := fun i ↦
    funext fun y ↦ congrFun (hσ.apply_hamiltonianFlowAction hF hcomm hc u y) i
  have hpush_H : mfderiv I I φ x (σ.hamiltonianVectorField H_obs x) =
      σ.hamiltonianVectorField H_obs (φ x) := by
    have heq := hσ.isNondegenerate.mfderiv_hamiltonianVectorField_comp hσ.isNondegenerate
      hφ_cont (hσ.mpullback_hamiltonianFlowAction hF hcomm hc u) hφ_surj (hH_diff (φ x))
    simpa only [hH_comp] using heq
  have hpush_F : ∀ i, mfderiv I I φ x (σ.hamiltonianVectorField (F · i) x) =
      σ.hamiltonianVectorField (F · i) (φ x) := fun i ↦ by
    have hFi_diff : MDifferentiableAt I 𝓘(ℝ) (F · i) (φ x) :=
      ((contMDiff_pi_module_iff.1 hF i).mdifferentiable (by simp)) (φ x)
    have heq := hσ.isNondegenerate.mfderiv_hamiltonianVectorField_comp hσ.isNondegenerate
      hφ_cont (hσ.mpullback_hamiltonianFlowAction hF hcomm hc u) hφ_surj hFi_diff
    simpa only [hF_comp i] using heq
  have hlin := congrArg (mfderiv I I φ x) hX_at_x
  rw [hpush_H, map_sum] at hlin
  refine hlin.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_smul, hpush_F i]

/-- Along the regular level orbit of `x` under a Poisson-commuting family `F` with
`2 * Fintype.card ι = finrank ℝ E`, every differentiable observable `H_obs` in involution with `F`
has Hamiltonian vector field equal to a constant linear combination `∑ i, freq i • X_{F_i}` along
the entire orbit, so its trajectories on the stabilizer quotient torus `(ι → ℝ) / Λ` are
quasi-linear translations `t ↦ [u + t • freq]`. -/
theorem liouvilleArnold_quasiLinearFlow_of_poissonBracket
    (hdim : 2 * Fintype.card ι = finrank ℝ E)
    {x : M} (hx : TauCeti.IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x)
    {H_obs : M → ℝ} (hH_diff : MDifferentiable I 𝓘(ℝ) H_obs)
    (hH_comm : ∀ i y, σ.poissonBracket (F · i) H_obs y = 0) :
    ∃ freq : ι → ℝ,
      (∀ u : ι → ℝ,
        σ.hamiltonianVectorField H_obs ((hσ.hamiltonianFlowAction hF hcomm hc u).toMul x) =
          ∑ i, freq i • σ.hamiltonianVectorField (F · i)
            ((hσ.hamiltonianFlowAction hF hcomm hc u).toMul x)) ∧
      ∀ u : ι → ℝ,
        IsMIntegralCurve
          (fun t ↦ hσ.ofQuotientHamiltonianFlowStabilizer hF hcomm hc x
            (Quotient.mk _ (u + t • freq)))
          (σ.hamiltonianVectorField H_obs) := by
  -- Step 1: Express `X_{H_obs}(x)` as a linear combination of `X_{F_i}(x)`.
  obtain ⟨freq, hX_at_x⟩ :=
    exists_freq_hamiltonianVectorField_eq_sum_at hσ hF hcomm hdim hx hH_comm
  -- Step 2: Push forward along the commuting symplectic flow action `Φ_u`.
  have hX_all : ∀ u : ι → ℝ,
      σ.hamiltonianVectorField H_obs ((hσ.hamiltonianFlowAction hF hcomm hc u).toMul x) =
        ∑ i, freq i • σ.hamiltonianVectorField (F · i)
          ((hσ.hamiltonianFlowAction hF hcomm hc u).toMul x) :=
    hamiltonianVectorField_hamiltonianFlowAction_eq_sum hσ hF hcomm hc hH_diff hH_comm hX_at_x
  -- Step 3: Differentiate the quasi-linear curve `t ↦ ψ_x([u + t • freq])`.
  refine ⟨freq, hX_all, fun u t ↦ ?_⟩
  let o : (ι → ℝ) → M := fun v ↦ (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x
  have ho_diff : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I o (u + t • freq) :=
    (hσ.contMDiff_hamiltonianFlowAction_apply hF hcomm hc x (u + t • freq)).mdifferentiableAt
      (by simp)
  have hline : HasDerivAt (fun s : ℝ ↦ u + s • freq) freq t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const freq).const_add u
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) I (o ∘ fun s : ℝ ↦ u + s • freq) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField H_obs (o (u + t • freq)))) := by
    refine (ho_diff.hasMFDerivAt.comp t hline.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun r ↦ ?_
    let L : (ι → ℝ) →L[ℝ] TangentSpace I (o (u + t • freq)) :=
      mfderiv 𝓘(ℝ, ι → ℝ) I o (u + t • freq)
    let r' : ℝ := r
    change L (r' • freq) = r' • σ.hamiltonianVectorField H_obs (o (u + t • freq))
    rw [map_smul]
    congr 1
    exact (hσ.mfderiv_hamiltonianFlowAction_apply hF hcomm hc x (u + t • freq) freq).trans
      (hX_all (u + t • freq)).symm
  have hγ_eq :
      (fun s : ℝ ↦
        hσ.ofQuotientHamiltonianFlowStabilizer hF hcomm hc x (Quotient.mk _ (u + s • freq))) =
      (o ∘ fun s : ℝ ↦ u + s • freq) :=
    funext fun s ↦ hσ.ofQuotientHamiltonianFlowStabilizer_mk hF hcomm hc x (u + s • freq)
  rw [hγ_eq]
  exact hcomp

/-- When the symplectic form `σ` vanishes on tori, any stabilizer period `v₀` of `x` generates a
smooth periodic loop `γ₀(t) = (t • v₀) • x` whose self-relative Hamiltonian action under any
differentiable involutive observable `H_obs` equals `-H_obs x`. -/
theorem liouvilleArnold_stabilizer_referenceAction
    (hvan : TauCeti.VanishesOnTori σ.1)
    {x : M} {v₀ : ι → ℝ}
    (hv₀ : v₀ ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc x)
    {H_obs : M → ℝ} (hH_diff : MDifferentiable I 𝓘(ℝ) H_obs)
    (hH_comm : ∀ i y, σ.poissonBracket (F · i) H_obs y = 0) :
    σ.referenceAction (fun _ ↦ H_obs)
      (fun t ↦ (hσ.hamiltonianFlowAction hF hcomm hc (t • v₀)).toMul x)
      (fun t ↦ (hσ.hamiltonianFlowAction hF hcomm hc (t • v₀)).toMul x) = -H_obs x := by
  let γ₀ : ℝ → M := fun t ↦ (hσ.hamiltonianFlowAction hF hcomm hc (t • v₀)).toMul x
  have hγ₀_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ₀ :=
    (hσ.contMDiff_hamiltonianFlowAction_apply hF hcomm hc x).comp
      (contDiff_id.smul contDiff_const).contMDiff
  have hper : γ₀ 1 = γ₀ 0 := by
    simp only [γ₀, one_smul, zero_smul, hσ.hamiltonianFlowAction_zero_apply hF hcomm hc x]
    exact (hσ.mem_hamiltonianFlowStabilizer hF hcomm hc).1 hv₀
  rw [σ.referenceAction_self hvan hγ₀_sm hper]
  have hconst : ∀ t : ℝ, H_obs (γ₀ t) = H_obs x := fun t ↦
    apply_hamiltonianFlowAction_of_poissonBracket hσ hF hcomm hc hH_diff hH_comm (t • v₀) x
  simp only [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

end FlowAction

include hσ in
/-- **Liouville–Arnold Invariant Lagrangian Torus Theorem**: for a completely integrable system
`hsys : σ.IsIntegrableSystem F` on a $2n$-dimensional symplectic manifold with complete component
flows `hc`, every compact connected regular component
$L = \mathrm{connectedComponentIn}(F^{-1}(F(x)), x)$ has:
1. discrete period stabilizer $\Lambda_x \le \mathbb{R}^\iota$ which is a full-rank
   $\mathbb{Z}$-lattice of rank $|\iota|$ with compact quotient $\mathbb{R}^\iota / \Lambda_x$;
2. topological identifications of $L$ with both $\mathbb{R}^\iota / \Lambda_x$ and the standard
   $n$-torus $\mathrm{UnitAddTorus}\,\iota$;
3. a smooth Lagrangian embedding `ofQuotientHamiltonianFlowStabilizer` of $\mathbb{R}^\iota /
   \Lambda_x$ onto $L$ preserving $F$;
4. quasi-linear Hamiltonian flows `t ↦ [u + t • freq]` for every differentiable observable `H_obs`
   in involution with `F` (and in particular every component integral `F · i`). -/
theorem liouvilleArnold_invariantLagrangianTorus
    (hsys : σ.IsIntegrableSystem F)
    (hc : ∀ i, TauCeti.IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))
    {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x,
      TauCeti.IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (hL : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    CompactSpace ((ι → ℝ) ⧸
      hσ.hamiltonianFlowStabilizer hsys.contMDiff hsys.poissonBracket_eq_zero hc x) ∧
    Nonempty (connectedComponentIn (F ⁻¹' {F x}) x ≃ₜ
      ((ι → ℝ) ⧸
        hσ.hamiltonianFlowStabilizer hsys.contMDiff hsys.poissonBracket_eq_zero hc x)) ∧
    Nonempty (connectedComponentIn (F ⁻¹' {F x}) x ≃ₜ UnitAddTorus ι) ∧
    (∃ hdisc : DiscreteTopology
        (hσ.hamiltonianFlowStabilizer hsys.contMDiff hsys.poissonBracket_eq_zero hc x),
      have _inst := hdisc
      IsZLattice ℝ
        (hσ.hamiltonianFlowStabilizer hsys.contMDiff
          hsys.poissonBracket_eq_zero hc x).toIntSubmodule ∧
      Module.finrank ℤ
        (hσ.hamiltonianFlowStabilizer hsys.contMDiff
          hsys.poissonBracket_eq_zero hc x).toIntSubmodule = Fintype.card ι ∧
      hσ.isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, ι → ℝ)
        (hσ.ofQuotientHamiltonianFlowStabilizer hsys.contMDiff
          hsys.poissonBracket_eq_zero hc x) ∧
      Set.range (hσ.ofQuotientHamiltonianFlowStabilizer hsys.contMDiff
        hsys.poissonBracket_eq_zero hc x) = connectedComponentIn (F ⁻¹' {F x}) x) ∧
    (∀ p, F (hσ.ofQuotientHamiltonianFlowStabilizer hsys.contMDiff
      hsys.poissonBracket_eq_zero hc x p) = F x) ∧
    (∀ {H_obs : M → ℝ}, MDifferentiable I 𝓘(ℝ) H_obs →
      (∀ i y, σ.poissonBracket (F · i) H_obs y = 0) →
      ∃ freq : ι → ℝ, ∀ u : ι → ℝ,
        IsMIntegralCurve
          (fun t ↦ hσ.ofQuotientHamiltonianFlowStabilizer hsys.contMDiff
            hsys.poissonBracket_eq_zero hc x (Quotient.mk _ (u + t • freq)))
          (σ.hamiltonianVectorField H_obs)) := by
  have hF := hsys.contMDiff
  have hcomm := hsys.poissonBracket_eq_zero
  have hdim := hsys.two_mul_card_eq_finrank
  have hx : TauCeti.IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x := hreg x (mem_connectedComponentIn rfl)
  have hdisc : DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x) :=
    hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc hx
  let _inst : DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x) := hdisc
  have hcomp : CompactSpace ((ι → ℝ) ⧸ hσ.hamiltonianFlowStabilizer hF hcomm hc x) :=
    hσ.compactSpace_quotient_hamiltonianFlowStabilizer hF hcomm hc hdim hreg hL
  have hlat : IsZLattice ℝ (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule :=
    hσ.isZLattice_hamiltonianFlowStabilizer hF hcomm hc hdim hreg hL
  have hrank : Module.finrank ℤ
      (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule = Fintype.card ι :=
    hσ.finrank_hamiltonianFlowStabilizer hF hcomm hc hdim hreg hL
  have hlag : hσ.isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, ι → ℝ)
      (hσ.ofQuotientHamiltonianFlowStabilizer hF hcomm hc x) :=
    hσ.isLagrangianEmbedding_ofQuotientHamiltonianFlowStabilizer hF hcomm hc hdim hreg
  have hrange : Set.range (hσ.ofQuotientHamiltonianFlowStabilizer hF hcomm hc x) =
      connectedComponentIn (F ⁻¹' {F x}) x :=
    hσ.range_ofQuotientHamiltonianFlowStabilizer hF hcomm hc hdim hreg
  let e_quot := (hσ.quotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim hreg).symm
  let b : Module.Basis ι ℤ (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule :=
    IsZLattice.basis (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule
  let e_torus : ((ι → ℝ) ⧸ hσ.hamiltonianFlowStabilizer hF hcomm hc x) ≃ₜ UnitAddTorus ι :=
    (b.quotientLatticeEquiv
      (L := hσ.hamiltonianFlowStabilizer hF hcomm hc x)).toHomeomorph
  refine ⟨hcomp, ⟨e_quot⟩, ⟨e_quot.trans e_torus⟩,
    ⟨hdisc, hlat, hrank, hlag, hrange⟩,
    fun p ↦ hσ.apply_ofQuotientHamiltonianFlowStabilizer hF hcomm hc x p,
    fun {H_obs} hH_diff hH_comm ↦ ?_⟩
  exact (liouvilleArnold_quasiLinearFlow_of_poissonBracket hσ hF hcomm hc hdim hx
    hH_diff hH_comm).imp fun _ h ↦ h.2

end LiouvilleArnold

/-! ### 2. Harmonic Oscillator Action-Angle Integrability & Arnold Critical Points -/

section OscillatorActionAngle

/-- For any positive mass $m > 0$ and frequency $\nu > 0$, the harmonic oscillator energy
`TauCeti.oscillatorHamiltonian m ν` defines a completely integrable system on the standard
symplectic plane `ℝ × ℝ`. -/
theorem isIntegrableSystem_oscillatorHamiltonian {m ν : ℝ} (hm : 0 < m) (hν : 0 < ν) :
    (TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.IsIntegrableSystem
      fun z : ℝ × ℝ ↦ fun _ : Fin 1 ↦ TauCeti.oscillatorHamiltonian m ν z where
  contMDiff := contMDiff_iff_contDiff.2 <| contDiff_pi.2 fun _ ↦ by
    have hfun : TauCeti.oscillatorHamiltonian m ν =
        fun y : ℝ × ℝ ↦ y.2 ^ 2 / (2 * m) + m * ν ^ 2 * y.1 ^ 2 / 2 :=
      funext (TauCeti.oscillatorHamiltonian_apply m ν)
    rw [hfun]
    fun_prop
  poissonBracket_eq_zero _ _ x := TauCeti.SmoothTwoForm.poissonBracket_self _ _ x
  dense_setOf_isRegularPoint := by
    refine (dense_compl_singleton (0 : ℝ × ℝ)).mono fun z hz ↦ ?_
    rw [Set.mem_compl_singleton_iff] at hz
    set r := z.2 ^ 2 / m + m * ν ^ 2 * z.1 ^ 2
    have hr : r ≠ 0 := by
      have hne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
        by_contra! h0
        exact hz (Prod.ext h0.1 h0.2)
      rcases hne with hq | hp
      · have : 0 < m * ν ^ 2 * z.1 ^ 2 := by positivity
        have : 0 ≤ z.2 ^ 2 / m := by positivity
        linarith
      · have : 0 < z.2 ^ 2 / m := by positivity
        have : 0 ≤ m * ν ^ 2 * z.1 ^ 2 := by positivity
        linarith
    let L₀ : ℝ × ℝ →L[ℝ] ℝ :=
      (m * ν ^ 2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (z.2 / m) • ContinuousLinearMap.snd ℝ ℝ ℝ
    let L : ℝ × ℝ →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ ↦ L₀
    have hL₀ : HasFDerivAt (TauCeti.oscillatorHamiltonian m ν) L₀ z := by
      have hfun : TauCeti.oscillatorHamiltonian m ν =
          fun y : ℝ × ℝ ↦ y.2 ^ 2 * (2 * m)⁻¹ + m * ν ^ 2 * y.1 ^ 2 * 2⁻¹ :=
        funext fun y ↦ by simp [TauCeti.oscillatorHamiltonian_apply, div_eq_mul_inv]
      rw [hfun]
      have h1 := (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2).mul_const (2 * m)⁻¹)
      have h2 := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).const_mul (m * ν ^ 2)).mul_const
        (2 : ℝ)⁻¹)
      refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [L₀, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    have hL : HasFDerivAt
        (fun y : ℝ × ℝ ↦ fun _ : Fin 1 ↦ TauCeti.oscillatorHamiltonian m ν y) L z :=
      hasFDerivAt_pi.2 fun _ ↦ hL₀
    rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff_surjective_fderiv, hL.fderiv]
    intro w
    refine ⟨(w 0 / r) • z, funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    simp only [L, L₀, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    calc (m * ν ^ 2 * z.1) * ((w 0 / r) * z.1) + (z.2 / m) * ((w 0 / r) * z.2)
        = (w 0 / r) * (z.2 ^ 2 / m + m * ν ^ 2 * z.1 ^ 2) := by ring
      _ = w 0 := by
          rw [← show r = z.2 ^ 2 / m + m * ν ^ 2 * z.1 ^ 2 from rfl, div_mul_cancel₀ _ hr]
  two_mul_card_eq_finrank := by simp

/-- For a finite system of uncoupled harmonic oscillators with positive masses `m i`, frequencies
`ν i`, and actions `I i`, uniform angle rotation `t ↦ [(θ i + ν i * t)]` on `(ℝ / 2πℤ)^ι` traces
an invariant trajectory inside `{x | ∀ i, oscillatorAction (m i) (ν i) (x i) = I i}` solving
Hamilton's equations componentwise. -/
theorem oscillatorTorusEmbedding_hasDerivAt_flow {ι : Type*} [Finite ι]
    {m ν I : ι → ℝ} (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 < ν i) (hI : ∀ i, 0 ≤ I i)
    (θ : ι → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ TauCeti.oscillatorTorusEmbedding m ν I
        (fun i ↦ ((θ i + ν i * s : ℝ) : AddCircle (2 * Real.pi))))
      (fun i ↦ (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (TauCeti.oscillatorHamiltonian (m i) (ν i))
        (TauCeti.oscillatorTorusEmbedding m ν I
          (fun j ↦ ((θ j + ν j * t : ℝ) : AddCircle (2 * Real.pi))) i)) t ∧
    TauCeti.oscillatorTorusEmbedding m ν I
        (fun i ↦ ((θ i + ν i * t : ℝ) : AddCircle (2 * Real.pi))) ∈
      {x | ∀ i, TauCeti.oscillatorAction (m i) (ν i) (x i) = I i} := by
  constructor
  · let _inst := Fintype.ofFinite ι
    have hcoord : ∀ i : ι, HasDerivAt
        (fun s : ℝ ↦ TauCeti.oscillatorActionAngle (m i) (ν i) (θ i + ν i * s, I i))
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
          (TauCeti.oscillatorHamiltonian (m i) (ν i))
          (TauCeti.oscillatorActionAngle (m i) (ν i) (θ i + ν i * t, I i))) t :=
      fun i ↦ TauCeti.hasDerivAt_oscillatorActionAngle (m i) (ν i) (θ i) (I i) t
    simpa only [TauCeti.oscillatorTorusEmbedding_coe] using hasDerivAt_pi.2 hcoord
  · rw [← TauCeti.range_oscillatorTorusEmbedding hm hν hI]
    exact ⟨_, rfl⟩

/-- **Harmonic Oscillator Action-Angle Integrability and Arnold Critical Points**: synthesizes
1. complete integrability of both the unit harmonic oscillator `(q^2 + p^2) / 2` and the general
   oscillator `oscillatorHamiltonian m ν` ($m, \nu > 0$);
2. symplectic invariance of `oscillatorActionAngle m ν`, energy linearization `ν * I`, and exact
   loop action $\oint p\,dq = 2\pi I$ (`integral_oscillatorActionAngle_snd_mul_deriv_fst`);
3. closed embedding of the multi-oscillator invariant torus `oscillatorTorusEmbedding` onto the
   exact action level set `{x | ∀ i, oscillatorAction (m i) (ν i) (x i) = I i}`;
4. the autonomous degenerate Arnold critical-point comparison and explicit critical/fixed point
   `(0, 0)` for `oscillatorHamiltonian m ν`. -/
theorem liouvilleArnold_oscillator_actionAngle
    {m ν I : ℝ} (hm : 0 < m) (hν : 0 < ν) (hI : 0 < I) (θ : ℝ) (u v : ℝ × ℝ)
    {ι : Type*} {m₀ ν₀ I₀ : ι → ℝ}
    (hm₀ : ∀ i, 0 < m₀ i) (hν₀ : ∀ i, 0 < ν₀ i) (hI₀ : ∀ i, 0 < I₀ i) :
    ((TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.IsIntegrableSystem
        fun z : ℝ × ℝ ↦ fun _ : Fin 1 ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) ∧
    ((TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.IsIntegrableSystem
        fun z : ℝ × ℝ ↦ fun _ : Fin 1 ↦ TauCeti.oscillatorHamiltonian m ν z) ∧
    (TauCeti.stdSymplecticForm (V := ℝ)
        (fderiv ℝ (TauCeti.oscillatorActionAngle m ν) (θ, I) u)
        (fderiv ℝ (TauCeti.oscillatorActionAngle m ν) (θ, I) v) =
      TauCeti.stdSymplecticForm (V := ℝ) u v) ∧
    (TauCeti.oscillatorHamiltonian m ν (TauCeti.oscillatorActionAngle m ν (θ, I)) = ν * I) ∧
    (∫ φ in (0 : ℝ)..2 * Real.pi,
      (TauCeti.oscillatorActionAngle m ν (φ, I)).2 *
        deriv (fun φ ↦ (TauCeti.oscillatorActionAngle m ν (φ, I)).1) φ = 2 * Real.pi * I) ∧
    Topology.IsClosedEmbedding (TauCeti.oscillatorTorusEmbedding m₀ ν₀ I₀) ∧
    Set.range (TauCeti.oscillatorTorusEmbedding m₀ ν₀ I₀) =
      {x | ∀ i, TauCeti.oscillatorAction (m₀ i) (ν₀ i) (x i) = I₀ i} ∧
    ((TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.DegenerateArnoldCriticalNumberStatement
      (TauCeti.timeDependentFlowOf (fun _ ↦
        (TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField
          (TauCeti.oscillatorHamiltonian m ν)) 0 1)) ∧
    ((0 : ℝ × ℝ) ∈ TauCeti.criticalPoints (modelWithCornersSelf ℝ (ℝ × ℝ))
      (TauCeti.oscillatorHamiltonian m ν) ∧
    (0 : ℝ × ℝ) ∈ Function.fixedPoints (TauCeti.timeDependentFlowOf (fun _ ↦
      (TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField
        (TauCeti.oscillatorHamiltonian m ν)) 0 1)) := by
  have hσ_nondeg := (TauCeti.stdSymplecticForm (V := ℝ)).isSymplectic_constSmooth.isNondegenerate
  have hosc_sm : ContMDiff (modelWithCornersSelf ℝ (ℝ × ℝ)) 𝓘(ℝ) ∞
      (TauCeti.oscillatorHamiltonian m ν) := by
    rw [contMDiff_iff_contDiff]
    have hfun : TauCeti.oscillatorHamiltonian m ν =
        fun y : ℝ × ℝ ↦ y.2 ^ 2 / (2 * m) + m * ν ^ 2 * y.1 ^ 2 / 2 :=
      funext (TauCeti.oscillatorHamiltonian_apply m ν)
    rw [hfun]
    fun_prop
  have hcrit0 : (0 : ℝ × ℝ) ∈ TauCeti.criticalPoints (modelWithCornersSelf ℝ (ℝ × ℝ))
      (TauCeti.oscillatorHamiltonian m ν) := by
    rw [TauCeti.mem_criticalPoints]
    have hvf : (TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField
        (TauCeti.oscillatorHamiltonian m ν) 0 = 0 := by
      rw [TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth,
        TauCeti.stdSymplecticForm_hamiltonianVectorField_oscillatorHamiltonian]
      change (0 / m, -(m * ν ^ 2 * 0)) = (0, 0)
      simp
    exact hσ_nondeg.hamiltonianVectorField_eq_zero_iff.mp hvf
  have hfix0 := hσ_nondeg.criticalPoints_subset_fixedPoints_timeDependentFlowOf
    (hosc_sm.of_le (by simp)) 0 1 hcrit0
  refine ⟨TauCeti.isIntegrableSystem_harmonicOscillator,
    isIntegrableSystem_oscillatorHamiltonian hm hν,
    TauCeti.stdSymplecticForm_fderiv_oscillatorActionAngle hm hν hI u v,
    TauCeti.oscillatorHamiltonian_oscillatorActionAngle hm hν hI.le,
    TauCeti.integral_oscillatorActionAngle_snd_mul_deriv_fst hm hν hI.le,
    TauCeti.isClosedEmbedding_oscillatorTorusEmbedding hm₀ hν₀ hI₀,
    TauCeti.range_oscillatorTorusEmbedding hm₀ hν₀ (fun i ↦ (hI₀ i).le),
    hσ_nondeg.degenerateArnoldCriticalNumberStatement_timeDependentFlowOf hosc_sm,
    hcrit0, hfix0⟩

end OscillatorActionAngle

/-! ### 3. Analytic & Smooth KAM Persistence + Homological Estimates -/

section KamPersistence

/-- Combined linear homological solver package: for any $(\gamma, \tau)$-Diophantine frequency
$\omega \in \mathbb{R}^\iota$, `homologicalFourierSol` inverts $\partial_\omega$ on zero-mean
analytic Fourier series with Rüssmann's sharp strip estimate and $\mathbb{Q}$-linear independence,
while along hyperbolic normal directions ($\lambda > 0$), `laplaceResolvent` uniquely inverts
$(\partial_\omega + \lambda)$ on bounded continuous functions without Diophantine hypotheses. -/
theorem kam_homological_russmann_and_laplace
    {ι : Type*} [Fintype ι] {freq : ι → ℝ} {γ τ : ℝ}
    (hdioph : IsDiophantineVector freq γ τ)
    {s σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    {gHat : (ι → ℤ) → ℂ} (hg0 : gHat 0 = 0)
    (hg : ∀ k : ι → ℤ, k ≠ 0 → ‖gHat k‖ ≤ M * Real.exp (-s * intL1Norm k))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω_vec : E) {lam B : ℝ} (hlam : 0 < lam)
    {g : E → ℝ} (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ B) :
    LinearIndependent ℚ freq ∧
    ((∀ k : ι → ℤ,
        (Complex.I * (freqPairing k freq : ℂ)) * homologicalFourierSol freq gHat k = gHat k) ∧
      (∀ uHat : (ι → ℤ) → ℂ, uHat 0 = 0 →
        (∀ k : ι → ℤ, (Complex.I * (freqPairing k freq : ℂ)) * uHat k = gHat k) →
        uHat = homologicalFourierSol freq gHat) ∧
      Summable (fun k : ι → ℤ ↦
        ‖homologicalFourierSol freq gHat k‖ * Real.exp ((s - σ) * intL1Norm k)) ∧
      (∑' k : ι → ℤ,
          ‖homologicalFourierSol freq gHat k‖ * Real.exp ((s - σ) * intL1Norm k)) ≤
        γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ * (1 + 4 / σ) ^ Fintype.card ι) ∧
    ((∀ θ : E,
        IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g (θ - t • ω_vec)) (Ioi 0) ∧
        |laplaceResolvent lam ω_vec g θ| ≤ lam⁻¹ * B) ∧
      (∀ p : E, (∀ θ : E, g (θ + p) = g θ) →
        ∀ θ : E, laplaceResolvent lam ω_vec g (θ + p) = laplaceResolvent lam ω_vec g θ) ∧
      (∀ θ : E,
        HasDerivAt (fun s : ℝ ↦ laplaceResolvent lam ω_vec g (θ + s • ω_vec))
          (g θ - lam * laplaceResolvent lam ω_vec g θ) 0 ∧
        deriv (fun s : ℝ ↦ laplaceResolvent lam ω_vec g (θ + s • ω_vec)) 0 +
          lam * laplaceResolvent lam ω_vec g θ = g θ) ∧
      ∀ w : E → ℝ, ∀ C : ℝ, (∀ θ : E, |w θ| ≤ C) →
        (∀ (θ : E) (r : ℝ),
          HasDerivAt (fun τ : ℝ ↦ w (θ + τ • ω_vec))
            (g (θ + r • ω_vec) - lam * w (θ + r • ω_vec)) r) →
        w = laplaceResolvent lam ω_vec g) :=
  ⟨hdioph.linearIndependent_rat,
    russmann_homologicalFourierSol_estimate hdioph hσ hM hg0 hg,
    hyperbolic_normal_homological_resolvent ω_vec hlam hg_cont hg_bdd⟩

/-- **Unified Analytic and Smooth ($C^\infty$) KAM Invariant Torus Theorem** (under standard Lean
axioms): for a Kolmogorov non-degenerate unperturbed action Hamiltonian `h` at `I₀ ∈ D` with
$(\gamma, \tau)$-Diophantine frequency $\omega_0 = \nabla h(I_0)$, angle-periodic perturbation
`f`, and tolerance `δ > 0`:
1. if `h` and `f` are real-analytic, there persists a family of analytic quasiperiodic invariant
   Lagrangian tori (`IsQuasiperiodicInvariantTorus`), globally embedded when `δ ≤ 1` and
   preserving perturbed energy along all quasiperiodic orbits;
2. if `h` and `f` are $C^\infty$, there persists a family of $C^\infty$ quasiperiodic invariant
   Lagrangian tori with global embedding (for `δ ≤ 1`) and energy conservation;
3. $\omega_0$ is $\mathbb{Q}$-linearly independent and satisfies Rüssmann's Fourier small-divisor
   strip bound. -/
theorem kam_analytic_and_smooth_invariantTorus
    {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ}
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    {δ : ℝ} (hδ : 0 < δ) :
    (AnalyticOnNhd ℝ h D → AnalyticOnNhd ℝ f (Set.univ ×ˢ D) →
      ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
        ∃ u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
          AnalyticOnNhd ℝ u Set.univ ∧ AnalyticOnNhd ℝ v Set.univ ∧
          IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f ε) D I₀
            (gradient h I₀) δ u v ∧
          (δ ≤ 1 → Function.Injective (torusEmbedding I₀ u v)) ∧
          (∀ φ (t : ℝ),
            perturbedHamiltonian h f ε (torusEmbedding I₀ u v (φ + t • gradient h I₀)) =
            perturbedHamiltonian h f ε (torusEmbedding I₀ u v φ))) ∧
    (ContDiffOn ℝ (⊤ : ℕ∞) h D → ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D) →
      ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
        ∃ u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
          ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
          IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f ε) D I₀
            (gradient h I₀) δ u v ∧
          (δ ≤ 1 → Function.Injective (torusEmbedding I₀ u v)) ∧
          (∀ φ (t : ℝ),
            perturbedHamiltonian h f ε (torusEmbedding I₀ u v (φ + t • gradient h I₀)) =
            perturbedHamiltonian h f ε (torusEmbedding I₀ u v φ))) ∧
    LinearIndependent ℚ (gradient h I₀).ofLp ∧
    (∀ {s σ M : ℝ} {gHat : (ι → ℤ) → ℂ}, 0 < σ → 0 ≤ M → gHat 0 = 0 →
      (∀ k : ι → ℤ, k ≠ 0 → ‖gHat k‖ ≤ M * Real.exp (-s * intL1Norm k)) →
      (∀ k : ι → ℤ,
        (Complex.I * (freqPairing k (gradient h I₀).ofLp : ℂ)) *
          homologicalFourierSol (gradient h I₀).ofLp gHat k = gHat k) ∧
      (∀ uHat : (ι → ℤ) → ℂ, uHat 0 = 0 →
        (∀ k : ι → ℤ,
          (Complex.I * (freqPairing k (gradient h I₀).ofLp : ℂ)) * uHat k = gHat k) →
        uHat = homologicalFourierSol (gradient h I₀).ofLp gHat) ∧
      Summable (fun k : ι → ℤ ↦
        ‖homologicalFourierSol (gradient h I₀).ofLp gHat k‖ *
          Real.exp ((s - σ) * intL1Norm k)) ∧
      (∑' k : ι → ℤ,
          ‖homologicalFourierSol (gradient h I₀).ofLp gHat k‖ *
            Real.exp ((s - σ) * intL1Norm k)) ≤
        γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ * (1 + 4 / σ) ^ Fintype.card ι) := by
  have hdiff_H : ∀ ε, ContDiffOn ℝ (⊤ : ℕ∞) h D → ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D) →
      ∀ x ∈ Set.univ ×ˢ D, DifferentiableAt ℝ (perturbedHamiltonian h f ε) x := by
    intro ε hh_sm hf_sm x hx
    have hfun : perturbedHamiltonian h f ε = fun y ↦ h y.2 + ε * f y :=
      funext (perturbedHamiltonian_def h f ε)
    have hH_sm : ContDiffOn ℝ (⊤ : ℕ∞) (perturbedHamiltonian h f ε) (Set.univ ×ˢ D) := by
      rw [hfun]
      exact (hh_sm.comp (contDiffOn_snd (s := (Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D))
        fun _ hy ↦ hy.2).add (contDiffOn_const.mul hf_sm)
    exact ((hH_sm.contDiffAt ((isOpen_univ.prod hD).mem_nhds hx)).differentiableAt
      (by simp))
  refine ⟨fun hh_an hf_an ↦ ?_, fun hh_sm hf_sm ↦ ?_, hdioph.linearIndependent_rat,
    fun hσ hM hg0 hg ↦ russmann_homologicalFourierSol_estimate hdioph hσ hM hg0 hg⟩
  · obtain ⟨ε₀, hε₀, hres⟩ :=
      kam_analytic_invariant_torus_aux hD hh_an hI₀ hnd hdioph hf_per hf_an hδ
    refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
    obtain ⟨u, v, hu, hv, hT⟩ := hres ε hε
    refine ⟨u, v, hu, hv, hT, fun hδ1 ↦ hT.injective_torusEmbedding hδ1,
      fun φ t ↦ hT.energy_eq
        (hdiff_H ε (hh_an.contDiffOn hD.uniqueDiffOn)
          (hf_an.contDiffOn (isOpen_univ.prod hD).uniqueDiffOn)) φ t⟩
  · obtain ⟨ε₀, hε₀, hres⟩ :=
      kam_smooth_invariant_torus_proof hD hh_sm hI₀ hnd hdioph hf_per hf_sm hδ
    refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
    obtain ⟨u, v, hu, hv, hT⟩ := hres ε hε
    refine ⟨u, v, hu, hv, hT, fun hδ1 ↦ hT.injective_torusEmbedding hδ1,
      fun φ t ↦ hT.energy_eq (hdiff_H ε hh_sm hf_sm) φ t⟩

/-- Intended-domain positive witness for
`PaperLib.Dynamics.Hamiltonian.kam_analytic_and_smooth_invariantTorus`:
the isotropic kinetic Hamiltonian on $\mathbb{R}^2$ at the quadratic irrational action
$I_0 = (1, \sqrt{2})$ satisfies Kolmogorov non-degeneracy, uniform convexity, and the
$(1/2, 1)$-Diophantine condition, and therefore admits both analytic and $C^\infty$ invariant
tori for every analytic $2\pi\mathbb{Z}^2$-periodic perturbation. -/
theorem kam_analytic_kinetic_diophantine_witness
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_per : IsAnglePeriodic f)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ Set.univ))
    {δ : ℝ} (hδ : 0 < δ) :
    IsKolmogorovNondegenerate (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![1, Real.sqrt 2]) ∧
    IsDiophantineVector
      (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ![1, Real.sqrt 2])).ofLp (1 / 2) 1 ∧
    (∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        AnalyticOnNhd ℝ u Set.univ ∧ AnalyticOnNhd ℝ v Set.univ ∧
        IsQuasiperiodicInvariantTorus
          (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) f ε)
          Set.univ (WithLp.toLp 2 ![1, Real.sqrt 2])
          (WithLp.toLp 2 ![1, Real.sqrt 2]) δ u v) := by
  let I₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 2]
  have hnd : IsKolmogorovNondegenerate (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) I₀ :=
    isKolmogorovNondegenerate_kineticHamiltonian I₀
  have hdioph : IsDiophantineVector
      (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) I₀).ofLp (1 / 2) 1 := by
    rw [gradient_kineticHamiltonian]
    exact isDiophantineVector_one_sqrt_two
  have hkam := (kam_analytic_and_smooth_invariantTorus isOpen_univ (Set.mem_univ I₀) hnd hdioph
    (hf_per.isAnglePeriodicOn Set.univ) hδ).1 analyticOnNhd_kineticHamiltonian hf_an
  refine ⟨hnd, hdioph, ?_⟩
  obtain ⟨ε₀, hε₀, hres⟩ := hkam
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, v, hu, hv, hT, -⟩ := hres ε hε
  rw [gradient_kineticHamiltonian] at hT
  exact ⟨u, v, hu, hv, hT⟩

end KamPersistence

/-! ### 4. Kolmogorov, Diophantine, and Periodic-Orbit Twist Sharpness -/

section Sharpness

private noncomputable def angleDiffProj :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) -
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))

private lemma gradient_innerOneSqrtTwo (I : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun J : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![1, Real.sqrt 2], J⟫_ℝ) I =
      WithLp.toLp 2 ![1, Real.sqrt 2] := by
  have hgd : HasGradientAt
      (fun J : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![1, Real.sqrt 2], J⟫_ℝ)
      (WithLp.toLp 2 ![1, Real.sqrt 2]) I :=
    hasGradientAt_iff_hasFDerivAt.mpr
      ((innerSL ℝ (WithLp.toLp 2 ![1, Real.sqrt 2])).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl))
  exact hgd.gradient

private lemma hamiltonianVectorField_linearOneSqrtTwoDrift (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (perturbedHamiltonian
        (fun I : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![1, Real.sqrt 2], I⟫_ℝ)
        (fun x ↦ x.2.ofLp 0) ε) y =
      (WithLp.toLp 2 ![1, Real.sqrt 2] + ε • WithLp.toLp 2 ![1, 0], 0) := by
  let ω₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 2]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p : EuclideanSpace ℝ (Fin 2) := ω₀ + ε • e₀
  have hH_fd : HasFDerivAt
      (perturbedHamiltonian (fun I : EuclideanSpace ℝ (Fin 2) ↦ ⟪ω₀, I⟫_ℝ)
        (fun x ↦ x.2.ofLp 0) ε)
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))).coprod (innerSL ℝ p)) y := by
    have he0 : ∀ z : EuclideanSpace ℝ (Fin 2), z.ofLp 0 = ⟪e₀, z⟫_ℝ := fun z ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀]
    have hfun : perturbedHamiltonian (fun I : EuclideanSpace ℝ (Fin 2) ↦ ⟪ω₀, I⟫_ℝ)
        (fun x ↦ x.2.ofLp 0) ε = fun z ↦ ⟪p, z.2⟫_ℝ := by
      ext z
      rw [perturbedHamiltonian_def, he0 z.2]
      simp only [p, inner_add_left, inner_smul_left, conj_trivial]
    rw [hfun]
    have hcomp := (innerSL ℝ p).hasFDerivAt.comp y
      (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)))
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have hst := TauCeti.stdSymplecticForm_hamiltonianVectorField hH_fd
  simpa only [neg_zero] using hst

private lemma hamiltonianVectorField_kinetic_resonantDiffCos (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ -Real.cos (y.1.ofLp 0 - y.1.ofLp 1)) ε) x =
      (x.2, -((ε * Real.sin (x.1.ofLp 0 - x.1.ofLp 1)) • WithLp.toLp 2 ![1, -1])) := by
  have hkin : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ kineticHamiltonian y.2)
      ((innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) x :=
    (hasFDerivAt_kineticHamiltonian x.2).comp x hasFDerivAt_snd
  have hcos : HasFDerivAt (fun y ↦ ε * (-Real.cos (y.1.ofLp 0 - y.1.ofLp 1)))
      ((ε * Real.sin (x.1.ofLp 0 - x.1.ofLp 1)) • angleDiffProj) x := by
    have h1 : HasFDerivAt (fun y ↦ Real.cos (angleDiffProj y))
        ((-Real.sin (angleDiffProj x)) • angleDiffProj) x :=
      (Real.hasDerivAt_cos (angleDiffProj x)).comp_hasFDerivAt x angleDiffProj.hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ ε * (-Real.cos (angleDiffProj y)))
        (ε • -((-Real.sin (angleDiffProj x)) • angleDiffProj)) x :=
      h1.neg.const_mul ε
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [angleDiffProj, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_fst', EuclideanSpace.proj, PiLp.proj_apply, smul_apply, neg_apply,
      smul_eq_mul]
    ring
  have htot : HasFDerivAt
      (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ -Real.cos (y.1.ofLp 0 - y.1.ofLp 1)) ε)
      ((innerSL ℝ ((ε * Real.sin (x.1.ofLp 0 - x.1.ofLp 1)) •
          (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)))).coprod
        (innerSL ℝ x.2)) x := by
    have hfun : perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ -Real.cos (y.1.ofLp 0 - y.1.ofLp 1)) ε =
        fun y ↦ kineticHamiltonian y.2 + ε * (-Real.cos (y.1.ofLp 0 - y.1.ofLp 1)) :=
      funext (perturbedHamiltonian_def _ _ _)
    rw [hfun]
    refine (hkin.add hcos).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_smul_left,
      conj_trivial, smul_eq_mul, angleDiffProj, sub_apply, ContinuousLinearMap.coe_fst',
      EuclideanSpace.proj, PiLp.proj_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply]
    ring
  exact TauCeti.stdSymplecticForm_hamiltonianVectorField htot

/-- Sharpness of Kolmogorov non-degeneracy: the linear Hamiltonian
$h(I) = \langle (1, \sqrt{2}), I \rangle$ is analytic with $(1/2, 1)$-Diophantine frequency
$(1, \sqrt{2})$, yet violates `IsKolmogorovNondegenerate`, and under the arbitrarily small
analytic periodic perturbation $f(\theta, I) = I_{\mathrm{fst}}$ (`x.2.ofLp 0`) admits no
$\delta$-close invariant torus at frequency $(1, \sqrt{2})$ for any $\varepsilon \ne 0$ and
$\delta > 0$. -/
theorem not_isQuasiperiodicInvariantTorus_diophantineLinear_drift
    (I₀ : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsKolmogorovNondegenerate
      (fun I : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![1, Real.sqrt 2], I⟫_ℝ) I₀ ∧
    IsDiophantineVector
      (gradient (fun I : EuclideanSpace ℝ (Fin 2) ↦
        ⟪WithLp.toLp 2 ![1, Real.sqrt 2], I⟫_ℝ) I₀).ofLp (1 / 2) 1 ∧
    ∀ ε δ : ℝ, ε ≠ 0 → 0 < δ →
      ¬ ∃ u v, IsQuasiperiodicInvariantTorus
        (perturbedHamiltonian
          (fun I : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![1, Real.sqrt 2], I⟫_ℝ)
          (fun x ↦ x.2.ofLp 0) ε)
        Set.univ I₀
        (gradient (fun I : EuclideanSpace ℝ (Fin 2) ↦
          ⟪WithLp.toLp 2 ![1, Real.sqrt 2], I⟫_ℝ) I₀)
        δ u v := by
  refine ⟨not_isKolmogorovNondegenerate_inner _ I₀, ?_, fun ε δ hε hδ ⟨u, v, hT⟩ ↦ ?_⟩
  · rw [gradient_innerOneSqrtTwo]
    exact isDiophantineVector_one_sqrt_two
  · -- Step 1: Unpack the putative invariant torus and differentiate `t ↦ u(t ω₀)₀`.
    rcases isQuasiperiodicInvariantTorus_iff.mp hT with ⟨_, _, _, _, _, hbd, _, hflow⟩
    set ω₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 2]
    let g : ℝ → ℝ := fun t ↦ (u (t • ω₀)).ofLp 0
    have hg_deriv : ∀ t : ℝ, HasDerivAt g ε t := fun t ↦ by
      have h0 := hflow 0 t
      rw [gradient_innerOneSqrtTwo, hamiltonianVectorField_linearOneSqrtTwoDrift] at h0
      have hfst := (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2))).comp_hasDerivAt t h0
      have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hfst
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ω₀.ofLp 0) (ω₀.ofLp 0) t := by
        simpa only [one_mul] using (hasDerivAt_id' t).mul_const (ω₀.ofLp 0)
      have hsub := (hcoord.sub hlin).congr_of_eventuallyEq (f₁ := g) (.of_forall fun s ↦ ?_)
      · refine hsub.congr_deriv ?_
        simp only [ContinuousLinearMap.coe_fst', EuclideanSpace.proj, PiLp.proj_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ω₀, Matrix.cons_val_zero, mul_one]
        ring
      · simp only [Function.comp_def, Pi.sub_apply, torusEmbedding_apply, zero_add,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g, EuclideanSpace.proj, PiLp.proj_apply]
        ring
    -- Step 2: Apply the mean value theorem on `[0, (2δ + 1) / |ε|]` to get linear drift.
    let T : ℝ := (2 * δ + 1) / |ε|
    have hT_pos : 0 < T := by positivity
    have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ ε) hT_pos hg_cont
      (fun t _ ↦ hg_deriv t)
    have hslope : g T - g 0 = T * ε := by
      calc g T - g 0 = ((g T - g 0) / (T - 0)) * (T - 0) :=
          by rw [div_mul_cancel₀ _ (by linarith [hT_pos])]
        _ = ε * (T - 0) := by rw [← hc]
        _ = T * ε := by ring
    -- Step 3: Contradict the uniform `δ`-displacement bound `‖u‖ < δ`.
    have hbd1 : |g T| ≤ ‖u (T • ω₀)‖ := by
      simpa only [Real.norm_eq_abs, g] using PiLp.norm_apply_le (u (T • ω₀)) 0
    have hbd0 : |g 0| ≤ ‖u 0‖ := by
      simpa only [zero_smul, Real.norm_eq_abs, g] using PiLp.norm_apply_le (u 0) 0
    have hdiff_lt : |g T - g 0| < 2 * δ := by
      have huT := (hbd (T • ω₀)).1
      have hu0 := (hbd 0).1
      calc |g T - g 0| ≤ |g T| + |g 0| := abs_sub _ _
        _ ≤ ‖u (T • ω₀)‖ + ‖u 0‖ := add_le_add hbd1 hbd0
        _ < δ + δ := add_lt_add huT hu0
        _ = 2 * δ := by ring
    have heq_abs : |g T - g 0| = 2 * δ + 1 := by
      rw [hslope, abs_mul, show T = (2 * δ + 1) / |ε| from rfl,
        abs_div, abs_abs, abs_of_pos (by positivity : 0 < 2 * δ + 1),
        div_mul_cancel₀ _ (abs_ne_zero.mpr hε)]
    linarith

/-- Sharpness of Diophantine nonresonance: at the resonant action $I_0 = (1, 1)$ of
`kineticHamiltonian`, Kolmogorov non-degeneracy and analyticity hold, $(1, 1)$ is not Diophantine,
and under the analytic periodic perturbation $f(\theta, I) = -\cos(\theta_0 - \theta_1)$ no
$\delta$-close invariant torus with frequency $(1, 1)$ persists for $\delta \in (0, 1]$ and
$\varepsilon \ne 0$. -/
theorem not_isQuasiperiodicInvariantTorus_kinetic_resonantCos :
    IsKolmogorovNondegenerate (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![1, 1]) ∧
    (∀ γ τ : ℝ, ¬ IsDiophantineVector
      (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ![1, 1])).ofLp γ τ) ∧
    ∀ (δ ε : ℝ), δ ∈ Set.Ioc 0 1 → ε ≠ 0 →
      ¬ ∃ u v, IsQuasiperiodicInvariantTorus
        (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
          (fun y ↦ -Real.cos (y.1.ofLp 0 - y.1.ofLp 1)) ε)
        Set.univ (WithLp.toLp 2 ![1, 1])
        (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
          (WithLp.toLp 2 ![1, 1]))
        δ u v := by
  refine ⟨isKolmogorovNondegenerate_kineticHamiltonian _, fun γ τ ↦ ?_,
    fun δ ε hδ hε ⟨u, v, hT⟩ ↦ ?_⟩
  · rw [gradient_kineticHamiltonian]
    exact not_isDiophantineVector_one_one γ τ
  · -- Step 1: Differentiate the first action coordinate along `(π/2, 0) + t (1, 1)`.
    rcases isQuasiperiodicInvariantTorus_iff.mp hT with ⟨_, hvP, _, _, _, hbd, _, hflow⟩
    set I₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    set φ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
    set d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let g : ℝ → ℝ := fun t ↦ (I₀ + v (φ₀ + t • I₀)).ofLp 0
    let ψ : ℝ → ℝ := fun t ↦
      Real.pi / 2 + (u (φ₀ + t • I₀)).ofLp 0 - (u (φ₀ + t • I₀)).ofLp 1
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (-ε * Real.sin (ψ t)) t := fun t ↦ by
      have h0 := hflow φ₀ t
      rw [gradient_kineticHamiltonian, hamiltonianVectorField_kinetic_resonantDiffCos] at h0
      have hsnd := (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2))).comp_hasDerivAt t h0
      have hcoord :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hsnd
      have harg : (torusEmbedding I₀ u v (φ₀ + t • I₀)).1.ofLp 0 -
          (torusEmbedding I₀ u v (φ₀ + t • I₀)).1.ofLp 1 = ψ t := by
        simp only [torusEmbedding_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          φ₀, I₀, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      refine (hcoord.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [harg]
      simp only [ContinuousLinearMap.coe_snd', EuclideanSpace.proj, PiLp.proj_apply,
        PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one, neg_mul]
    -- Step 2: `2π`-periodicity of `v` gives `g(2π) = g(0)`, so Rolle's theorem gives `g'(c) = 0`.
    have hg_per : g (2 * Real.pi) = g 0 := by
      have hlat : (2 * Real.pi) • I₀ = twoPiLatticeVec ![1, 1] := by
        ext i; fin_cases i <;> simp [I₀, twoPiLatticeVec_ofLp]
      have hv_eq : v (φ₀ + (2 * Real.pi) • I₀) = v φ₀ := by
        rw [hlat]
        exact isTwoPiPeriodic_iff.mp hvP φ₀ ![1, 1]
      simp only [g, hv_eq, zero_smul, add_zero]
    have hg_cont : ContinuousOn g (Set.Icc 0 (2 * Real.pi)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ -ε * Real.sin (ψ t))
      Real.two_pi_pos hg_cont (fun t _ ↦ hg_deriv t)
    rw [hg_per, sub_self, zero_div] at hc
    -- Step 3: Cauchy–Schwarz and `δ ≤ 1` trap `ψ(c)` in `(0, π)`, contradicting `ε ≠ 0`.
    have hd_norm : ‖d‖ = Real.sqrt 2 := by
      have hsq : ‖d‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num [d]
      rw [← Real.sqrt_sq (norm_nonneg d), hsq]
    have hdiff_lt :
        |(u (φ₀ + c • I₀)).ofLp 0 - (u (φ₀ + c • I₀)).ofLp 1| < Real.sqrt 2 := by
      have hinner : (u (φ₀ + c • I₀)).ofLp 0 - (u (φ₀ + c • I₀)).ofLp 1 =
          ⟪d, u (φ₀ + c • I₀)⟫_ℝ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          RCLike.inner_apply, conj_trivial]
        ring
      have hcs : |⟪d, u (φ₀ + c • I₀)⟫_ℝ| ≤ ‖d‖ * ‖u (φ₀ + c • I₀)‖ :=
        abs_real_inner_le_norm d (u (φ₀ + c • I₀))
      have hu_lt : ‖u (φ₀ + c • I₀)‖ < 1 := (hbd (φ₀ + c • I₀)).1.trans_le hδ.2
      rw [hinner]
      calc |⟪d, u (φ₀ + c • I₀)⟫_ℝ|
          ≤ Real.sqrt 2 * ‖u (φ₀ + c • I₀)‖ := by rwa [← hd_norm]
        _ < Real.sqrt 2 * 1 := mul_lt_mul_of_pos_left hu_lt (Real.sqrt_pos.mpr two_pos)
        _ = Real.sqrt 2 := mul_one _
    have hsqrt_lt : Real.sqrt 2 < Real.pi / 2 := by
      have hsin := Real.sin_lt (by positivity : (0 : ℝ) < Real.pi / 4)
      rw [Real.sin_pi_div_four] at hsin
      linarith
    have hψ_bounds : 0 < ψ c ∧ ψ c < Real.pi := by
      have habs : |(u (φ₀ + c • I₀)).ofLp 0 - (u (φ₀ + c • I₀)).ofLp 1| < Real.pi / 2 :=
        hdiff_lt.trans hsqrt_lt
      rw [abs_lt] at habs
      simp only [ψ]
      constructor <;> linarith
    have hsin_pos : 0 < Real.sin (ψ c) := Real.sin_pos_of_pos_of_lt_pi hψ_bounds.1 hψ_bounds.2
    exact mul_ne_zero (neg_ne_zero.mpr hε) hsin_pos.ne' hc

/-- **Kolmogorov, Diophantine, and Periodic-Orbit Twist Sharpness**: synthesizes positive and
negative witnesses separating Kolmogorov non-degeneracy from linearity and Nekhoroshev steepness,
Diophantine nonresonance (`![1, √2]` vs `![1, 1]`), frequency invariance (`(1, 0)` vs `0`), and
localized area-preserving return-map twist perturbations eliminating all iterate degeneracies
`det (1 - B ^ n) ≠ 0`. -/
theorem kam_diophantine_torus_sharpness
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] (freq I₀ : V) (J₀ : EuclideanSpace ℝ (Fin 2))
    {φ : ℂ → ℂ} {p : ℂ} {k : ℕ} {A : ℂ →L[ℝ] ℂ}
    (hk : 0 < k) (hp : φ^[k] p = p) (hA : HasFDerivAt φ^[k] A p) (hdet : A.det = 1)
    (hφ : ∀ j < k, ContinuousAt φ (φ^[j] p)) {r : ℝ} (hr : 0 < r)
    (horb : ∀ j, 0 < j → j < k → r ≤ ‖φ^[j] p - p‖) {ε : ℝ} (hε : 0 < ε) :
    IsKolmogorovNondegenerate (kineticHamiltonian (V := V)) I₀ ∧
    IsKolmogorovNondegenerate indefiniteQuadratic J₀ ∧
    ¬ IsKolmogorovNondegenerate (fun I ↦ ⟪freq, I⟫_ℝ) I₀ ∧
    IsSteepOn (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) Set.univ
      (Metric.closedBall (WithLp.toLp 2 ![2, 0]) (1 / 2)) (3 / 2) 1 1 1 ∧
    (∀ g₀ C δ α : ℝ,
      ¬ IsSteepOn indefiniteQuadratic Set.univ {WithLp.toLp 2 ![1, -1]} g₀ C δ α) ∧
    IsDiophantineVector ![1, Real.sqrt 2] (1 / 2) 1 ∧
    (∀ γ τ : ℝ, ¬ IsDiophantineVector ![1, 1] γ τ) ∧
    IsQuasiperiodicInvariantTorus
      (integrableHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))))
      Set.univ (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) (1 / 2) 0 0 ∧
    ¬ IsQuasiperiodicInvariantTorus
      (integrableHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))))
      Set.univ (WithLp.toLp 2 ![1, 0]) 0 (1 / 2) 0 0 ∧
    (∃ H : ℂ → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      (∃ K, LipschitzWith K (TauCeti.stdComplexSymplecticForm.hamiltonianVectorField H)) ∧
      ∀ {K : NNReal}
        (hX : LipschitzWith K (TauCeti.stdComplexSymplecticForm.hamiltonianVectorField H)),
        TauCeti.stdComplexSymplecticForm.hamiltonianFlow H hX 1 p = p ∧
        (∀ w, r ≤ ‖w - p‖ → TauCeti.stdComplexSymplecticForm.hamiltonianFlow H hX 1 w = w) ∧
        (∀ w, ‖TauCeti.stdComplexSymplecticForm.hamiltonianFlow H hX 1 w - w‖ ≤ ε) ∧
        (φ ∘ TauCeti.stdComplexSymplecticForm.hamiltonianFlow H hX 1)^[k] p = p ∧
        ∃ B : ℂ →L[ℝ] ℂ,
          HasFDerivAt (φ ∘ TauCeti.stdComplexSymplecticForm.hamiltonianFlow H hX 1)^[k] B p ∧
          ∀ n ≠ 0, (1 - B ^ n).det ≠ 0) :=
  ⟨isKolmogorovNondegenerate_kineticHamiltonian I₀,
    isKolmogorovNondegenerate_indefiniteQuadratic J₀,
    not_isKolmogorovNondegenerate_inner freq I₀,
    isSteepOn_kineticHamiltonian_of_closedBall,
    not_isSteepOn_indefiniteQuadratic (Set.mem_singleton _),
    isDiophantineVector_one_sqrt_two,
    not_isDiophantineVector_one_one,
    isQuasiperiodicInvariantTorus_kineticHamiltonian,
    not_isQuasiperiodicInvariantTorus_kineticHamiltonian_zero_freq,
    TauCeti.exists_hamiltonianFlow_forall_det_one_sub_pow_ne_zero hk hp hA hdet hφ hr horb hε⟩

end Sharpness

end PaperLib.Dynamics.Hamiltonian
