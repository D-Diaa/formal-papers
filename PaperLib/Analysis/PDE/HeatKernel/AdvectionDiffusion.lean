/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HeatKernel.OneDimConvolution
public import PaperLib.Analysis.NonlinearKineticDecoupling.CounterPropRiemann

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Diagonal Linear Advection--Diffusion Viscous Approximations

This module develops the general $n$-dimensional diagonal linear hyperbolic conservation system
$\partial_t u + \partial_x F_\lambda(u) = 0$ with flux
`diagAdvectionFlux lam u i = lam i * u i`, its exact characteristic semigroup flow
`diagAdvectionFlow`, and its explicit parabolic Gaussian heat-kernel viscous approximation
`diagAdvectionViscousApprox` constructed via `TauCeti.heatKernel`.

Using the one-dimensional heat-kernel convolution calculus from
`PaperLib.Analysis.PDE.HeatKernel.OneDimConvolution`, we establish joint $C^2$ regularity,
pointwise satisfaction of the parabolic conservation law, global $L^1(\mathbb{R}; \mathbb{R}^n)$
integrability, uniform distributional total-variation bounds
$\mathrm{TV}(u^\varepsilon(t)) \le n\,\mathrm{TV}(u_0)$, quantitative $O(\sqrt{\varepsilon t})$
$L^1(\mathbb{R}; \mathbb{R}^n)$ convergence rates for $\mathrm{BV}$ initial data, the classical
parabolic viscosity solution property `MeasureTheory.IsViscousConservationSolutionOn` for arbitrary
$L^1(\mathbb{R}; \mathbb{R}^n)$ data, and strong global $L^1(\mathbb{R}; \mathbb{R}^n)$
vanishing-viscosity convergence as $\varepsilon \to 0^+$ under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.diagAdvectionFlux`: diagonal linear advection flux
  $F_\lambda(u)_i = \lambda_i u_i$.
* `PaperLib.Analysis.PDE.diagAdvectionCoord`: $i$-th coordinate projection
  $x \mapsto u(x)_i e_i$.
* `PaperLib.Analysis.PDE.diagAdvectionFlow`: inviscid characteristic flow
  $(S_\lambda(t) u)(x)_i = u(x - \lambda_i t)_i$.
* `PaperLib.Analysis.PDE.diagAdvectionViscousApprox`: explicit Gaussian heat-kernel viscous
  approximation $u^\varepsilon(t, x)$.

## Main results

* `PaperLib.Analysis.PDE.distributionalTV_sum_diagAdvectionCoord_le`:
  coordinate total-variation sum bound.
* `PaperLib.Analysis.PDE.contDiffOn_diagAdvectionViscousApprox`,
  `PaperLib.Analysis.PDE.pde_diagAdvectionViscousApprox`:
  joint $C^2$ regularity and pointwise parabolic PDE satisfaction.
* `PaperLib.Analysis.PDE.integrable_diagAdvectionViscousApprox`,
  `PaperLib.Analysis.PDE.distributionalTV_diagAdvectionViscousApprox_le`:
  global $L^1$ integrability and uniform $\mathrm{BV}$ bound.
* `PaperLib.Analysis.PDE.eLpNorm_diagAdvectionViscousApprox_sub_flow_le`,
  `PaperLib.Analysis.PDE.eLpNorm_diagAdvectionViscousApprox_sub_flow_le_of_distributionalTV`:
  quantitative $O(\sqrt{\varepsilon t})$ $L^1$ convergence rates for $\mathrm{BV}$ data.
* `PaperLib.Analysis.PDE.isViscousConservationSolutionOn_diagAdvectionViscousApprox`,
  `PaperLib.Analysis.PDE.tendsto_eLpNorm_diagAdvectionViscousApprox_sub_flow_univ`,
  `PaperLib.Analysis.PDE.tendsto_eLpNorm_diagAdvectionViscousApprox_sub_flow`:
  classical parabolic viscosity solution property and strong $L^1$ vanishing-viscosity limit.

## References

* S. Bianchini and A. Bressan, *Vanishing viscosity solutions of nonlinear hyperbolic systems*,
  Ann. of Math. (2) 161 (2005), 223--342, DOI 10.4007/annals.2005.161.223.
* A. Bressan, *Hyperbolic Systems of Conservation Laws*, Oxford University Press, 2000,
  DOI 10.1093/oso/9780198507000.001.0001.
* P. D. Lax, *Hyperbolic Systems of Conservation Laws and the Mathematical Theory of Shock Waves*,
  SIAM, 1973, DOI 10.1137/1.9781611970562.
* D. Serre, *Systems of Conservation Laws 1*, Cambridge University Press, 1999,
  DOI 10.1017/cbo9780511612374.
-/

public section

namespace PaperLib.Analysis.PDE

open Filter MeasureTheory
open TauCeti (heatKernel)
open scoped RealInnerProductSpace ENNReal ContDiff Convolution Topology

/-! ### Section 1: Diagonal Flux, Coordinate Projections, and Characteristic Flow -/

section FlowAndCoords

/-- Diagonal linear advection flux $F_\lambda(u) = \sum_i (\lambda_i u_i) e_i$ on
$\mathbb{R}^n$. -/
@[expose] noncomputable def diagAdvectionFlux {n : ℕ} (lam : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, (lam i * u i) • EuclideanSpace.single i (1 : ℝ)

/-- Coordinatewise evaluation of `diagAdvectionFlux`. -/
@[simp, grind =]
lemma diagAdvectionFlux_apply {n : ℕ} (lam : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagAdvectionFlux lam u i = lam i * u i := by
  simp [diagAdvectionFlux, Pi.single_apply]

/-- `diagAdvectionFlux` maps the zero state to zero. -/
@[simp]
lemma diagAdvectionFlux_zero {n : ℕ} (lam : Fin n → ℝ) :
    diagAdvectionFlux lam 0 = 0 := by
  ext i
  simp

/-- Coordinate projection $x \mapsto u(x)_i e_i$ on $\mathbb{R}^n$-valued spatial profiles. -/
@[expose] noncomputable def diagAdvectionCoord {n : ℕ} (i : Fin n)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  u x i • EuclideanSpace.single i (1 : ℝ)

/-- Coordinatewise evaluation of `diagAdvectionCoord`. -/
@[simp, grind =]
lemma diagAdvectionCoord_apply {n : ℕ} (i : Fin n)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) (j : Fin n) :
    diagAdvectionCoord i u x j = if j = i then u x i else 0 := by
  by_cases hj : j = i <;> simp [diagAdvectionCoord, hj]

/-- Coordinate projection of the zero profile is zero. -/
@[simp]
lemma diagAdvectionCoord_zero {n : ℕ} (i : Fin n) :
    diagAdvectionCoord i 0 = 0 := by
  ext x j
  simp

/-- Decomposition of a spatial profile into the sum of its `diagAdvectionCoord` projections. -/
lemma sum_diagAdvectionCoord_eq {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    ∑ i : Fin n, diagAdvectionCoord i u x = u x := by
  ext j
  simp

/-- Commutation of `diagAdvectionCoord` with `MeasureTheory.spatialShift`. -/
lemma diagAdvectionCoord_spatialShift {n : ℕ} (i : Fin n) (h : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    diagAdvectionCoord i (MeasureTheory.spatialShift h u) =
      MeasureTheory.spatialShift h (diagAdvectionCoord i u) := by
  ext x j
  by_cases hj : j = i <;> simp [hj]

/-- `diagAdvectionCoord i` preserves global $L^1(\mathbb{R})$ integrability. -/
lemma integrable_diagAdvectionCoord {n : ℕ} (i : Fin n)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : Integrable u volume) :
    Integrable (diagAdvectionCoord i u) volume :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu).smul_const _

/-- `diagAdvectionCoord i` preserves local integrability on $\mathbb{R}$. -/
lemma locallyIntegrable_diagAdvectionCoord {n : ℕ} (i : Fin n)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (diagAdvectionCoord i u) volume :=
  MeasureTheory.locallyIntegrable_iff.mpr fun K hK ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
      (MeasureTheory.locallyIntegrable_iff.mp hu K hK)).smul_const _

/-- The sum of the coordinatewise distributional total variations is at most
$n \cdot \mathrm{TV}(u)$. -/
theorem distributionalTV_sum_diagAdvectionCoord_le {n : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, MeasureTheory.distributionalTV (diagAdvectionCoord i u) ≤
      (n : ℝ≥0∞) * MeasureTheory.distributionalTV u := by
  calc
    ∑ i : Fin n, MeasureTheory.distributionalTV (diagAdvectionCoord i u)
        ≤ ∑ _i : Fin n, MeasureTheory.distributionalTV u :=
      Finset.sum_le_sum fun i _ ↦ MeasureTheory.distributionalTV_coord_le i u
    _ = (n : ℝ≥0∞) * MeasureTheory.distributionalTV u := by
      simp

/-- Inviscid diagonal characteristic flow
$(S_\lambda(t) u)(x) = \sum_i u(x - \lambda_i t)_i e_i$. -/
@[expose] noncomputable def diagAdvectionFlow {n : ℕ} (lam : Fin n → ℝ) (t : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, u (x - lam i * t) i • EuclideanSpace.single i (1 : ℝ)

/-- Coordinatewise evaluation of `diagAdvectionFlow`. -/
@[simp, grind =]
lemma diagAdvectionFlow_apply {n : ℕ} (lam : Fin n → ℝ) (t : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) (i : Fin n) :
    diagAdvectionFlow lam t u x i = u (x - lam i * t) i := by
  simp [diagAdvectionFlow, Pi.single_apply]

/-- Semigroup identity law `diagAdvectionFlow lam 0 u = u`. -/
@[simp]
theorem diagAdvectionFlow_zero {n : ℕ} (lam : Fin n → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    diagAdvectionFlow lam 0 u = u := by
  ext x i
  simp

/-- Group composition law
`diagAdvectionFlow lam (t + s) u = diagAdvectionFlow lam t (diagAdvectionFlow lam s u)`. -/
theorem diagAdvectionFlow_add {n : ℕ} (lam : Fin n → ℝ) (t s : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    diagAdvectionFlow lam (t + s) u =
      diagAdvectionFlow lam t (diagAdvectionFlow lam s u) := by
  ext x i
  simp only [diagAdvectionFlow_apply]
  ring_nf

/-- Spatial translation equivariance of `diagAdvectionFlow` under
`MeasureTheory.spatialShift`. -/
theorem diagAdvectionFlow_spatialShift {n : ℕ} (lam : Fin n → ℝ) (t h : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    diagAdvectionFlow lam t (MeasureTheory.spatialShift h u) =
      MeasureTheory.spatialShift h (diagAdvectionFlow lam t u) := by
  ext x i
  simp only [diagAdvectionFlow_apply, MeasureTheory.spatialShift_apply]
  ring_nf

private lemma integrable_finset_sum_fun {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `diagAdvectionFlow lam t` preserves global $L^1(\mathbb{R})$ integrability. -/
@[simp]
theorem integrable_diagAdvectionFlow_iff {n : ℕ} (lam : Fin n → ℝ) (t : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    Integrable (diagAdvectionFlow lam t u) volume ↔ Integrable u volume := by
  constructor
  · intro hflow
    have hcoord : ∀ i : Fin n, Integrable (diagAdvectionCoord i u) volume := fun i ↦ by
      have hi : Integrable (fun x ↦ diagAdvectionFlow lam t u x i) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hflow
      have hsh : Integrable (MeasureTheory.spatialShift (lam i * t) (fun y ↦ u y i)) volume := by
        rw [show MeasureTheory.spatialShift (lam i * t) (fun y ↦ u y i) =
            fun x ↦ diagAdvectionFlow lam t u x i from
          funext fun x ↦ (diagAdvectionFlow_apply lam t u x i).symm]
        exact hi
      have hsc : Integrable (fun y ↦ u y i) volume :=
        (MeasureTheory.integrable_spatialShift_iff (lam i * t) (fun y ↦ u y i)).mp hsh
      exact hsc.smul_const _
    rw [show u = fun x ↦ ∑ i : Fin n, diagAdvectionCoord i u x from
      funext fun x ↦ (sum_diagAdvectionCoord_eq u x).symm]
    exact integrable_finset_sum_fun Finset.univ _ fun i _ ↦ hcoord i
  · intro hu
    have hcoord : ∀ i : Fin n,
        Integrable (fun x ↦ u (x - lam i * t) i • EuclideanSpace.single i (1 : ℝ)) volume :=
      fun i ↦ by
        rw [show (fun x ↦ u (x - lam i * t) i • EuclideanSpace.single i (1 : ℝ)) =
            MeasureTheory.spatialShift (lam i * t) (diagAdvectionCoord i u) from rfl,
          MeasureTheory.integrable_spatialShift_iff]
        exact integrable_diagAdvectionCoord i hu
    exact integrable_finset_sum_fun Finset.univ _ fun i _ ↦ hcoord i

end FlowAndCoords

/-! ### Section 2: Explicit Gaussian Heat-Kernel Viscous Approximation -/

section ViscousApproxDef

/-- Explicit parabolic Gaussian heat-kernel viscous approximation $u^\varepsilon(t, x)$ for
the diagonal advection flux `diagAdvectionFlux lam`: equal to
$\sum_i (K_{\varepsilon t} \star u_{0,i})(x - \lambda_i t)\,e_i$ when $\varepsilon > 0$ and
$t > 0$, to the inviscid characteristic flow `diagAdvectionFlow lam t u₀ x` when
$\varepsilon \le 0$ and $t > 0$, and to $u_0(x)$ when $t \le 0$. -/
@[expose] noncomputable def diagAdvectionViscousApprox {n : ℕ} (lam : Fin n → ℝ) (ε : ℝ)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin n)) (t x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if 0 < ε ∧ 0 < t then
    ∑ i : Fin n,
      (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x - lam i * t) •
        EuclideanSpace.single i (1 : ℝ)
  else if 0 < t then diagAdvectionFlow lam t u₀ x else u₀ x

/-- Pointwise evaluation formula for `diagAdvectionViscousApprox`. -/
@[grind =]
lemma diagAdvectionViscousApprox_apply {n : ℕ} (lam : Fin n → ℝ) (ε : ℝ)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin n)) (t x : ℝ) :
    diagAdvectionViscousApprox lam ε u₀ t x =
      if 0 < ε ∧ 0 < t then
        ∑ i : Fin n,
          (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x - lam i * t) •
            EuclideanSpace.single i (1 : ℝ)
      else if 0 < t then diagAdvectionFlow lam t u₀ x else u₀ x := rfl

/-- Explicit Gaussian heat-convolution formula for `diagAdvectionViscousApprox` when
$\varepsilon > 0$ and $t > 0$. -/
lemma diagAdvectionViscousApprox_of_pos {n : ℕ} (lam : Fin n → ℝ) {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (u₀ : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    diagAdvectionViscousApprox lam ε u₀ t x =
      ∑ i : Fin n,
        (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x - lam i * t) •
          EuclideanSpace.single i (1 : ℝ) := by
  rw [diagAdvectionViscousApprox_apply, ite_eq_left_iff]
  exact fun h ↦ (h ⟨hε, ht⟩).elim

/-- Coordinatewise evaluation of `diagAdvectionViscousApprox` when $\varepsilon > 0$ and
$t > 0$. -/
lemma diagAdvectionViscousApprox_apply_of_pos {n : ℕ} (lam : Fin n → ℝ) {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (u₀ : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) (i : Fin n) :
    diagAdvectionViscousApprox lam ε u₀ t x i =
      (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x - lam i * t) := by
  simp [diagAdvectionViscousApprox_of_pos lam hε ht, Pi.single_apply]

/-- For $\varepsilon \le 0$ and $t \ge 0$, `diagAdvectionViscousApprox` coincides with the
inviscid characteristic flow `diagAdvectionFlow lam t u₀`. -/
lemma diagAdvectionViscousApprox_of_nonpos_left {n : ℕ} (lam : Fin n → ℝ) {ε : ℝ}
    (hε : ε ≤ 0) (u₀ : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    diagAdvectionViscousApprox lam ε u₀ t = diagAdvectionFlow lam t u₀ := by
  ext x i
  rw [diagAdvectionViscousApprox_apply,
    ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_ge hε h.left).elim)]
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h ht').elim)]

/-- For $t \le 0$, `diagAdvectionViscousApprox` reduces to the initial profile $u_0$. -/
lemma diagAdvectionViscousApprox_of_nonpos_right {n : ℕ} (lam : Fin n → ℝ) {t : ℝ}
    (ht : t ≤ 0) (ε : ℝ) (u₀ : ℝ → EuclideanSpace ℝ (Fin n)) :
    diagAdvectionViscousApprox lam ε u₀ t = u₀ := by
  ext x i
  rw [diagAdvectionViscousApprox_apply,
    ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_ge ht h.right).elim),
    ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_ge ht h).elim)]

/-- At zero viscosity $\varepsilon = 0$ and $t \ge 0$, `diagAdvectionViscousApprox` equals
the inviscid characteristic flow `diagAdvectionFlow lam t u₀`. -/
lemma diagAdvectionViscousApprox_zero_left {n : ℕ} (lam : Fin n → ℝ)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    diagAdvectionViscousApprox lam 0 u₀ t = diagAdvectionFlow lam t u₀ :=
  diagAdvectionViscousApprox_of_nonpos_left lam le_rfl u₀ ht

/-- At initial time $t = 0$, `diagAdvectionViscousApprox` equals $u_0$. -/
@[simp]
lemma diagAdvectionViscousApprox_zero_right {n : ℕ} (lam : Fin n → ℝ) (ε : ℝ)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin n)) :
    diagAdvectionViscousApprox lam ε u₀ 0 = u₀ :=
  diagAdvectionViscousApprox_of_nonpos_right lam le_rfl ε u₀

/-- `diagAdvectionViscousApprox` preserves the zero initial profile for all $\varepsilon$ and
$t$. -/
@[simp]
lemma diagAdvectionViscousApprox_zero {n : ℕ} (lam : Fin n → ℝ) (ε t : ℝ) :
    diagAdvectionViscousApprox lam ε 0 t = 0 := by
  ext x i
  rw [diagAdvectionViscousApprox_apply]
  split_ifs
  · simp [MeasureTheory.convolution_def]
  · simp [diagAdvectionFlow]
  · rfl

/-- Coordinate projection formula for `diagAdvectionViscousApprox` when $\varepsilon > 0$ and
$t > 0$. -/
lemma diagAdvectionCoord_diagAdvectionViscousApprox_of_pos {n : ℕ} (lam : Fin n → ℝ)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (i : Fin n) (u₀ : ℝ → EuclideanSpace ℝ (Fin n)) :
    diagAdvectionCoord i (diagAdvectionViscousApprox lam ε u₀ t) =
      MeasureTheory.spatialShift (lam i * t) (fun x ↦
        (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) x •
          EuclideanSpace.single i (1 : ℝ)) := by
  ext x j
  by_cases hj : j = i <;>
    simp [hj, diagAdvectionViscousApprox_apply_of_pos lam hε ht]

end ViscousApproxDef

/-! ### Section 3: Smoothness, Parabolic PDE, Integrability, and BV Bounds -/

section PdeAndBV

/-- Joint $C^2$ regularity of `diagAdvectionViscousApprox lam ε u₀` on
$(0, \infty) \times \mathbb{R}$ for every $\varepsilon > 0$ and integrable initial profile
$u_0 \in L^1(\mathbb{R}; \mathbb{R}^n)$. -/
theorem contDiffOn_diagAdvectionViscousApprox {n : ℕ} (lam : Fin n → ℝ) {ε : ℝ}
    (hε : 0 < ε) {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : Integrable u₀ volume) :
    ContDiffOn ℝ 2 (Function.uncurry (diagAdvectionViscousApprox lam ε u₀))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hg : ∀ i : Fin n, Integrable (fun y ↦ u₀ y i) volume := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu₀
  have hsum : ContDiffOn ℝ 2
      (fun p : ℝ × ℝ ↦ ∑ i : Fin n,
        (TauCeti.heatKernel (ε * p.fst) ⋆ (fun y ↦ u₀ y i)) (p.snd + (-lam i) * p.fst) •
          EuclideanSpace.single i (1 : ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ContDiffOn.sum fun i _ ↦
      (contDiffOn_heatKernel_convolution_shift hε (-lam i) (hg i)).smul contDiffOn_const
  refine hsum.congr fun p hp ↦ ?_
  have hp_pos : 0 < p.fst := hp.left
  rw [Function.uncurry_apply_pair, diagAdvectionViscousApprox_of_pos lam hε hp_pos]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_eq_add_neg, neg_mul]

/-- Pointwise satisfaction of the parabolic conservation law
$\partial_t u^\varepsilon + \partial_x F_\lambda(u^\varepsilon) =
\varepsilon\,\partial_{xx} u^\varepsilon$ by `diagAdvectionViscousApprox` for every
$\varepsilon > 0$, $t > 0$, $x \in \mathbb{R}$, and $u_0 \in L^1(\mathbb{R}; \mathbb{R}^n)$. -/
theorem pde_diagAdvectionViscousApprox {n : ℕ} (lam : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε)
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : Integrable u₀ volume)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ diagAdvectionViscousApprox lam ε u₀ s x) t +
      deriv (fun y ↦ diagAdvectionFlux lam (diagAdvectionViscousApprox lam ε u₀ t y)) x =
      ε • deriv (deriv (diagAdvectionViscousApprox lam ε u₀ t)) x := by
  have hg : ∀ i : Fin n, Integrable (fun y ↦ u₀ y i) volume := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu₀
  have hst : 0 < ε * t := mul_pos hε ht
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let w : Fin n → ℝ → ℝ → ℝ := fun i s y ↦
    (TauCeti.heatKernel (ε * s) ⋆ (fun r ↦ u₀ r i)) (y - lam i * s)
  have hdt_i : ∀ i : Fin n, HasDerivAt (fun s ↦ w i s x)
      (deriv (fun s ↦ w i s x) t) t := fun i ↦ by
    have hd := hasDerivAt_heatKernel_convolution_time_shift hε (-lam i) (hg i) ht x
    have heq : (fun s ↦ (TauCeti.heatKernel (ε * s) ⋆ (fun r ↦ u₀ r i)) (x + -lam i * s)) =
        fun s ↦ w i s x := funext fun s ↦ by simp [w, sub_eq_add_neg, neg_mul]
    rw [heq] at hd
    exact hd.differentiableAt.hasDerivAt
  have hdx1_i : ∀ (i : Fin n) (z : ℝ), HasDerivAt (fun y ↦ w i t y)
      (deriv (fun y ↦ w i t y) z) z := fun i z ↦ by
    have hd := (hasDerivAt_heatKernel_convolution_space (hg i) hst (z - lam i * t)).comp_add_const
      z (-(lam i * t))
    have heq : (fun y ↦ (TauCeti.heatKernel (ε * t) ⋆ (fun r ↦ u₀ r i)) (y + -(lam i * t))) =
        fun y ↦ w i t y := funext fun y ↦ by simp [w, sub_eq_add_neg]
    rw [heq] at hd
    exact hd.differentiableAt.hasDerivAt
  have hdx2_i : ∀ i : Fin n, HasDerivAt (deriv (fun y ↦ w i t y))
      (deriv (deriv (fun y ↦ w i t y)) x) x := fun i ↦ by
    have hfun : deriv (fun y ↦ w i t y) =
        fun z ↦ deriv (TauCeti.heatKernel (ε * t) ⋆ (fun r ↦ u₀ r i)) (z + -(lam i * t)) :=
      funext fun z ↦ by
        have hd1 :=
          (hasDerivAt_heatKernel_convolution_space (hg i) hst (z - lam i * t)).comp_add_const
            z (-(lam i * t))
        have hd2 := hasDerivAt_heatKernel_convolution_space (hg i) hst (z - lam i * t)
        have heq : (fun y ↦ (TauCeti.heatKernel (ε * t) ⋆ (fun r ↦ u₀ r i)) (y + -(lam i * t))) =
            fun y ↦ w i t y := funext fun y ↦ by simp [w, sub_eq_add_neg]
        rw [heq] at hd1
        rw [hd1.deriv, ← sub_eq_add_neg, hd2.deriv]
    have hd := (hasDerivAt_deriv_heatKernel_convolution_space (hg i) hst
      (x - lam i * t)).comp_add_const x (-(lam i * t))
    rw [← hfun] at hd
    exact hd.differentiableAt.hasDerivAt
  have hev_u : (fun s ↦ diagAdvectionViscousApprox lam ε u₀ s x) =ᶠ[𝓝 t]
      fun s ↦ ∑ i : Fin n, w i s x • e i := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [diagAdvectionViscousApprox_of_pos lam hε hs, w, e]
  have hdt : HasDerivAt (fun s ↦ diagAdvectionViscousApprox lam ε u₀ s x)
      (∑ i : Fin n, deriv (fun s ↦ w i s x) t • e i) t :=
    (HasDerivAt.fun_sum fun i _ ↦ (hdt_i i).smul_const (e i)).congr_of_eventuallyEq hev_u
  have hu_t : diagAdvectionViscousApprox lam ε u₀ t =
      fun y ↦ ∑ i : Fin n, w i t y • e i :=
    funext fun y ↦ diagAdvectionViscousApprox_of_pos lam hε ht u₀ y
  have hF_t : (fun y ↦ diagAdvectionFlux lam (diagAdvectionViscousApprox lam ε u₀ t y)) =
      fun y ↦ ∑ i : Fin n, (lam i * w i t y) • e i := by
    ext y j
    simp [diagAdvectionFlux, diagAdvectionViscousApprox_apply_of_pos lam hε ht, w, e]
  have hd_u : ∀ z, HasDerivAt (diagAdvectionViscousApprox lam ε u₀ t)
      (∑ i : Fin n, deriv (fun y ↦ w i t y) z • e i) z := fun z ↦ by
    rw [hu_t]
    exact HasDerivAt.fun_sum fun i _ ↦ (hdx1_i i z).smul_const (e i)
  have hd_F : HasDerivAt
      (fun y ↦ diagAdvectionFlux lam (diagAdvectionViscousApprox lam ε u₀ t y))
      (∑ i : Fin n, (lam i * deriv (fun y ↦ w i t y) x) • e i) x := by
    rw [hF_t]
    exact HasDerivAt.fun_sum fun i _ ↦ ((hdx1_i i x).const_mul (lam i)).smul_const (e i)
  have hd_u2 : HasDerivAt (deriv (diagAdvectionViscousApprox lam ε u₀ t))
      (∑ i : Fin n, deriv (deriv (fun y ↦ w i t y)) x • e i) x := by
    rw [funext fun z ↦ (hd_u z).deriv]
    exact HasDerivAt.fun_sum fun i _ ↦ (hdx2_i i).smul_const (e i)
  rw [hdt.deriv, hd_F.deriv, hd_u2.deriv]
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, e]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact pde_heatKernel_convolution_shift hε (lam j) (hg j) ht x

/-- Global $L^1(\mathbb{R})$ integrability of `diagAdvectionViscousApprox lam ε u₀ t` for all
$\varepsilon, t \in \mathbb{R}$ and integrable initial data
$u_0 \in L^1(\mathbb{R}; \mathbb{R}^n)$. -/
theorem integrable_diagAdvectionViscousApprox {n : ℕ} (lam : Fin n → ℝ) (ε t : ℝ)
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : Integrable u₀ volume) :
    Integrable (diagAdvectionViscousApprox lam ε u₀ t) volume := by
  by_cases h : 0 < ε ∧ 0 < t
  · have hg : ∀ i : Fin n, Integrable (fun y ↦ u₀ y i) volume := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu₀
    have hc_int : ∀ i : Fin n,
        Integrable (diagAdvectionCoord i (diagAdvectionViscousApprox lam ε u₀ t)) volume :=
      fun i ↦ by
        rw [diagAdvectionCoord_diagAdvectionViscousApprox_of_pos lam h.left h.right,
          MeasureTheory.integrable_spatialShift_iff]
        exact (integrable_heatKernel_convolution (mul_pos h.left h.right) (hg i)).smul_const _
    rw [show diagAdvectionViscousApprox lam ε u₀ t =
        fun x ↦ ∑ i : Fin n, diagAdvectionCoord i (diagAdvectionViscousApprox lam ε u₀ t) x from
      funext fun x ↦ (sum_diagAdvectionCoord_eq _ x).symm]
    exact integrable_finset_sum_fun Finset.univ _ fun i _ ↦ hc_int i
  · by_cases ht : 0 < t
    · have hε : ε ≤ 0 := not_lt.mp fun hε' ↦ h ⟨hε', ht⟩
      rw [diagAdvectionViscousApprox_of_nonpos_left lam hε u₀ ht.le,
        integrable_diagAdvectionFlow_iff]
      exact hu₀
    · rw [diagAdvectionViscousApprox_of_nonpos_right lam (not_lt.mp ht) ε u₀]
      exact hu₀

/-- Coordinatewise spatial total-variation contraction for `diagAdvectionViscousApprox` for all
$\varepsilon, t \in \mathbb{R}$. -/
theorem distributionalTV_diagAdvectionCoord_diagAdvectionViscousApprox_le {n : ℕ}
    (lam : Fin n → ℝ) (ε t : ℝ) (i : Fin n) {u₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₀ : Integrable u₀ volume) :
    MeasureTheory.distributionalTV
        (diagAdvectionCoord i (diagAdvectionViscousApprox lam ε u₀ t)) ≤
      MeasureTheory.distributionalTV (diagAdvectionCoord i u₀) := by
  by_cases h : 0 < ε ∧ 0 < t
  · rw [diagAdvectionCoord_diagAdvectionViscousApprox_of_pos lam h.left h.right,
      MeasureTheory.distributionalTV_spatialShift]
    have hg : Integrable (fun y ↦ u₀ y i) volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu₀
    exact distributionalTV_heatKernel_convolution_coord_le (mul_pos h.left h.right) i hg
  · by_cases ht : 0 < t
    · have hε : ε ≤ 0 := not_lt.mp fun hε' ↦ h ⟨hε', ht⟩
      rw [diagAdvectionViscousApprox_of_nonpos_left lam hε u₀ ht.le]
      have hcoord : diagAdvectionCoord i (diagAdvectionFlow lam t u₀) =
          MeasureTheory.spatialShift (lam i * t) (diagAdvectionCoord i u₀) := by
        ext x j
        by_cases hj : j = i <;> simp [hj]
      rw [hcoord, MeasureTheory.distributionalTV_spatialShift]
    · rw [diagAdvectionViscousApprox_of_nonpos_right lam (not_lt.mp ht) ε u₀]

/-- Non-increase of the coordinatewise $\ell^1$ total-variation sum under
`diagAdvectionViscousApprox` for all $\varepsilon, t \in \mathbb{R}$. -/
theorem distributionalTV_diagAdvectionCoord_sum_diagAdvectionViscousApprox_le {n : ℕ}
    (lam : Fin n → ℝ) (ε t : ℝ) {u₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₀ : Integrable u₀ volume) :
    ∑ i : Fin n, MeasureTheory.distributionalTV
        (diagAdvectionCoord i (diagAdvectionViscousApprox lam ε u₀ t)) ≤
      ∑ i : Fin n, MeasureTheory.distributionalTV (diagAdvectionCoord i u₀) :=
  Finset.sum_le_sum fun i _ ↦
    distributionalTV_diagAdvectionCoord_diagAdvectionViscousApprox_le lam ε t i hu₀

private lemma locallyIntegrable_finset_sum_fun {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, LocallyIntegrable (f i) volume) :
    LocallyIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [locallyIntegrable_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma distributionalTV_finset_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → EuclideanSpace ℝ (Fin n))
    (hf : ∀ i ∈ s, LocallyIntegrable (f i) volume) :
    MeasureTheory.distributionalTV (fun x ↦ ∑ i ∈ s, f i x) ≤
      ∑ i ∈ s, MeasureTheory.distributionalTV (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, MeasureTheory.distributionalTV_apply]
    refine sSup_le ?_
    rintro _ ⟨φ, _, rfl⟩
    simp
  | insert a s ha ih =>
    have ha_loc : LocallyIntegrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hs_loc : ∀ i ∈ s, LocallyIntegrable (f i) volume := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hsum_loc : LocallyIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume :=
      locallyIntegrable_finset_sum_fun s f hs_loc
    simp_rw [Finset.sum_insert ha]
    exact (MeasureTheory.distributionalTV_add_le ha_loc hsum_loc).trans
      (add_le_add le_rfl (ih hs_loc))

/-- The distributional total variation of `diagAdvectionViscousApprox lam ε u₀ t` is bounded
by the sum of the coordinatewise total variations of $u_0$. -/
theorem distributionalTV_diagAdvectionViscousApprox_le_sum_coord {n : ℕ}
    (lam : Fin n → ℝ) (ε t : ℝ) {u₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₀ : Integrable u₀ volume) :
    MeasureTheory.distributionalTV (diagAdvectionViscousApprox lam ε u₀ t) ≤
      ∑ i : Fin n, MeasureTheory.distributionalTV (diagAdvectionCoord i u₀) := by
  have hint := integrable_diagAdvectionViscousApprox lam ε t hu₀
  rw [show diagAdvectionViscousApprox lam ε u₀ t =
      fun x ↦ ∑ i : Fin n, diagAdvectionCoord i (diagAdvectionViscousApprox lam ε u₀ t) x from
    funext fun x ↦ (sum_diagAdvectionCoord_eq _ x).symm]
  refine (distributionalTV_finset_sum_le Finset.univ _ fun i _ ↦
    (integrable_diagAdvectionCoord i hint).locallyIntegrable).trans ?_
  exact distributionalTV_diagAdvectionCoord_sum_diagAdvectionViscousApprox_le lam ε t hu₀

/-- Uniform spatial $\mathrm{BV}$ bound for `diagAdvectionViscousApprox`: for all
$\varepsilon, t \in \mathbb{R}$ and integrable $u_0 \in L^1(\mathbb{R}; \mathbb{R}^n)$,
$\mathrm{TV}(u^\varepsilon(t)) \le n\,\mathrm{TV}(u_0)$. -/
theorem distributionalTV_diagAdvectionViscousApprox_le {n : ℕ} (lam : Fin n → ℝ) (ε t : ℝ)
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : Integrable u₀ volume) :
    MeasureTheory.distributionalTV (diagAdvectionViscousApprox lam ε u₀ t) ≤
      (n : ℝ≥0∞) * MeasureTheory.distributionalTV u₀ :=
  (distributionalTV_diagAdvectionViscousApprox_le_sum_coord lam ε t hu₀).trans
    (distributionalTV_sum_diagAdvectionCoord_le u₀)

end PdeAndBV

/-! ### Section 4: Quantitative $L^1$ Error Estimate, Viscous Solution, and Vanishing Viscosity -/

section QuantitativeAndConvergence

private lemma eLpNorm_sum_le_one {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun x ↦ ∑ i ∈ s, f i x) 1 volume ≤ ∑ i ∈ s, eLpNorm (f i) 1 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (eLpNorm_add_le (p := 1) le_rfl).trans (add_le_add le_rfl ih)

private lemma eLpNorm_smul_single_one {n : ℕ} (i : Fin n) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x ↦ f x • EuclideanSpace.single i (1 : ℝ)) 1 volume = eLpNorm f 1 volume :=
  eLpNorm_congr_norm_ae (hf.smul_const _) hf (Eventually.of_forall fun x ↦ by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one])

private lemma tendsto_mul_nhdsWithin_Ioi {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ a * s) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have hc : Continuous fun s : ℝ ↦ a * s := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
    Filter.mem_of_superset self_mem_nhdsWithin fun _ hs ↦ mul_pos ha hs⟩

private lemma tendsto_finset_sum_zero_ennreal {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Quantitative $O(\sqrt{\varepsilon t})$ global $L^1(\mathbb{R})$ error bound between
`diagAdvectionViscousApprox` and `diagAdvectionFlow` in terms of the coordinatewise total
variations of $u_0$. -/
theorem eLpNorm_diagAdvectionViscousApprox_sub_flow_le {n : ℕ} (lam : Fin n → ℝ)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) {u₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₀ : Integrable u₀ volume) :
    eLpNorm (fun x ↦ diagAdvectionViscousApprox lam ε u₀ t x - diagAdvectionFlow lam t u₀ x) 1
        volume ≤
      (∑ i : Fin n, MeasureTheory.distributionalTV (diagAdvectionCoord i u₀)) *
        ENNReal.ofReal ((∫ z : ℝ, |z| * TauCeti.heatKernel 1 z) * Real.sqrt (ε * t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp
  · by_cases htop : ∃ i : Fin n, MeasureTheory.distributionalTV (diagAdvectionCoord i u₀) = ⊤
    · obtain ⟨i₀, hi₀⟩ := htop
      have hle : MeasureTheory.distributionalTV (diagAdvectionCoord i₀ u₀) ≤
          ∑ i : Fin n, MeasureTheory.distributionalTV (diagAdvectionCoord i u₀) :=
        Finset.single_le_sum
          (f := fun i : Fin n ↦ MeasureTheory.distributionalTV (diagAdvectionCoord i u₀))
          (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)
      have hsum_top :
          ∑ i : Fin n, MeasureTheory.distributionalTV (diagAdvectionCoord i u₀) = ⊤ :=
        top_unique (hi₀ ▸ hle)
      have hc_pos : 0 < (∫ z : ℝ, |z| * TauCeti.heatKernel 1 z) * Real.sqrt (ε * t) :=
        mul_pos integral_abs_id_mul_heatKernel_one_pos (Real.sqrt_pos.mpr (mul_pos hε ht'))
      rw [hsum_top, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hc_pos).ne']
      exact le_top
    · push Not at htop
      have hc_bound : ∀ i : Fin n,
          eLpNorm (fun x ↦
            (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x - lam i * t) •
              EuclideanSpace.single i (1 : ℝ) -
            diagAdvectionCoord i u₀ (x - lam i * t)) 1 volume ≤
          MeasureTheory.distributionalTV (diagAdvectionCoord i u₀) *
            ENNReal.ofReal ((∫ z : ℝ, |z| * TauCeti.heatKernel 1 z) * Real.sqrt (ε * t)) :=
        fun i ↦ by
          have hg : Integrable (fun y ↦ u₀ y i) volume :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu₀
          let f : ℝ → EuclideanSpace ℝ (Fin n) := fun w ↦
            (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) w •
              EuclideanSpace.single i (1 : ℝ) - diagAdvectionCoord i u₀ w
          have hdiff_asm : AEStronglyMeasurable f volume :=
            (((integrable_heatKernel_convolution (mul_pos hε ht') hg).smul_const _).sub
              (integrable_diagAdvectionCoord i hu₀)).aestronglyMeasurable
          rw [show (fun x ↦ f (x - lam i * t)) = f ∘ fun x ↦ x - lam i * t from rfl,
            eLpNorm_comp_measurePreserving hdiff_asm
              (measurePreserving_sub_right volume (lam i * t))]
          have hne := htop i
          refine (eLpNorm_heatKernel_convolution_coord_sub_le (mul_pos hε ht')
            ENNReal.toReal_nonneg i hg (ENNReal.ofReal_toReal hne).symm.le).trans_eq ?_
          rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]
      have hsplit : (fun x ↦ diagAdvectionViscousApprox lam ε u₀ t x -
          diagAdvectionFlow lam t u₀ x) =
          fun x ↦ ∑ i : Fin n,
            ((TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x - lam i * t) •
              EuclideanSpace.single i (1 : ℝ) - diagAdvectionCoord i u₀ (x - lam i * t)) := by
        ext x j
        simp [diagAdvectionViscousApprox_apply_of_pos lam hε ht', Pi.single_apply]
      rw [hsplit, Finset.sum_mul]
      exact (eLpNorm_sum_le_one Finset.univ _).trans
        (Finset.sum_le_sum fun i _ ↦ hc_bound i)

/-- Quantitative $O(\sqrt{\varepsilon t})$ global $L^1(\mathbb{R})$ error bound between
`diagAdvectionViscousApprox` and `diagAdvectionFlow` in terms of
`MeasureTheory.distributionalTV u₀`. -/
theorem eLpNorm_diagAdvectionViscousApprox_sub_flow_le_of_distributionalTV {n : ℕ}
    (lam : Fin n → ℝ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : Integrable u₀ volume) :
    eLpNorm (fun x ↦ diagAdvectionViscousApprox lam ε u₀ t x - diagAdvectionFlow lam t u₀ x) 1
        volume ≤
      (n : ℝ≥0∞) * MeasureTheory.distributionalTV u₀ *
        ENNReal.ofReal ((∫ z : ℝ, |z| * TauCeti.heatKernel 1 z) * Real.sqrt (ε * t)) :=
  (eLpNorm_diagAdvectionViscousApprox_sub_flow_le lam hε ht hu₀).trans
    (mul_le_mul_left (distributionalTV_sum_diagAdvectionCoord_le u₀) _)

/-- Classical parabolic viscosity-solution property of `diagAdvectionViscousApprox` for every
viscosity parameter $\varepsilon > 0$ and every integrable initial profile
$u_0 \in L^1(\mathbb{R}; \mathbb{R}^n)$. -/
theorem isViscousConservationSolutionOn_diagAdvectionViscousApprox {n : ℕ}
    (lam : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) {u₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₀ : Integrable u₀ volume) :
    MeasureTheory.IsViscousConservationSolutionOn (diagAdvectionFlux lam) ε u₀
      (diagAdvectionViscousApprox lam ε u₀) := by
  refine ⟨hε, contDiffOn_diagAdvectionViscousApprox lam hε hu₀,
    (diagAdvectionViscousApprox_zero_right lam ε u₀).eventuallyEq, fun K _ ↦ ?_,
    fun t ht x ↦ pde_diagAdvectionViscousApprox lam hε hu₀ ht x⟩
  have hg : ∀ i : Fin n, Integrable (fun y ↦ u₀ y i) volume := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu₀
  have hsum : Tendsto (fun t ↦ ∑ i : Fin n,
      eLpNorm (fun x ↦
        (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x + (-lam i) * t) - u₀ x i) 1 volume)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_finset_sum_zero_ennreal Finset.univ _ fun i _ ↦
      tendsto_eLpNorm_heatKernel_convolution_shift_sub (hg i) hε (-lam i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  have hsplit : (fun x ↦ diagAdvectionViscousApprox lam ε u₀ t x - u₀ x) =
      fun x ↦ ∑ i : Fin n,
        ((TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x + (-lam i) * t) - u₀ x i) •
          EuclideanSpace.single i (1 : ℝ) := by
    ext x j
    simp [diagAdvectionViscousApprox_apply_of_pos lam hε ht, Pi.single_apply, sub_eq_add_neg]
  have hasm : ∀ i : Fin n, AEStronglyMeasurable
      (fun x ↦ (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x + (-lam i) * t) - u₀ x i)
      volume := fun i ↦ by
    have hconv := (integrable_heatKernel_convolution (mul_pos hε ht) (hg i)).aestronglyMeasurable
    have hq := (measurePreserving_add_right volume ((-lam i) * t)).quasiMeasurePreserving
    exact (hconv.comp_quasiMeasurePreserving hq).sub (hg i).aestronglyMeasurable
  rw [hsplit]
  refine (eLpNorm_sum_le_one Finset.univ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ eLpNorm_smul_single_one i (hasm i)

/-- Strong global $L^1(\mathbb{R})$ vanishing-viscosity convergence of
`diagAdvectionViscousApprox` to `diagAdvectionFlow` as $\varepsilon \to 0^+$ for every
integrable initial profile $u_0 \in L^1(\mathbb{R}; \mathbb{R}^n)$ and every $t \ge 0$. -/
theorem tendsto_eLpNorm_diagAdvectionViscousApprox_sub_flow_univ {n : ℕ}
    (lam : Fin n → ℝ) {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : Integrable u₀ volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ diagAdvectionViscousApprox lam ε u₀ t x -
      diagAdvectionFlow lam t u₀ x) 1 volume) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp
  · have hg : ∀ i : Fin n, Integrable (fun y ↦ u₀ y i) volume := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu₀
    have hmul : Tendsto (fun ε : ℝ ↦ ε * t) (𝓝[>] 0) (𝓝[>] 0) := by
      simpa [mul_comm] using tendsto_mul_nhdsWithin_Ioi ht'
    have hsum : Tendsto (fun ε ↦ ∑ i : Fin n,
        eLpNorm (fun w ↦ (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) w - u₀ w i) 1 volume)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_finset_sum_zero_ennreal Finset.univ _ fun i _ ↦
        (tendsto_eLpNorm_heatKernel_convolution_sub (hg i)).comp hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsplit : (fun x ↦ diagAdvectionViscousApprox lam ε u₀ t x -
        diagAdvectionFlow lam t u₀ x) =
        fun x ↦ ∑ i : Fin n,
          ((TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x - lam i * t) -
            u₀ (x - lam i * t) i) • EuclideanSpace.single i (1 : ℝ) := by
      ext x j
      simp [diagAdvectionViscousApprox_apply_of_pos lam hε ht', Pi.single_apply]
    have hcoord_eq : ∀ i : Fin n,
        eLpNorm (fun x ↦
          ((TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) (x - lam i * t) -
            u₀ (x - lam i * t) i) • EuclideanSpace.single i (1 : ℝ)) 1 volume =
          eLpNorm (fun w ↦ (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) w - u₀ w i)
            1 volume := fun i ↦ by
      let f : ℝ → ℝ := fun w ↦ (TauCeti.heatKernel (ε * t) ⋆ (fun y ↦ u₀ y i)) w - u₀ w i
      have hasm : AEStronglyMeasurable f volume :=
        ((integrable_heatKernel_convolution (mul_pos hε ht') (hg i)).sub
          (hg i)).aestronglyMeasurable
      exact (eLpNorm_smul_single_one i (f := f ∘ (· - lam i * t))
        (hasm.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume (lam i * t)).quasiMeasurePreserving)).trans
        (eLpNorm_comp_measurePreserving hasm (measurePreserving_sub_right volume (lam i * t)))
    rw [hsplit]
    exact (eLpNorm_sum_le_one Finset.univ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ hcoord_eq i)

/-- Strong $L^1_{\mathrm{loc}}(\mathbb{R})$ vanishing-viscosity convergence of
`diagAdvectionViscousApprox` to `diagAdvectionFlow` as $\varepsilon \to 0^+$ for every
integrable initial profile $u_0 \in L^1(\mathbb{R}; \mathbb{R}^n)$, every $t \ge 0$, and every
$K \subseteq \mathbb{R}$. -/
theorem tendsto_eLpNorm_diagAdvectionViscousApprox_sub_flow {n : ℕ} (lam : Fin n → ℝ)
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : Integrable u₀ volume) {t : ℝ} (ht : 0 ≤ t)
    (K : Set ℝ) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ diagAdvectionViscousApprox lam ε u₀ t x -
      diagAdvectionFlow lam t u₀ x) 1 (volume.restrict K)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_diagAdvectionViscousApprox_sub_flow_univ lam hu₀ ht)
    (Eventually.of_forall fun _ ↦ bot_le)
    (Eventually.of_forall fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)

end QuantitativeAndConvergence

/-! ### Section 5: Non-Vacuity Examples -/

section Examples

example {ε : ℝ} (hε : 0 < ε) :
    let lam : Fin 2 → ℝ := ![-1, 2]
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
      TauCeti.heatKernel (1 : ℝ) x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        TauCeti.heatKernel (1 : ℝ) (x - 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    MeasureTheory.IsViscousConservationSolutionOn (diagAdvectionFlux lam) ε u₀
      (diagAdvectionViscousApprox lam ε u₀) := by
  intro lam u₀
  have hu₀ : Integrable u₀ volume :=
    ((TauCeti.integrable_heatKernel (E := ℝ) one_pos).smul_const _).add
      (((TauCeti.integrable_heatKernel (E := ℝ) one_pos).comp_sub_right 1).smul_const _)
  exact isViscousConservationSolutionOn_diagAdvectionViscousApprox lam hε hu₀

example {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    let lam : Fin 2 → ℝ := ![-1, 2]
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
      TauCeti.heatKernel (1 : ℝ) x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    diagAdvectionViscousApprox lam ε u₀ t 0 ≠ 0 := by
  intro lam u₀ h0
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v (0 : Fin 2)) h0
  rw [diagAdvectionViscousApprox_apply_of_pos lam hε ht u₀ 0 0] at hc
  have hfun : (fun y : ℝ ↦ u₀ y (0 : Fin 2)) = (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ) := by
    ext y
    simp [u₀]
  rw [hfun, TauCeti.heatKernel_convolution_heatKernel (E := ℝ) (mul_pos hε ht) one_pos] at hc
  simp only [PiLp.zero_apply] at hc
  exact (TauCeti.heatKernel_pos (E := ℝ) (add_pos (mul_pos hε ht) one_pos) _).ne' hc

example {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    let lam : Fin 2 → ℝ := ![-1, 2]
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
      TauCeti.heatKernel (1 : ℝ) x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    eLpNorm (fun x ↦ diagAdvectionViscousApprox lam ε u₀ t x - diagAdvectionFlow lam t u₀ x) 1
        volume ≤
      (2 : ℝ≥0∞) * MeasureTheory.distributionalTV u₀ *
        ENNReal.ofReal ((∫ z : ℝ, |z| * TauCeti.heatKernel 1 z) * Real.sqrt (ε * t)) := by
  intro lam u₀
  have hu₀ : Integrable u₀ volume :=
    (TauCeti.integrable_heatKernel (E := ℝ) one_pos).smul_const _
  simpa using eLpNorm_diagAdvectionViscousApprox_sub_flow_le_of_distributionalTV lam hε ht hu₀

example (t : ℝ) (ht : 0 ≤ t) (K : Set ℝ) :
    let lam : Fin 2 → ℝ := ![-1, 2]
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
      TauCeti.heatKernel (1 : ℝ) x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ diagAdvectionViscousApprox lam ε u₀ t x -
      diagAdvectionFlow lam t u₀ x) 1 (volume.restrict K)) (𝓝[>] 0) (𝓝 0) := by
  intro lam u₀
  have hu₀ : Integrable u₀ volume :=
    (TauCeti.integrable_heatKernel (E := ℝ) one_pos).smul_const _
  exact tendsto_eLpNorm_diagAdvectionViscousApprox_sub_flow lam hu₀ ht K

end Examples

end PaperLib.Analysis.PDE
