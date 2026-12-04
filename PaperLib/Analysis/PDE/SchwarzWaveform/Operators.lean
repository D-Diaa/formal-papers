/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Advection–Diffusion–Reaction Operators, SWR Subdomains, and 1D Sobolev/Robin Traces

Core operator and trace infrastructure for Schwarz waveform relaxation (SWR) on
advection–diffusion–reaction (ADR) equations:

1. **Pointwise ADR and Robin transmission operators**: `adr1DOp`, `adrEv1DOp`, `adrEvOp`,
   `robinTraceOp`, and `ghRobinTraceOp`, together with the constant-parameter equivalence
   `adr1DOp_eq_adrEv1DOp`, the normalized special case `ghRobinTraceOp_half_zero`, and the `d = 1`
   identification `adrEvOp_finOne`.
2. **SWR subdomains and domain-generic 1D `H²(Ω)`/`H³(Ω)` operators**: `swrPosDomain`,
   `swrNegDomain`, `swrOverlap`, and domain-generic `h2ToH1DomL`, `h2ValueDomL`,
   `h2FirstDerivDomL`, `h2SecondDerivDomL`, `h2DerivToW1pDomL`, and `h3ToH2DomL`, with norm
   bounds and exact `Wkp.restrictL` commutation.
3. **Canonical 1D Sobolev and Robin trace CLMs**: `intervalEval1DL`, `leftTrace1DL`,
   `rightTrace1DL`, `pointEval1DL`, and `ghRobinTrace1DL`, with overlap consistency and exact
   restriction coherence under `Wkp.restrictL` from `⊤` to `swrPosDomain ε`/`swrNegDomain ε`
   (including matching interior traces when `0 < ε`).

## Main declarations

* `SchwarzWaveform.adr1DOp`, `SchwarzWaveform.adrEv1DOp`, `SchwarzWaveform.adrEvOp`,
  `SchwarzWaveform.robinTraceOp`, `SchwarzWaveform.ghRobinTraceOp`,
  `SchwarzWaveform.adr1DOp_eq_adrEv1DOp`, `SchwarzWaveform.ghRobinTraceOp_half_zero`,
  `SchwarzWaveform.adrEvOp_finOne`.
* `SchwarzWaveform.swrPosDomain`, `SchwarzWaveform.swrNegDomain`, `SchwarzWaveform.swrOverlap`,
  `SchwarzWaveform.h2ToH1DomL`, `SchwarzWaveform.h2ValueDomL`, `SchwarzWaveform.h2FirstDerivDomL`,
  `SchwarzWaveform.h2SecondDerivDomL`, `SchwarzWaveform.h2DerivToW1pDomL`,
  `SchwarzWaveform.h3ToH2DomL`.
* `SchwarzWaveform.intervalEval1DL`, `SchwarzWaveform.leftTrace1DL`,
  `SchwarzWaveform.rightTrace1DL`, `SchwarzWaveform.pointEval1DL`,
  `SchwarzWaveform.ghRobinTrace1DL`, `SchwarzWaveform.ghRobinTrace1DL_swrPosDomain_eq_swrNegDomain`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace SchwarzWaveform

/-! ### Private elementary helpers -/

section Helpers

private lemma deriv_comp_const_add_zero (f : ℝ → ℝ) (z : ℝ) :
    deriv (fun s : ℝ ↦ f (z + s)) 0 = deriv f z := by
  have h := congrFun (iteratedDeriv_comp_const_add (n := 1) (f := f) z) 0
  simpa only [iteratedDeriv_one, add_zero] using h

private lemma iteratedDeriv_two_comp_const_add_zero (f : ℝ → ℝ) (z : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ f (z + s)) 0 = iteratedDeriv 2 f z := by
  have h := congrFun (iteratedDeriv_comp_const_add (n := 2) (f := f) z) 0
  simpa only [add_zero] using h

end Helpers

/-! ### Section 1: Pointwise ADR and Robin transmission operators -/

section PointwiseOperators

/-- One-dimensional divergence-sign advection–diffusion–reaction operator
`(L^{div}_{1D}(ν, a, r) u)(x, t) = ∂_t u + a ∂_x u - ν ∂_{xx} u + r u`. -/
def adr1DOp (ν a r : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + a * deriv (fun y ↦ u y t) x -
    ν * iteratedDeriv 2 (fun y ↦ u y t) x + r * u x t

theorem adr1DOp_def (ν a r : ℝ) (u : ℝ → ℝ → ℝ) :
    adr1DOp ν a r u = fun x t ↦
      deriv (fun s ↦ u x s) t + a * deriv (fun y ↦ u y t) x -
        ν * iteratedDeriv 2 (fun y ↦ u y t) x + r * u x t := by
  rfl

@[simp, grind =] theorem adr1DOp_apply (ν a r : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    adr1DOp ν a r u x t =
      deriv (fun s ↦ u x s) t + a * deriv (fun y ↦ u y t) x -
        ν * iteratedDeriv 2 (fun y ↦ u y t) x + r * u x t := by
  rfl

/-- One-dimensional evolution-form ADR operator with space-dependent coefficients:
`(L^{ev}_{1D}(ν, a, r) u)(x, t) = ∂_t u - ν(x) ∂_{xx} u - a(x) ∂_x u - r(x) u`. -/
def adrEv1DOp (ν a r : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - ν x * iteratedDeriv 2 (fun y ↦ u y t) x -
    a x * deriv (fun y ↦ u y t) x - r x * u x t

theorem adrEv1DOp_def (ν a r : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    adrEv1DOp ν a r u = fun x t ↦
      deriv (fun s ↦ u x s) t - ν x * iteratedDeriv 2 (fun y ↦ u y t) x -
        a x * deriv (fun y ↦ u y t) x - r x * u x t := by
  rfl

@[simp, grind =] theorem adrEv1DOp_apply (ν a r : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    adrEv1DOp ν a r u x t =
      deriv (fun s ↦ u x s) t - ν x * iteratedDeriv 2 (fun y ↦ u y t) x -
        a x * deriv (fun y ↦ u y t) x - r x * u x t := by
  rfl

/-- Multi-dimensional evolution-form ADR operator on `ℝ^d`:
`∂_t u - ν(x) ∑_i ∂_{x_i}^2 u - ∑_i a_i(x) ∂_{x_i} u - r(x) u`. -/
def adrEvOp {d : ℕ} (ν r : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t -
    ν x * ∑ i : Fin d,
      iteratedDeriv 2 (fun s : ℝ ↦ u (x + s • EuclideanSpace.single i (1 : ℝ)) t) 0 -
    ∑ i : Fin d, a x i * deriv (fun s : ℝ ↦ u (x + s • EuclideanSpace.single i (1 : ℝ)) t) 0 -
    r x * u x t

theorem adrEvOp_def {d : ℕ} (ν r : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    adrEvOp ν r a u = fun x t ↦
      deriv (fun s ↦ u x s) t -
        ν x * ∑ i : Fin d,
          iteratedDeriv 2 (fun s : ℝ ↦ u (x + s • EuclideanSpace.single i (1 : ℝ)) t) 0 -
        ∑ i : Fin d, a x i * deriv (fun s : ℝ ↦ u (x + s • EuclideanSpace.single i (1 : ℝ)) t) 0 -
        r x * u x t := by
  rfl

@[simp, grind =] theorem adrEvOp_apply {d : ℕ} (ν r : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    adrEvOp ν r a u x t =
      deriv (fun s ↦ u x s) t -
        ν x * ∑ i : Fin d,
          iteratedDeriv 2 (fun s : ℝ ↦ u (x + s • EuclideanSpace.single i (1 : ℝ)) t) 0 -
        ∑ i : Fin d, a x i * deriv (fun s : ℝ ↦ u (x + s • EuclideanSpace.single i (1 : ℝ)) t) 0 -
        r x * u x t := by
  rfl

/-- Standard 1D Robin trace operator `R_{λ, s} u(x, t) = s ∂_x u(x, t) + λ u(x, t)`. -/
def robinTraceOp (lam s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  s * deriv (fun y ↦ u y t) x + lam * u x t

theorem robinTraceOp_def (lam s : ℝ) (u : ℝ → ℝ → ℝ) :
    robinTraceOp lam s u = fun x t ↦ s * deriv (fun y ↦ u y t) x + lam * u x t := by
  rfl

@[simp, grind =] theorem robinTraceOp_apply (lam s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    robinTraceOp lam s u x t = s * deriv (fun y ↦ u y t) x + lam * u x t := by
  rfl

/-- Gander–Halpern flux-normalized Robin trace operator
`R̃_{ν, a, λ, s} u(x, t) = s (2 ν ∂_x u(x, t) - a u(x, t)) + λ u(x, t)`. -/
def ghRobinTraceOp (ν a lam s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  s * (2 * ν * deriv (fun y ↦ u y t) x - a * u x t) + lam * u x t

theorem ghRobinTraceOp_def (ν a lam s : ℝ) (u : ℝ → ℝ → ℝ) :
    ghRobinTraceOp ν a lam s u = fun x t ↦
      s * (2 * ν * deriv (fun y ↦ u y t) x - a * u x t) + lam * u x t := by
  rfl

@[simp, grind =] theorem ghRobinTraceOp_apply (ν a lam s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    ghRobinTraceOp ν a lam s u x t =
      s * (2 * ν * deriv (fun y ↦ u y t) x - a * u x t) + lam * u x t := by
  rfl

/-- Constant-coefficient equivalence between divergence-sign and evolution-form 1D ADR operators. -/
theorem adr1DOp_eq_adrEv1DOp (ν a r : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    adr1DOp ν a r u x t = adrEv1DOp (fun _ ↦ ν) (fun _ ↦ -a) (fun _ ↦ -r) u x t := by
  simp only [adr1DOp_apply, adrEv1DOp_apply]; ring

/-- At `ν = 1 / 2` and `a = 0`, the Gander–Halpern Robin trace reduces to `robinTraceOp`. -/
theorem ghRobinTraceOp_half_zero (lam s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    ghRobinTraceOp (1 / 2) 0 lam s u x t = robinTraceOp lam s u x t := by
  simp only [ghRobinTraceOp_apply, robinTraceOp_apply]; ring

/-- In dimension `d = 1`, `adrEvOp` reduces to `adrEv1DOp` along the coordinate projection
`x ↦ x 0`. -/
theorem adrEvOp_finOne (ν a r : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    adrEvOp (fun y ↦ ν (y 0)) (fun y ↦ r (y 0))
        (fun y ↦ a (y 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (fun y s ↦ u (y 0) s) x t =
      adrEv1DOp ν a r u (x 0) t := by
  simp only [adrEvOp_apply, adrEv1DOp_apply, Fin.sum_univ_one]
  have hshift : (fun s : ℝ ↦ u ((x + s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) t) =
      fun s : ℝ ↦ u (x 0 + s) t := by
    ext s
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      mul_one]
  have ha0 : (a (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = a (x 0) := by
    simp [PiLp.smul_apply]
  rw [hshift, ha0, deriv_comp_const_add_zero (fun y ↦ u y t) (x 0),
    iteratedDeriv_two_comp_const_add_zero (fun y ↦ u y t) (x 0)]

end PointwiseOperators

/-! ### Section 2: 1D SWR subdomains and domain-generic `H²`/`H³` operators -/

section SubdomainsAndOperators

/-- Right SWR subdomain `Ω_ε^+ = (-ε / 2, ∞)`. -/
@[expose] def swrPosDomain (ε : ℝ) : Opens ℝ := ⟨Set.Ioi (-ε / 2), isOpen_Ioi⟩

/-- Left SWR subdomain `Ω_ε^- = (-∞, ε / 2)`. -/
@[expose] def swrNegDomain (ε : ℝ) : Opens ℝ := ⟨Set.Iio (ε / 2), isOpen_Iio⟩

/-- Two-subdomain overlap strip `(-ε / 2, ε / 2)`. -/
@[expose] def swrOverlap (ε : ℝ) : Set ℝ := Set.Ioo (-ε / 2) (ε / 2)

theorem swrPosDomain_def (ε : ℝ) : swrPosDomain ε = ⟨Set.Ioi (-ε / 2), isOpen_Ioi⟩ := by rfl

theorem swrNegDomain_def (ε : ℝ) : swrNegDomain ε = ⟨Set.Iio (ε / 2), isOpen_Iio⟩ := by rfl

theorem swrOverlap_def (ε : ℝ) : swrOverlap ε = Set.Ioo (-ε / 2) (ε / 2) := by rfl

@[simp, grind =] theorem mem_swrPosDomain_iff (ε x : ℝ) :
    x ∈ swrPosDomain ε ↔ -ε / 2 < x :=
  Iff.rfl

@[simp, grind =] theorem mem_swrNegDomain_iff (ε x : ℝ) :
    x ∈ swrNegDomain ε ↔ x < ε / 2 :=
  Iff.rfl

@[simp, grind =] theorem mem_swrOverlap_iff (ε x : ℝ) :
    x ∈ swrOverlap ε ↔ -ε / 2 < x ∧ x < ε / 2 :=
  Iff.rfl

@[simp, grind =] theorem swrPosDomain_inter_swrNegDomain (ε : ℝ) :
    (swrPosDomain ε : Set ℝ) ∩ (swrNegDomain ε : Set ℝ) = swrOverlap ε := by
  ext x; simp [swrPosDomain_def, swrNegDomain_def]

@[simp, grind =] theorem swrPosDomain_inf_swrNegDomain (ε : ℝ) :
    swrPosDomain ε ⊓ swrNegDomain ε = ⟨swrOverlap ε, isOpen_Ioo⟩ :=
  Opens.ext (swrPosDomain_inter_swrNegDomain ε)

@[simp, grind =] theorem swrPosDomain_union_swrNegDomain {ε : ℝ} (hε : 0 < ε) :
    (swrPosDomain ε : Set ℝ) ∪ (swrNegDomain ε : Set ℝ) = Set.univ := by
  ext x
  simp only [mem_union, SetLike.mem_coe, mem_swrPosDomain_iff, mem_swrNegDomain_iff, mem_univ,
    iff_true]
  rcases lt_or_ge (-ε / 2) x with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

@[simp, grind =] theorem swrPosDomain_sup_swrNegDomain {ε : ℝ} (hε : 0 < ε) :
    swrPosDomain ε ⊔ swrNegDomain ε = ⊤ := by
  ext x
  simp only [Opens.coe_sup, SetLike.mem_coe, Opens.coe_top, mem_univ, iff_true, mem_union,
    mem_swrPosDomain_iff, mem_swrNegDomain_iff]
  rcases lt_or_ge (-ε / 2) x with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem swrOverlap_eq_empty_of_le {ε : ℝ} (hε : ε ≤ 0) : swrOverlap ε = ∅ := by
  rw [swrOverlap_def, Ioo_eq_empty_of_le (by linarith)]

section DomainSobolevOps

variable (Ω : Opens ℝ)

private lemma norm_apply_one_le : ‖ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  rw [one_mul, ContinuousLinearMap.apply_apply]
  simpa using A.le_opNorm (1 : ℝ)

/-- Forgetful continuous linear projection `H²(Ω) →L[ℝ] H¹(Ω)` on an open set `Ω ⊆ ℝ`. -/
def h2ToH1DomL : Wkp (volume : Measure ℝ) Ω 2 2 →L[ℝ] W1p (volume : Measure ℝ) Ω 2 :=
  Wkp.firstOrderL 1

theorem h2ToH1DomL_def :
    h2ToH1DomL Ω = Wkp.firstOrderL (mu := (volume : Measure ℝ)) (Omega := Ω) (p := 2) 1 := by
  rfl

@[grind =] theorem h2ToH1DomL_eq_lowerOrder (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    h2ToH1DomL Ω u = Wkp.lowerOrder 1 u := by
  rw [h2ToH1DomL_def, Wkp.firstOrderL_apply, Wkp.firstOrder_one]

/-- Norm contraction `‖h2ToH1DomL Ω u‖ ≤ ‖u‖`. -/
theorem norm_h2ToH1DomL_le (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ‖h2ToH1DomL Ω u‖ ≤ ‖u‖ := by
  rw [h2ToH1DomL_eq_lowerOrder]; exact Wkp.norm_lowerOrder_le 1 u

/-- Canonical value projection `H²(Ω) →L[ℝ] L²(Ω)` on an open set `Ω ⊆ ℝ`. -/
def h2ValueDomL :
    Wkp (volume : Measure ℝ) Ω 2 2 →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).restrict Ω) :=
  W1p.valueL.comp (h2ToH1DomL Ω)

theorem h2ValueDomL_def : h2ValueDomL Ω = W1p.valueL.comp (h2ToH1DomL Ω) := by rfl

@[grind =] theorem h2ValueDomL_apply (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    h2ValueDomL Ω u = Wkp.value 2 u := by
  rw [h2ValueDomL_def, comp_apply, W1p.valueL_apply, h2ToH1DomL_eq_lowerOrder,
    Wkp.value_lowerOrder_one]

/-- Norm contraction `‖h2ValueDomL Ω u‖ ≤ ‖u‖`. -/
theorem norm_h2ValueDomL_le (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ‖h2ValueDomL Ω u‖ ≤ ‖u‖ := by
  rw [h2ValueDomL_apply]; exact Wkp.norm_value_le 2 u

/-- Canonical first weak-derivative projection `H²(Ω) →L[ℝ] L²(Ω)` on an open set `Ω ⊆ ℝ`. -/
def h2FirstDerivDomL :
    Wkp (volume : Measure ℝ) Ω 2 2 →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).restrict Ω) :=
  W1p.gradientL.comp (h2ToH1DomL Ω)

theorem h2FirstDerivDomL_def : h2FirstDerivDomL Ω = W1p.gradientL.comp (h2ToH1DomL Ω) := by
  rfl

@[grind =] theorem h2FirstDerivDomL_apply (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    h2FirstDerivDomL Ω u = W1p.gradient (h2ToH1DomL Ω u) := by
  rw [h2FirstDerivDomL_def, comp_apply, W1p.gradientL_apply]

/-- Norm contraction `‖h2FirstDerivDomL Ω u‖ ≤ ‖u‖`. -/
theorem norm_h2FirstDerivDomL_le (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ‖h2FirstDerivDomL Ω u‖ ≤ ‖u‖ := by
  rw [h2FirstDerivDomL_apply]
  exact (W1p.norm_gradient_le _).trans (norm_h2ToH1DomL_le Ω u)

/-- Canonical second weak-derivative projection `H²(Ω) →L[ℝ] L²(Ω)` on an open set `Ω ⊆ ℝ`. -/
def h2SecondDerivDomL :
    Wkp (volume : Measure ℝ) Ω 2 2 →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).restrict Ω) :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 ((volume : Measure ℝ).restrict Ω)).comp
    (Wkp.iteratedGradientL 1)

theorem h2SecondDerivDomL_def :
    h2SecondDerivDomL Ω =
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 ((volume : Measure ℝ).restrict Ω)).comp
        (Wkp.iteratedGradientL 1) := by
  rfl

theorem h2SecondDerivDomL_ae (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    (h2SecondDerivDomL Ω u : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict Ω]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 := by
  rw [h2SecondDerivDomL_def, comp_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
    (μ := (volume : Measure ℝ).restrict Ω) (p := 2) (Wkp.iteratedGradient 1 u)] with x hx
  exact hx

theorem norm_h2SecondDerivDomL_le (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ‖h2SecondDerivDomL Ω u‖ ≤ ‖u‖ := by
  have hcomp : ‖(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
      ((volume : Measure ℝ).restrict Ω)‖ ≤ 1 :=
    (norm_compLpL_le (p := 2) (μ := (volume : Measure ℝ).restrict Ω)
      (L := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).trans norm_apply_one_le
  have h1 : ‖h2SecondDerivDomL Ω u‖ ≤ ‖Wkp.iteratedGradient 1 u‖ := by
    rw [h2SecondDerivDomL_def, comp_apply, Wkp.iteratedGradientL_apply]
    exact (le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hcomp).trans le_rfl)
  exact h1.trans (Wkp.norm_iteratedGradient_le 1 u)

private def h2DerivToW1pFun (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    W1p (volume : Measure ℝ) Ω 2 :=
  let g := W1p.gradient (h2ToH1DomL Ω u)
  let h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
    ((volume : Measure ℝ).restrict Ω) (Wkp.iteratedGradient 1 u)
  W1p.mk g h <| by
    have hH := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [Wkp.iteratedGradient_zero, ← h2ToH1DomL_eq_lowerOrder Ω u] at hH
    refine hH.congr_ae_deriv ?_
    filter_upwards [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
      (μ := (volume : Measure ℝ).restrict Ω) (p := 2) (Wkp.iteratedGradient 1 u)] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hx, ContinuousLinearMap.apply_apply, innerSL_apply_apply, real_inner_eq_re_inner,
      RCLike.re_to_real]
    have hv : Wkp.iteratedGradient 1 u x v = v * Wkp.iteratedGradient 1 u x 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 1 u x) v (1 : ℝ)
    rw [hv]
    simp

private theorem value_h2DerivToW1pFun (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    W1p.value (h2DerivToW1pFun Ω u) = h2FirstDerivDomL Ω u := by
  rw [h2FirstDerivDomL_apply]
  exact W1p.value_mk _ _ _

private theorem gradient_h2DerivToW1pFun (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    W1p.gradient (h2DerivToW1pFun Ω u) = h2SecondDerivDomL Ω u := by
  rw [h2SecondDerivDomL_def, comp_apply, Wkp.iteratedGradientL_apply]
  exact W1p.gradient_mk _ _ _

/-- Continuous linear map sending `u ∈ H²(Ω)` to its weak derivative `u' ∈ H¹(Ω)`. -/
def h2DerivToW1pDomL : Wkp (volume : Measure ℝ) Ω 2 2 →L[ℝ] W1p (volume : Measure ℝ) Ω 2 :=
  LinearMap.mkContinuous
    { toFun := h2DerivToW1pFun Ω
      map_add' := fun u v ↦ by
        apply W1p.ext_value
        rw [value_h2DerivToW1pFun Ω (u + v), h2FirstDerivDomL_apply, map_add, W1p.gradient_add]
        conv_rhs =>
          rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply,
            value_h2DerivToW1pFun Ω u, value_h2DerivToW1pFun Ω v, h2FirstDerivDomL_apply,
            h2FirstDerivDomL_apply]
      map_smul' := fun c u ↦ by
        apply W1p.ext_value
        rw [RingHom.id_apply, value_h2DerivToW1pFun Ω (c • u), h2FirstDerivDomL_apply,
          map_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
        conv_rhs =>
          rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, value_h2DerivToW1pFun Ω u,
            h2FirstDerivDomL_apply] }
    1 fun u ↦ by
      have hcomp : ‖(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
          ((volume : Measure ℝ).restrict Ω)‖ ≤ 1 :=
        (norm_compLpL_le (p := 2) (μ := (volume : Measure ℝ).restrict Ω)
          (L := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).trans norm_apply_one_le
      have hval : ‖W1p.value (h2DerivToW1pFun Ω u)‖ ≤ ‖Wkp.lowerOrder 1 u‖ := by
        rw [value_h2DerivToW1pFun, h2FirstDerivDomL_apply, h2ToH1DomL_eq_lowerOrder]
        exact W1p.norm_gradient_le _
      have hgrad : ‖W1p.gradient (h2DerivToW1pFun Ω u)‖ ≤ ‖Wkp.iteratedGradient 1 u‖ := by
        rw [gradient_h2DerivToW1pFun, h2SecondDerivDomL_def, comp_apply,
          Wkp.iteratedGradientL_apply]
        exact (le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hcomp).trans le_rfl)
      have hsq : ‖h2DerivToW1pFun Ω u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
          Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 u]
        gcongr
      rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem value_h2DerivToW1pDomL (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    W1p.value (h2DerivToW1pDomL Ω u) = h2FirstDerivDomL Ω u :=
  value_h2DerivToW1pFun Ω u

theorem gradient_h2DerivToW1pDomL (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    W1p.gradient (h2DerivToW1pDomL Ω u) = h2SecondDerivDomL Ω u :=
  gradient_h2DerivToW1pFun Ω u

theorem h2DerivToW1pDomL_def (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    W1p.value (h2DerivToW1pDomL Ω u) = h2FirstDerivDomL Ω u ∧
      W1p.gradient (h2DerivToW1pDomL Ω u) = h2SecondDerivDomL Ω u :=
  ⟨value_h2DerivToW1pDomL Ω u, gradient_h2DerivToW1pDomL Ω u⟩

theorem norm_h2DerivToW1pDomL_le (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ‖h2DerivToW1pDomL Ω u‖ ≤ ‖u‖ :=
  (h2DerivToW1pDomL Ω).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) u |>.trans_eq (one_mul _)

/-- Forgetful continuous linear projection `H³(Ω) →L[ℝ] H²(Ω)` on an open set `Ω ⊆ ℝ`. -/
def h3ToH2DomL : Wkp (volume : Measure ℝ) Ω 2 3 →L[ℝ] Wkp (volume : Measure ℝ) Ω 2 2 :=
  Wkp.lowerOrderL 2

theorem h3ToH2DomL_def :
    h3ToH2DomL Ω = Wkp.lowerOrderL (mu := (volume : Measure ℝ)) (Omega := Ω) (p := 2) 2 := by
  rfl

theorem h3ToH2DomL_apply (u : Wkp (volume : Measure ℝ) Ω 2 3) :
    h3ToH2DomL Ω u = Wkp.lowerOrder 2 u := by
  rw [h3ToH2DomL_def, Wkp.lowerOrderL_apply]

theorem norm_h3ToH2DomL_le (u : Wkp (volume : Measure ℝ) Ω 2 3) :
    ‖h3ToH2DomL Ω u‖ ≤ ‖u‖ := by
  rw [h3ToH2DomL_apply]; exact Wkp.norm_lowerOrder_le 2 u

end DomainSobolevOps

section DomainRestriction

variable {U Ω : Opens ℝ}

theorem h2ToH1DomL_restrictL (hU : U ≤ Ω) (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    h2ToH1DomL U (Wkp.restrictL hU 2 u) = W1p.restrictL hU (h2ToH1DomL Ω u) := by
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p.value_restrictL_ae hU (h2ToH1DomL Ω u),
    Wkp.value_restrictL_ae hU 2 u] with x h1 h2
  rw [← W1p.valueL_apply, ← comp_apply, ← h2ValueDomL_def, h2ValueDomL_apply, h2,
    ← h2ValueDomL_apply Ω u, h2ValueDomL_def, comp_apply, W1p.valueL_apply, h1]

theorem h2DerivToW1pDomL_restrictL (hU : U ≤ Ω) (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    h2DerivToW1pDomL U (Wkp.restrictL hU 2 u) = W1p.restrictL hU (h2DerivToW1pDomL Ω u) := by
  apply W1p.ext_value
  apply Lp.ext
  rw [value_h2DerivToW1pDomL, h2FirstDerivDomL_apply, h2ToH1DomL_restrictL]
  filter_upwards [W1p.gradient_restrictL_ae hU (h2ToH1DomL Ω u),
    W1p.value_restrictL_ae hU (h2DerivToW1pDomL Ω u)] with x h1 h2
  rw [h1, h2, value_h2DerivToW1pDomL, h2FirstDerivDomL_apply]

theorem h3ToH2DomL_restrictL (hU : U ≤ Ω) (u : Wkp (volume : Measure ℝ) Ω 2 3) :
    h3ToH2DomL U (Wkp.restrictL hU 3 u) = Wkp.restrictL hU 2 (h3ToH2DomL Ω u) := by
  rw [h3ToH2DomL_apply, h3ToH2DomL_apply, Wkp.lowerOrder_restrictL]

end DomainRestriction

end SubdomainsAndOperators

/-! ### Section 3: Canonical 1D Sobolev and Robin trace CLMs -/

section Traces

/-- Continuous point-evaluation CLM on `W^{1,2}(Ω)` at `x ∈ [a, b]` via the canonical continuous
representative on `(a, b) ⊆ Ω`. -/
def intervalEval1DL (a b x : ℝ) {Ω : Opens ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hsub : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω) :
    W1p (volume : Measure ℝ) Ω 2 →L[ℝ] ℝ :=
  ((ContinuousMap.evalCLM ℝ (⟨x, hx⟩ : Set.Icc a b)).comp
    (W1p.intervalRepresentativeL (p := 2) hab)).comp (W1p.restrictL hsub)

theorem intervalEval1DL_def (a b x : ℝ) {Ω : Opens ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hsub : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω) (u : W1p (volume : Measure ℝ) Ω 2) :
    intervalEval1DL a b x hab hx hsub u =
      W1p.intervalRepresentativeL hab (W1p.restrictL hsub u) ⟨x, hx⟩ := by
  rfl

/-- Agreement of `intervalEval1DL` across nested open intervals `(a₁, b₁) ⊆ (a₂, b₂) ⊆ Ω`. -/
theorem intervalEval1DL_eq_of_Ioo_subset {a₁ b₁ a₂ b₂ x : ℝ} {Ω : Opens ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hx₁ : x ∈ Set.Icc a₁ b₁) (hx₂ : x ∈ Set.Icc a₂ b₂)
    (hsub₁ : (⟨Set.Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (hsub₂ : (⟨Set.Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (hI : Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂) (u : W1p (volume : Measure ℝ) Ω 2) :
    intervalEval1DL a₁ b₁ x hab₁ hx₁ hsub₁ u = intervalEval1DL a₂ b₂ x hab₂ hx₂ hsub₂ u := by
  have hIcc : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂ := by
    rw [← closure_Ioo hab₁.ne, ← closure_Ioo hab₂.ne]
    exact closure_mono hI
  let w₂ : C(Set.Icc a₁ b₁, ℝ) :=
    ⟨fun t ↦ W1p.intervalRepresentativeL hab₂ (W1p.restrictL hsub₂ u) ⟨t.1, hIcc t.2⟩,
      (W1p.intervalRepresentativeL hab₂ (W1p.restrictL hsub₂ u)).continuous.comp
        (continuous_subtype_val.subtype_mk _)⟩
  have hae : W1p.value (W1p.restrictL hsub₁ u) =ᵐ[volume.restrict (Ioo a₁ b₁)]
      fun t ↦ w₂ (projIcc a₁ b₁ hab₁.le t) := by
    have h1 := W1p.value_restrictL_ae hsub₁ u
    have h2 := ae_restrict_of_ae_restrict_of_subset hI (W1p.value_restrictL_ae hsub₂ u)
    have h3 := ae_restrict_of_ae_restrict_of_subset hI
      (W1p.value_ae_eq_intervalRepresentativeL hab₂ (W1p.restrictL hsub₂ u))
    filter_upwards [h1, h2, h3, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht3 hm
    rw [ht1, ← ht2, ht3, projIcc_of_mem hab₁.le (Ioo_subset_Icc_self hm),
      projIcc_of_mem hab₂.le (Ioo_subset_Icc_self (hI hm))]
    rfl
  have heq := (W1p.intervalRepresentativeL_eq_iff hab₁ (W1p.restrictL hsub₁ u) w₂).2 hae
  exact congrArg (fun f : C(Set.Icc a₁ b₁, ℝ) ↦ f ⟨x, hx₁⟩) heq

/-- Agreement of `intervalEval1DL` across overlapping open intervals inside `Ω`. -/
theorem intervalEval1DL_eq_of_nonempty_inter {a₁ b₁ a₂ b₂ x : ℝ} {Ω : Opens ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hover : max a₁ a₂ < min b₁ b₂)
    (hx₁ : x ∈ Set.Icc a₁ b₁) (hx₂ : x ∈ Set.Icc a₂ b₂)
    (hsub₁ : (⟨Set.Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (hsub₂ : (⟨Set.Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (u : W1p (volume : Measure ℝ) Ω 2) :
    intervalEval1DL a₁ b₁ x hab₁ hx₁ hsub₁ u = intervalEval1DL a₂ b₂ x hab₂ hx₂ hsub₂ u := by
  have hx₀ : x ∈ Set.Icc (max a₁ a₂) (min b₁ b₂) :=
    ⟨max_le hx₁.1 hx₂.1, le_min hx₁.2 hx₂.2⟩
  have hsub₀₁ : Set.Ioo (max a₁ a₂) (min b₁ b₂) ⊆ Set.Ioo a₁ b₁ := fun _ ht ↦
    ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hsub₀₂ : Set.Ioo (max a₁ a₂) (min b₁ b₂) ⊆ Set.Ioo a₂ b₂ := fun _ ht ↦
    ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hle₀ : (⟨Set.Ioo (max a₁ a₂) (min b₁ b₂), isOpen_Ioo⟩ : Opens ℝ) ≤ Ω :=
    le_trans hsub₀₁ hsub₁
  exact (intervalEval1DL_eq_of_Ioo_subset hover hab₁ hx₀ hx₁ hle₀ hsub₁ hsub₀₁ u).symm.trans
    (intervalEval1DL_eq_of_Ioo_subset hover hab₂ hx₀ hx₂ hle₀ hsub₂ hsub₀₂ u)

@[simp] theorem intervalEval1DL_restrictL {a b x : ℝ} {U Ω : Opens ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) (hsub : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ U) (hU : U ≤ Ω)
    (u : W1p (volume : Measure ℝ) Ω 2) :
    intervalEval1DL a b x hab hx hsub (W1p.restrictL hU u) =
      intervalEval1DL a b x hab hx (hsub.trans hU) u := by
  rw [intervalEval1DL_def, intervalEval1DL_def, W1p.restrictL_restrictL]

/-- Left endpoint trace CLM on `H¹(c, ∞)`. -/
def leftTrace1DL (c : ℝ) : W1p (volume : Measure ℝ) ⟨Set.Ioi c, isOpen_Ioi⟩ 2 →L[ℝ] ℝ :=
  intervalEval1DL c (c + 1) c (by linarith) ⟨le_rfl, by linarith⟩ (fun _ ht ↦ ht.1)

theorem leftTrace1DL_def (c : ℝ) :
    leftTrace1DL c =
      intervalEval1DL c (c + 1) c (by linarith) ⟨le_rfl, by linarith⟩ (fun _ ht ↦ ht.1) := by
  rfl

theorem leftTrace1DL_eq_intervalEval1DL {c b : ℝ} (hcb : c < b)
    (hsub : (⟨Set.Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Set.Ioi c, isOpen_Ioi⟩)
    (u : W1p (volume : Measure ℝ) ⟨Set.Ioi c, isOpen_Ioi⟩ 2) :
    leftTrace1DL c u = intervalEval1DL c b c hcb ⟨le_rfl, hcb.le⟩ hsub u := by
  rw [leftTrace1DL_def]
  exact intervalEval1DL_eq_of_nonempty_inter (by linarith) hcb (by simp [hcb])
    ⟨le_rfl, by linarith⟩ ⟨le_rfl, hcb.le⟩ (fun _ ht ↦ ht.1) hsub u

/-- Right endpoint trace CLM on `H¹(-∞, c)`. -/
def rightTrace1DL (c : ℝ) : W1p (volume : Measure ℝ) ⟨Set.Iio c, isOpen_Iio⟩ 2 →L[ℝ] ℝ :=
  intervalEval1DL (c - 1) c c (by linarith) ⟨by linarith, le_rfl⟩ (fun _ ht ↦ ht.2)

theorem rightTrace1DL_def (c : ℝ) :
    rightTrace1DL c =
      intervalEval1DL (c - 1) c c (by linarith) ⟨by linarith, le_rfl⟩ (fun _ ht ↦ ht.2) := by
  rfl

theorem rightTrace1DL_eq_intervalEval1DL {a c : ℝ} (hac : a < c)
    (hsub : (⟨Set.Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Set.Iio c, isOpen_Iio⟩)
    (u : W1p (volume : Measure ℝ) ⟨Set.Iio c, isOpen_Iio⟩ 2) :
    rightTrace1DL c u = intervalEval1DL a c c hac ⟨hac.le, le_rfl⟩ hsub u := by
  rw [rightTrace1DL_def]
  exact intervalEval1DL_eq_of_nonempty_inter (by linarith) hac (by simp [hac])
    ⟨by linarith, le_rfl⟩ ⟨hac.le, le_rfl⟩ (fun _ ht ↦ ht.2) hsub u

/-- Point evaluation CLM on `H¹(ℝ)`. -/
def pointEval1DL (x : ℝ) : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] ℝ :=
  intervalEval1DL (x - 1) (x + 1) x (by linarith) ⟨by linarith, by linarith⟩ le_top

theorem pointEval1DL_def (x : ℝ) :
    pointEval1DL x =
      intervalEval1DL (x - 1) (x + 1) x (by linarith) ⟨by linarith, by linarith⟩ le_top := by
  rfl

theorem pointEval1DL_eq_intervalEval1DL {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    pointEval1DL x u = intervalEval1DL a b x hab hx le_top u := by
  have hover : max (x - 1) a < min (x + 1) b := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨by linarith, by linarith [hx.1]⟩, ⟨by linarith [hx.2], hab⟩⟩
  rw [pointEval1DL_def]
  exact intervalEval1DL_eq_of_nonempty_inter (by linarith) hab hover
    ⟨by linarith, by linarith⟩ hx le_top le_top u

/-- Left endpoint trace commutes with restriction from `ℝ` to `swrPosDomain ε`. -/
theorem leftTrace1DL_restrictL_swrPosDomain (ε : ℝ)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    leftTrace1DL (-ε / 2) (W1p.restrictL (le_top : swrPosDomain ε ≤ ⊤) u) =
      pointEval1DL (-ε / 2) u := by
  rw [leftTrace1DL_def]
  refine (intervalEval1DL_restrictL (by linarith) ⟨le_rfl, by linarith⟩
    (fun _ ht ↦ ht.1) le_top u).trans ?_
  exact (pointEval1DL_eq_intervalEval1DL (by linarith) ⟨le_rfl, by linarith⟩ u).symm

/-- Right endpoint trace commutes with restriction from `ℝ` to `swrNegDomain ε`. -/
theorem rightTrace1DL_restrictL_swrNegDomain (ε : ℝ)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    rightTrace1DL (ε / 2) (W1p.restrictL (le_top : swrNegDomain ε ≤ ⊤) u) =
      pointEval1DL (ε / 2) u := by
  rw [rightTrace1DL_def]
  refine (intervalEval1DL_restrictL (by linarith) ⟨by linarith, le_rfl⟩
    (fun _ ht ↦ ht.2) le_top u).trans ?_
  exact (pointEval1DL_eq_intervalEval1DL (by linarith) ⟨by linarith, le_rfl⟩ u).symm

/-- Matching interior traces on the overlap `(-ε / 2, ε / 2)` for `0 < ε`. -/
theorem intervalEval1DL_swrPosDomain_eq_swrNegDomain {ε x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Set.Icc (-ε / 2) (ε / 2)) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    intervalEval1DL (-ε / 2) (ε / 2) x (by linarith) hx
        (fun _ (ht : _ ∈ Set.Ioo (-ε / 2) (ε / 2)) ↦ ht.1)
        (W1p.restrictL (le_top : swrPosDomain ε ≤ ⊤) u) =
      intervalEval1DL (-ε / 2) (ε / 2) x (by linarith) hx
        (fun _ (ht : _ ∈ Set.Ioo (-ε / 2) (ε / 2)) ↦ ht.2)
        (W1p.restrictL (le_top : swrNegDomain ε ≤ ⊤) u) := by
  refine (intervalEval1DL_restrictL (by linarith) hx _ le_top u).trans ?_
  exact (intervalEval1DL_restrictL (by linarith) hx _ le_top u).symm

/-- Left boundary trace on `Ω_ε^+` matches interior evaluation on `Ω_ε^-` when `0 < ε`. -/
theorem leftTrace1DL_swrPosDomain_eq_swrNegDomain {ε : ℝ} (hε : 0 < ε)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    leftTrace1DL (-ε / 2) (W1p.restrictL (le_top : swrPosDomain ε ≤ ⊤) u) =
      intervalEval1DL (-ε / 2) (ε / 2) (-ε / 2) (by linarith) ⟨le_rfl, by linarith⟩
        (fun _ (ht : _ ∈ Set.Ioo (-ε / 2) (ε / 2)) ↦ ht.2)
        (W1p.restrictL (le_top : swrNegDomain ε ≤ ⊤) u) := by
  have hab : -ε / 2 < ε / 2 := by linarith
  have hx : (-ε / 2 : ℝ) ∈ Set.Icc (-ε / 2) (ε / 2) := ⟨le_rfl, hab.le⟩
  refine (leftTrace1DL_restrictL_swrPosDomain ε u).trans ?_
  refine (pointEval1DL_eq_intervalEval1DL hab hx u).trans ?_
  exact (intervalEval1DL_restrictL hab hx _ (le_top : swrNegDomain ε ≤ ⊤) u).symm

/-- Right boundary trace on `Ω_ε^-` matches interior evaluation on `Ω_ε^+` when `0 < ε`. -/
theorem rightTrace1DL_swrNegDomain_eq_swrPosDomain {ε : ℝ} (hε : 0 < ε)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    rightTrace1DL (ε / 2) (W1p.restrictL (le_top : swrNegDomain ε ≤ ⊤) u) =
      intervalEval1DL (-ε / 2) (ε / 2) (ε / 2) (by linarith) ⟨by linarith, le_rfl⟩
        (fun _ (ht : _ ∈ Set.Ioo (-ε / 2) (ε / 2)) ↦ ht.1)
        (W1p.restrictL (le_top : swrPosDomain ε ≤ ⊤) u) := by
  have hab : -ε / 2 < ε / 2 := by linarith
  have hx : (ε / 2 : ℝ) ∈ Set.Icc (-ε / 2) (ε / 2) := ⟨hab.le, le_rfl⟩
  refine (rightTrace1DL_restrictL_swrNegDomain ε u).trans ?_
  refine (pointEval1DL_eq_intervalEval1DL hab hx u).trans ?_
  exact (intervalEval1DL_restrictL hab hx _ (le_top : swrPosDomain ε ≤ ⊤) u).symm

/-- Gander–Halpern flux-normalized Robin trace CLM on `H²(Ω)` at `x ∈ [a₀, b₀]` for `(a₀, b₀) ⊆ Ω`.
-/
def ghRobinTrace1DL (ν a lam s a₀ b₀ x : ℝ) {Ω : Opens ℝ} (hab : a₀ < b₀)
    (hx : x ∈ Set.Icc a₀ b₀) (hsub : (⟨Set.Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω) :
    Wkp (volume : Measure ℝ) Ω 2 2 →L[ℝ] ℝ :=
  (s * (2 * ν)) • (intervalEval1DL a₀ b₀ x hab hx hsub).comp (h2DerivToW1pDomL Ω) +
    (lam - s * a) • (intervalEval1DL a₀ b₀ x hab hx hsub).comp (h2ToH1DomL Ω)

theorem ghRobinTrace1DL_def (ν a lam s a₀ b₀ x : ℝ) {Ω : Opens ℝ} (hab : a₀ < b₀)
    (hx : x ∈ Set.Icc a₀ b₀) (hsub : (⟨Set.Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω) :
    ghRobinTrace1DL ν a lam s a₀ b₀ x hab hx hsub =
      (s * (2 * ν)) • (intervalEval1DL a₀ b₀ x hab hx hsub).comp (h2DerivToW1pDomL Ω) +
        (lam - s * a) • (intervalEval1DL a₀ b₀ x hab hx hsub).comp (h2ToH1DomL Ω) := by
  rfl

theorem ghRobinTrace1DL_apply (ν a lam s a₀ b₀ x : ℝ) {Ω : Opens ℝ} (hab : a₀ < b₀)
    (hx : x ∈ Set.Icc a₀ b₀) (hsub : (⟨Set.Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ghRobinTrace1DL ν a lam s a₀ b₀ x hab hx hsub u =
      s * (2 * ν * intervalEval1DL a₀ b₀ x hab hx hsub (h2DerivToW1pDomL Ω u) -
        a * intervalEval1DL a₀ b₀ x hab hx hsub (h2ToH1DomL Ω u)) +
        lam * intervalEval1DL a₀ b₀ x hab hx hsub (h2ToH1DomL Ω u) := by
  rw [ghRobinTrace1DL_def]
  simp only [add_apply, smul_apply, comp_apply, smul_eq_mul]
  ring

theorem ghRobinTrace1DL_half_zero (lam s a₀ b₀ x : ℝ) {Ω : Opens ℝ} (hab : a₀ < b₀)
    (hx : x ∈ Set.Icc a₀ b₀) (hsub : (⟨Set.Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ghRobinTrace1DL (1 / 2) 0 lam s a₀ b₀ x hab hx hsub u =
      s * intervalEval1DL a₀ b₀ x hab hx hsub (h2DerivToW1pDomL Ω u) +
        lam * intervalEval1DL a₀ b₀ x hab hx hsub (h2ToH1DomL Ω u) := by
  rw [ghRobinTrace1DL_apply]; ring

theorem ghRobinTrace1DL_eq_of_Ioo_subset (ν a lam s : ℝ) {a₁ b₁ a₂ b₂ x : ℝ} {Ω : Opens ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hx₁ : x ∈ Set.Icc a₁ b₁) (hx₂ : x ∈ Set.Icc a₂ b₂)
    (hsub₁ : (⟨Set.Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (hsub₂ : (⟨Set.Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (hI : Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂) (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ghRobinTrace1DL ν a lam s a₁ b₁ x hab₁ hx₁ hsub₁ u =
      ghRobinTrace1DL ν a lam s a₂ b₂ x hab₂ hx₂ hsub₂ u := by
  rw [ghRobinTrace1DL_apply, ghRobinTrace1DL_apply,
    intervalEval1DL_eq_of_Ioo_subset hab₁ hab₂ hx₁ hx₂ hsub₁ hsub₂ hI,
    intervalEval1DL_eq_of_Ioo_subset hab₁ hab₂ hx₁ hx₂ hsub₁ hsub₂ hI]

theorem ghRobinTrace1DL_eq_of_nonempty_inter (ν a lam s : ℝ) {a₁ b₁ a₂ b₂ x : ℝ} {Ω : Opens ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hover : max a₁ a₂ < min b₁ b₂)
    (hx₁ : x ∈ Set.Icc a₁ b₁) (hx₂ : x ∈ Set.Icc a₂ b₂)
    (hsub₁ : (⟨Set.Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (hsub₂ : (⟨Set.Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω)
    (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ghRobinTrace1DL ν a lam s a₁ b₁ x hab₁ hx₁ hsub₁ u =
      ghRobinTrace1DL ν a lam s a₂ b₂ x hab₂ hx₂ hsub₂ u := by
  rw [ghRobinTrace1DL_apply, ghRobinTrace1DL_apply,
    intervalEval1DL_eq_of_nonempty_inter hab₁ hab₂ hover hx₁ hx₂ hsub₁ hsub₂,
    intervalEval1DL_eq_of_nonempty_inter hab₁ hab₂ hover hx₁ hx₂ hsub₁ hsub₂]

theorem ghRobinTrace1DL_restrictL (ν a lam s a₀ b₀ x : ℝ) {U Ω : Opens ℝ}
    (hab : a₀ < b₀) (hx : x ∈ Set.Icc a₀ b₀)
    (hsub : (⟨Set.Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ) ≤ U) (hU : U ≤ Ω)
    (u : Wkp (volume : Measure ℝ) Ω 2 2) :
    ghRobinTrace1DL ν a lam s a₀ b₀ x hab hx hsub (Wkp.restrictL hU 2 u) =
      ghRobinTrace1DL ν a lam s a₀ b₀ x hab hx (hsub.trans hU) u := by
  rw [ghRobinTrace1DL_apply, ghRobinTrace1DL_apply, h2DerivToW1pDomL_restrictL,
    h2ToH1DomL_restrictL, intervalEval1DL_restrictL, intervalEval1DL_restrictL]

/-- Restriction coherence of `ghRobinTrace1DL` from `ℝ` to `swrPosDomain ε` at `-ε / 2`. -/
theorem ghRobinTrace1DL_restrictL_swrPosDomain (ν a lam s ε : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ghRobinTrace1DL ν a lam s (-ε / 2) (-ε / 2 + 1) (-ε / 2) (by linarith)
        ⟨le_rfl, by linarith⟩ (fun _ ht ↦ ht.1)
        (Wkp.restrictL (le_top : swrPosDomain ε ≤ ⊤) 2 u) =
      ghRobinTrace1DL ν a lam s (-ε / 2 - 1) (-ε / 2 + 1) (-ε / 2) (by linarith)
        ⟨by linarith, by linarith⟩ le_top u := by
  refine (ghRobinTrace1DL_restrictL ν a lam s (-ε / 2) (-ε / 2 + 1) (-ε / 2)
    (by linarith) ⟨le_rfl, by linarith⟩ (fun _ ht ↦ ht.1) le_top u).trans ?_
  exact ghRobinTrace1DL_eq_of_Ioo_subset ν a lam s (by linarith) (by linarith) _ _ _ _
    (fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩) u

/-- Restriction coherence of `ghRobinTrace1DL` from `ℝ` to `swrNegDomain ε` at `ε / 2`. -/
theorem ghRobinTrace1DL_restrictL_swrNegDomain (ν a lam s ε : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ghRobinTrace1DL ν a lam s (ε / 2 - 1) (ε / 2) (ε / 2) (by linarith)
        ⟨by linarith, le_rfl⟩ (fun _ ht ↦ ht.2)
        (Wkp.restrictL (le_top : swrNegDomain ε ≤ ⊤) 2 u) =
      ghRobinTrace1DL ν a lam s (ε / 2 - 1) (ε / 2 + 1) (ε / 2) (by linarith)
        ⟨by linarith, by linarith⟩ le_top u := by
  refine (ghRobinTrace1DL_restrictL ν a lam s (ε / 2 - 1) (ε / 2) (ε / 2)
    (by linarith) ⟨by linarith, le_rfl⟩ (fun _ ht ↦ ht.2) le_top u).trans ?_
  exact ghRobinTrace1DL_eq_of_Ioo_subset ν a lam s (by linarith) (by linarith) _ _ _ _
    (fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩) u

/-- Matching Gander–Halpern Robin traces on `swrOverlap ε` between `Ω_ε^+` and `Ω_ε^-` when
`0 < ε`. -/
theorem ghRobinTrace1DL_swrPosDomain_eq_swrNegDomain {ε ν a lam s x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Set.Icc (-ε / 2) (ε / 2)) (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ghRobinTrace1DL ν a lam s (-ε / 2) (ε / 2) x (by linarith) hx
        (fun _ (ht : _ ∈ Set.Ioo (-ε / 2) (ε / 2)) ↦ ht.1)
        (Wkp.restrictL (le_top : swrPosDomain ε ≤ ⊤) 2 u) =
      ghRobinTrace1DL ν a lam s (-ε / 2) (ε / 2) x (by linarith) hx
        (fun _ (ht : _ ∈ Set.Ioo (-ε / 2) (ε / 2)) ↦ ht.2)
        (Wkp.restrictL (le_top : swrNegDomain ε ≤ ⊤) 2 u) := by
  refine (ghRobinTrace1DL_restrictL ν a lam s (-ε / 2) (ε / 2) x (by linarith) hx _ le_top u).trans
    ?_
  exact (ghRobinTrace1DL_restrictL ν a lam s (-ε / 2) (ε / 2) x (by linarith) hx _ le_top u).symm

/-- Left boundary Robin trace on `Ω_ε^+` matches interior Robin trace on `Ω_ε^-` when `0 < ε`. -/
theorem ghRobinTrace1DL_swrPosDomain_left_eq_swrNegDomain {ε ν a lam s : ℝ} (hε : 0 < ε)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ghRobinTrace1DL ν a lam s (-ε / 2) (-ε / 2 + 1) (-ε / 2) (by linarith)
        ⟨le_rfl, by linarith⟩ (fun _ ht ↦ ht.1)
        (Wkp.restrictL (le_top : swrPosDomain ε ≤ ⊤) 2 u) =
      ghRobinTrace1DL ν a lam s (-ε / 2) (ε / 2) (-ε / 2) (by linarith) ⟨le_rfl, by linarith⟩
        (fun _ (ht : _ ∈ Set.Ioo (-ε / 2) (ε / 2)) ↦ ht.2)
        (Wkp.restrictL (le_top : swrNegDomain ε ≤ ⊤) 2 u) := by
  have hab₁ : -ε / 2 < -ε / 2 + 1 := by linarith
  have hab₂ : -ε / 2 < ε / 2 := by linarith
  have hx₁ : (-ε / 2 : ℝ) ∈ Set.Icc (-ε / 2) (-ε / 2 + 1) := ⟨le_rfl, hab₁.le⟩
  have hx₂ : (-ε / 2 : ℝ) ∈ Set.Icc (-ε / 2) (ε / 2) := ⟨le_rfl, hab₂.le⟩
  have hover : max (-ε / 2) (-ε / 2) < min (-ε / 2 + 1) (ε / 2) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hab₁, hab₁⟩, ⟨hab₂, hab₂⟩⟩
  refine (ghRobinTrace1DL_restrictL ν a lam s (-ε / 2) (-ε / 2 + 1) (-ε / 2)
    hab₁ hx₁ _ (le_top : swrPosDomain ε ≤ ⊤) u).trans ?_
  refine (ghRobinTrace1DL_eq_of_nonempty_inter ν a lam s hab₁ hab₂ hover
    hx₁ hx₂ le_top le_top u).trans ?_
  exact (ghRobinTrace1DL_restrictL ν a lam s (-ε / 2) (ε / 2) (-ε / 2)
    hab₂ hx₂ _ (le_top : swrNegDomain ε ≤ ⊤) u).symm

/-- Right boundary Robin trace on `Ω_ε^-` matches interior Robin trace on `Ω_ε^+` when `0 < ε`. -/
theorem ghRobinTrace1DL_swrNegDomain_right_eq_swrPosDomain {ε ν a lam s : ℝ} (hε : 0 < ε)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ghRobinTrace1DL ν a lam s (ε / 2 - 1) (ε / 2) (ε / 2) (by linarith)
        ⟨by linarith, le_rfl⟩ (fun _ ht ↦ ht.2)
        (Wkp.restrictL (le_top : swrNegDomain ε ≤ ⊤) 2 u) =
      ghRobinTrace1DL ν a lam s (-ε / 2) (ε / 2) (ε / 2) (by linarith) ⟨by linarith, le_rfl⟩
        (fun _ (ht : _ ∈ Set.Ioo (-ε / 2) (ε / 2)) ↦ ht.1)
        (Wkp.restrictL (le_top : swrPosDomain ε ≤ ⊤) 2 u) := by
  have hab₁ : ε / 2 - 1 < ε / 2 := by linarith
  have hab₂ : -ε / 2 < ε / 2 := by linarith
  have hx₁ : (ε / 2 : ℝ) ∈ Set.Icc (ε / 2 - 1) (ε / 2) := ⟨hab₁.le, le_rfl⟩
  have hx₂ : (ε / 2 : ℝ) ∈ Set.Icc (-ε / 2) (ε / 2) := ⟨hab₂.le, le_rfl⟩
  have hover : max (ε / 2 - 1) (-ε / 2) < min (ε / 2) (ε / 2) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hab₁, hab₂⟩, ⟨hab₁, hab₂⟩⟩
  refine (ghRobinTrace1DL_restrictL ν a lam s (ε / 2 - 1) (ε / 2) (ε / 2)
    hab₁ hx₁ _ (le_top : swrNegDomain ε ≤ ⊤) u).trans ?_
  refine (ghRobinTrace1DL_eq_of_nonempty_inter ν a lam s hab₁ hab₂ hover
    hx₁ hx₂ le_top le_top u).trans ?_
  exact (ghRobinTrace1DL_restrictL ν a lam s (-ε / 2) (ε / 2) (ε / 2)
    hab₂ hx₂ _ (le_top : swrPosDomain ε ≤ ⊤) u).symm

end Traces

end SchwarzWaveform
