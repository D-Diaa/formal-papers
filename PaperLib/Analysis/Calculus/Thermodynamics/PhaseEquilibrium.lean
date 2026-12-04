/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Thermodynamics.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Stability Simplex, Tangent Plane Distance, and Multiphase Equilibrium Lagrangians

This module formalizes the mathematical foundations of tangent-plane stability analysis and
constrained $TVN$-space direct entropy maximization for multiphase $UVN$ flash calculations:

1. **Tangent plane distance and two-phase stability**:
`PaperLib.Thermodynamics.tangentPlaneDistance` $D$,
   infinitesimal two-phase entropy difference $\Delta S(\varepsilon)$, right-derivative limit
   $\Delta S(\varepsilon) / \varepsilon \to D$ as $\varepsilon \to 0^+$, positivity of $\Delta S$
   when $D > 0$, covolume feasibility `IsCovolumeFeasible`, and strict positivity and feasibility
   of the $n + 2$ simplex initialization points $C, M_0, M_1, \dots, M_n$.
2. **Reduced $TVN$ vs $UVN$ parameter spaces**: explicit vector-space dimensions
   $(p - 1)(n + 1) + 1$ versus $(p - 1)(n + 2)$ and exact system-size difference $3 - p$.
3. **Phase-equilibrium Lagrangians**: reduced entropy $S_{\mathrm{red}}$, internal-energy constraint
   $\mathcal{C}$, parametric KKT Lagrangian $\mathcal{L}_{\mathrm{KKT}}$, entropy-based Lagrangian
   $\mathcal{L}_{S\mathcal{C}}$, and Helmholtz-based Lagrangian $\mathcal{L}_{A\mathcal{C}}$,
   together with unconditional equivalence $\mathcal{L}_{S\mathcal{C}} = \mathcal{L}_{A\mathcal{C}}$
   for $T \neq 0$, exact Fréchet gradients canceling all temperature cross-terms, explicit
   multiplier recovery $\lambda = -1/T$, full equilibrium equivalence ($\mathcal{C} = 0$,
   mechanical pressure equality, and chemical potential equality), and second-order Schwarz Hessian
   symmetry.

## Main declarations

* `PaperLib.Thermodynamics.tangentPlaneDistance`, `PaperLib.Thermodynamics.twoPhaseEntropyDiff`,
  `PaperLib.Thermodynamics.tendsto_twoPhaseEntropyDiff_div`,
  `PaperLib.Thermodynamics.hasDerivWithinAt_twoPhaseEntropyDiff`,
  `PaperLib.Thermodynamics.eventually_pos_twoPhaseEntropyDiff`.
* `PaperLib.Thermodynamics.IsCovolumeFeasible`, `PaperLib.Thermodynamics.simplexBarycenter`,
  `PaperLib.Thermodynamics.simplexOriginMidpoint`, `PaperLib.Thermodynamics.simplexVertexMidpoint`,
  `PaperLib.Thermodynamics.isCovolumeFeasible_simplexBarycenter`,
  `PaperLib.Thermodynamics.isCovolumeFeasible_simplexOriginMidpoint`,
  `PaperLib.Thermodynamics.isCovolumeFeasible_simplexVertexMidpoint`.
* `PaperLib.Thermodynamics.TvnReducedState`, `PaperLib.Thermodynamics.UvnReducedState`,
  `PaperLib.Thermodynamics.finrank_tvnReducedState`,
  `PaperLib.Thermodynamics.finrank_uvnReducedState`,
  `PaperLib.Thermodynamics.residualVolume`, `PaperLib.Thermodynamics.residualMoles`,
  `PaperLib.Thermodynamics.phaseState`,
  `PaperLib.Thermodynamics.residualState`.
* `PaperLib.Thermodynamics.reducedEntropy`, `PaperLib.Thermodynamics.reducedEnergyConstraint`,
  `PaperLib.Thermodynamics.entropyLagrangian`, `PaperLib.Thermodynamics.helmholtzLagrangian`,
  `PaperLib.Thermodynamics.kktLagrangian`.
* `PaperLib.Thermodynamics.entropyLagrangian_eq_helmholtzLagrangian`,
  `PaperLib.Thermodynamics.hasFDerivAt_reducedEntropy`,
  `PaperLib.Thermodynamics.hasFDerivAt_reducedEnergyConstraint`,
  `PaperLib.Thermodynamics.hasFDerivAt_kktLagrangian`,
  `PaperLib.Thermodynamics.lagrangeMultiplier_eq_neg_inv_of_fderiv_kktLagrangian`,
  `PaperLib.Thermodynamics.hasFDerivAt_entropyLagrangian`,
  `PaperLib.Thermodynamics.hasFDerivAt_helmholtzLagrangian`,
  `PaperLib.Thermodynamics.fderiv_helmholtzLagrangian_eq_zero_iff`,
  `PaperLib.Thermodynamics.fderiv_entropyLagrangian_eq_zero_iff`,
  `PaperLib.Thermodynamics.isSymmSndFDerivAt_helmholtzLagrangian`,
  `PaperLib.Thermodynamics.isSymmSndFDerivAt_entropyLagrangian`.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace PaperLib.Thermodynamics

section StabilityAndSimplex

variable {n : ℕ}

/-- Volume-based tangent plane distance
$D = u'(1/T' - 1/T^\star) + (P'/T' - P^\star/T^\star) -
\sum_i (\mu'_i/T' - \mu^\star_i/T^\star) c'_i$. -/
noncomputable def tangentPlaneDistance (u' T' P' : ℝ) (μ' c' : Fin n → ℝ) (Tstar Pstar : ℝ)
    (μstar : Fin n → ℝ) : ℝ :=
  u' * (1 / T' - 1 / Tstar) + (P' / T' - Pstar / Tstar) -
    ∑ i : Fin n, (μ' i / T' - μstar i / Tstar) * c' i

/-- Definitional unfolding for `PaperLib.Thermodynamics.tangentPlaneDistance`. -/
theorem tangentPlaneDistance_def (u' T' P' : ℝ) (μ' c' : Fin n → ℝ) (Tstar Pstar : ℝ)
    (μstar : Fin n → ℝ) :
    tangentPlaneDistance u' T' P' μ' c' Tstar Pstar μstar =
      u' * (1 / T' - 1 / Tstar) + (P' / T' - Pstar / Tstar) -
        ∑ i : Fin n, (μ' i / T' - μstar i / Tstar) * c' i := by rfl

/-- Two-phase entropy difference $\Delta S(\varepsilon)$ induced by nucleating an incipient phase
of volume $\varepsilon$ with internal energy density $u'$ and molar concentrations $\mathbf{c}'$. -/
def twoPhaseEntropyDiff (S_uvn : ℝ → ℝ → (Fin n → ℝ) → ℝ) (Ustar Vstar : ℝ)
    (Nstar : Fin n → ℝ) (u' : ℝ) (c' : Fin n → ℝ) (ε : ℝ) : ℝ :=
  S_uvn (ε * u') ε (ε • c') + S_uvn (Ustar - ε * u') (Vstar - ε) (Nstar - ε • c') -
    S_uvn Ustar Vstar Nstar

/-- Definitional unfolding for `PaperLib.Thermodynamics.twoPhaseEntropyDiff`. -/
theorem twoPhaseEntropyDiff_def (S_uvn : ℝ → ℝ → (Fin n → ℝ) → ℝ) (Ustar Vstar : ℝ)
    (Nstar : Fin n → ℝ) (u' : ℝ) (c' : Fin n → ℝ) (ε : ℝ) :
    twoPhaseEntropyDiff S_uvn Ustar Vstar Nstar u' c' ε =
      S_uvn (ε * u') ε (ε • c') + S_uvn (Ustar - ε * u') (Vstar - ε) (Nstar - ε • c') -
        S_uvn Ustar Vstar Nstar := by rfl

/-- Infinitesimal entropy rate: $\Delta S(\varepsilon) / \varepsilon \to D$
as $\varepsilon \to 0^+$. -/
theorem tendsto_twoPhaseEntropyDiff_div {S_uvn : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {u' T' P' Tstar Pstar : ℝ}
    {μ' c' μstar : Fin n → ℝ} {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun w : ℝ × ℝ × (Fin n → ℝ) ↦ S_uvn w.1 w.2.1 w.2.2)
      L (Ustar, Vstar, Nstar))
    (hLapply : ∀ dU dV : ℝ, ∀ dN : Fin n → ℝ,
      L (dU, dV, dN) = (1 / Tstar) * dU + (Pstar / Tstar) * dV -
        ∑ i : Fin n, (μstar i / Tstar) * dN i)
    (hExt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      S_uvn (ε * u') ε (ε • c') = ε * (u' / T' + P' / T' - ∑ i : Fin n, (μ' i / T') * c' i)) :
    Tendsto (fun ε ↦ twoPhaseEntropyDiff S_uvn Ustar Vstar Nstar u' c' ε / ε) (𝓝[>] 0)
      (𝓝 (tangentPlaneDistance u' T' P' μ' c' Tstar Pstar μstar)) := by
  let S₀ := u' / T' + P' / T' - ∑ i : Fin n, (μ' i / T') * c' i
  let g : ℝ → ℝ := fun ε ↦ S_uvn (Ustar - ε * u') (Vstar - ε) (Nstar - ε • c')
  have hcurve : HasDerivAt (fun ε : ℝ ↦ (Ustar - ε * u', Vstar - ε, Nstar - ε • c'))
      (-u', -1, -c') 0 := by
    have hU : HasDerivAt (fun ε : ℝ ↦ Ustar - ε * u') (-u') 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) Ustar).fun_sub ((hasDerivAt_id' (0 : ℝ)).mul_const u')
    have hV : HasDerivAt (fun ε : ℝ ↦ Vstar - ε) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) Vstar).fun_sub (hasDerivAt_id' (0 : ℝ))
    have hN : HasDerivAt (fun ε : ℝ ↦ Nstar - ε • c') (-c') 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) Nstar).fun_sub ((hasDerivAt_id' (0 : ℝ)).smul_const c')
    exact hU.prodMk (hV.prodMk hN)
  have hL0 : HasFDerivAt (fun w : ℝ × ℝ × (Fin n → ℝ) ↦ S_uvn w.1 w.2.1 w.2.2) L
      (Ustar - (0 : ℝ) * u', Vstar - 0, Nstar - (0 : ℝ) • c') := by
    simpa using hL
  have hg : HasDerivAt g (L (-u', -1, -c')) 0 := by
    change HasDerivAt
      ((fun w : ℝ × ℝ × (Fin n → ℝ) ↦ S_uvn w.1 w.2.1 w.2.2) ∘
        fun ε : ℝ ↦ (Ustar - ε * u', Vstar - ε, Nstar - ε • c'))
      (L (-u', -1, -c')) 0
    exact hL0.comp_hasDerivAt 0 hcurve
  have hslope : Tendsto (fun ε : ℝ ↦ (g ε - g 0) / ε) (𝓝[>] 0) (𝓝 (L (-u', -1, -c'))) := by
    have ht := hg.tendsto_slope_zero
    simp only [zero_add, smul_eq_mul] at ht
    have hmono : 𝓝[(Ioi (0 : ℝ))] (0 : ℝ) ≤ 𝓝[({(0 : ℝ)}ᶜ)] 0 :=
      nhdsWithin_mono (0 : ℝ) fun _ hy ↦ ne_of_gt hy
    convert ht.mono_left hmono using 1
    funext ε; ring
  have hsum := (tendsto_const_nhds (x := S₀)).add hslope
  have hlim : S₀ + L (-u', -1, -c') = tangentPlaneDistance u' T' P' μ' c' Tstar Pstar μstar := by
    rw [hLapply (-u') (-1) (-c'), tangentPlaneDistance_def]
    simp only [S₀]
    have hsub1 : ∑ i : Fin n, (μ' i / T' - μstar i / Tstar) * c' i =
        ∑ i : Fin n, (μ' i / T') * c' i - ∑ i : Fin n, (μstar i / Tstar) * c' i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hneg : ∑ i : Fin n, (μstar i / Tstar) * (-c') i =
        -(∑ i : Fin n, (μstar i / Tstar) * c' i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
    rw [hsub1, hneg]
    ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [hExt, self_mem_nhdsWithin] with ε hε hpos
  have hg0 : g 0 = S_uvn Ustar Vstar Nstar := by simp [g]
  have hε0 : ε ≠ 0 := ne_of_gt hpos
  simp only [twoPhaseEntropyDiff_def, hε, g, hg0, S₀]
  field_simp [hε0]
  ring

/-- Exact right-derivative `HasDerivWithinAt ... (Ioi 0) 0` for `twoPhaseEntropyDiff` when
$S_{\mathrm{UVN}}(0, 0, \mathbf{0}) = 0$. -/
theorem hasDerivWithinAt_twoPhaseEntropyDiff {S_uvn : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {u' T' P' Tstar Pstar : ℝ}
    {μ' c' μstar : Fin n → ℝ} {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ}
    (hS0 : S_uvn 0 0 0 = 0)
    (hL : HasFDerivAt (fun w : ℝ × ℝ × (Fin n → ℝ) ↦ S_uvn w.1 w.2.1 w.2.2)
      L (Ustar, Vstar, Nstar))
    (hLapply : ∀ dU dV : ℝ, ∀ dN : Fin n → ℝ,
      L (dU, dV, dN) = (1 / Tstar) * dU + (Pstar / Tstar) * dV -
        ∑ i : Fin n, (μstar i / Tstar) * dN i)
    (hExt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      S_uvn (ε * u') ε (ε • c') = ε * (u' / T' + P' / T' - ∑ i : Fin n, (μ' i / T') * c' i)) :
    HasDerivWithinAt (twoPhaseEntropyDiff S_uvn Ustar Vstar Nstar u' c')
      (tangentPlaneDistance u' T' P' μ' c' Tstar Pstar μstar) (Ioi 0) 0 := by
  have ht := tendsto_twoPhaseEntropyDiff_div hL hLapply hExt
  have hzero : twoPhaseEntropyDiff S_uvn Ustar Vstar Nstar u' c' 0 = 0 := by
    simp [twoPhaseEntropyDiff_def, hS0]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmono : 𝓝[(Ioi (0 : ℝ) \ {(0 : ℝ)})] (0 : ℝ) ≤ 𝓝[(Ioi 0)] 0 :=
    nhdsWithin_mono (0 : ℝ) Set.sdiff_subset
  refine (ht.mono_left hmono).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp [slope_def_field, hzero]

/-- If the tangent plane distance $D > 0$, then nucleating an incipient phase of sufficiently
small volume $\varepsilon > 0$ strictly increases total entropy ($\Delta S(\varepsilon) > 0$). -/
theorem eventually_pos_twoPhaseEntropyDiff {S_uvn : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {u' T' P' Tstar Pstar : ℝ}
    {μ' c' μstar : Fin n → ℝ} {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun w : ℝ × ℝ × (Fin n → ℝ) ↦ S_uvn w.1 w.2.1 w.2.2)
      L (Ustar, Vstar, Nstar))
    (hLapply : ∀ dU dV : ℝ, ∀ dN : Fin n → ℝ,
      L (dU, dV, dN) = (1 / Tstar) * dU + (Pstar / Tstar) * dV -
        ∑ i : Fin n, (μstar i / Tstar) * dN i)
    (hExt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      S_uvn (ε * u') ε (ε • c') = ε * (u' / T' + P' / T' - ∑ i : Fin n, (μ' i / T') * c' i))
    (hD : 0 < tangentPlaneDistance u' T' P' μ' c' Tstar Pstar μstar) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < twoPhaseEntropyDiff S_uvn Ustar Vstar Nstar u' c' ε := by
  have ht := (tendsto_twoPhaseEntropyDiff_div hL hLapply hExt).eventually (Ioi_mem_nhds hD)
  filter_upwards [ht, self_mem_nhdsWithin] with ε hdiv hpos
  have hmul := mul_pos hpos hdiv
  have hε0 : ε ≠ 0 := ne_of_gt hpos
  rwa [mul_div_cancel₀ _ hε0] at hmul

/-- Covolume feasibility predicate for trial-phase molar concentration vector $\mathbf{c}'$:
$b_i > 0$, $c'_i \ge 0$, and $\sum_{i=1}^n c'_i b_i < 1$. -/
def IsCovolumeFeasible (b c' : Fin n → ℝ) : Prop :=
  (∀ i, 0 < b i) ∧ (∀ i, 0 ≤ c' i) ∧ (∑ i : Fin n, c' i * b i) < 1

/-- Definitional unfolding for `PaperLib.Thermodynamics.IsCovolumeFeasible`. -/
theorem isCovolumeFeasible_iff (b c' : Fin n → ℝ) :
    IsCovolumeFeasible b c' ↔ (∀ i, 0 < b i) ∧ (∀ i, 0 ≤ c' i) ∧ (∑ i : Fin n, c' i * b i) < 1 := by
  exact Iff.rfl

/-- Barycenter $C$ of the $n$-component covolume simplex: $C_i = \frac{1}{(n + 1) b_i}$. -/
noncomputable def simplexBarycenter (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  1 / (((n : ℝ) + 1) * b i)

/-- Definitional unfolding for `PaperLib.Thermodynamics.simplexBarycenter`. -/
theorem simplexBarycenter_def (b : Fin n → ℝ) (i : Fin n) :
    simplexBarycenter b i = 1 / (((n : ℝ) + 1) * b i) := by rfl

/-- Origin midpoint $M_0$ of the $n$-component covolume simplex:
$M_{0,i} = \frac{1}{2(n + 1) b_i}$. -/
noncomputable def simplexOriginMidpoint (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  1 / (2 * ((n : ℝ) + 1) * b i)

/-- Definitional unfolding for `PaperLib.Thermodynamics.simplexOriginMidpoint`. -/
theorem simplexOriginMidpoint_def (b : Fin n → ℝ) (i : Fin n) :
    simplexOriginMidpoint b i = 1 / (2 * ((n : ℝ) + 1) * b i) := by rfl

/-- Vertex midpoint $M_j$ between the barycenter and vertex $(1/b_j) e_j$
($j \in \mathrm{Fin}\, n$): $M_{j,i} = \frac{n + 2}{2(n + 1) b_i}$ if $i = j$ and
$\frac{1}{2(n + 1) b_i}$ if $i \neq j$. -/
noncomputable def simplexVertexMidpoint (b : Fin n → ℝ) (j i : Fin n) : ℝ :=
  if i = j then ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1) * b i)
  else 1 / (2 * ((n : ℝ) + 1) * b i)

/-- Definitional unfolding for `PaperLib.Thermodynamics.simplexVertexMidpoint`. -/
theorem simplexVertexMidpoint_def (b : Fin n → ℝ) (j i : Fin n) :
    simplexVertexMidpoint b j i =
      if i = j then ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1) * b i)
      else 1 / (2 * ((n : ℝ) + 1) * b i) := by rfl

/-- Exact covolume fraction $\sum_i C_i b_i = \frac{n}{n + 1}$ at `simplexBarycenter`. -/
theorem simplexBarycenter_covolumeSum {b : Fin n → ℝ} (hb : ∀ i, b i ≠ 0) :
    ∑ i : Fin n, simplexBarycenter b i * b i = (n : ℝ) / ((n : ℝ) + 1) := by
  have hterm : ∀ i : Fin n, simplexBarycenter b i * b i = 1 / ((n : ℝ) + 1) := fun i ↦ by
    rw [simplexBarycenter_def]; field_simp [hb i]
  simp [hterm, div_eq_mul_inv]

/-- Exact covolume fraction $\sum_i M_{0,i} b_i = \frac{n}{2(n + 1)}$ at
`simplexOriginMidpoint`. -/
theorem simplexOriginMidpoint_covolumeSum {b : Fin n → ℝ} (hb : ∀ i, b i ≠ 0) :
    ∑ i : Fin n, simplexOriginMidpoint b i * b i = (n : ℝ) / (2 * ((n : ℝ) + 1)) := by
  have hterm : ∀ i : Fin n, simplexOriginMidpoint b i * b i = 1 / (2 * ((n : ℝ) + 1)) := fun i ↦ by
    rw [simplexOriginMidpoint_def]; field_simp [hb i]
  simp [hterm, div_eq_mul_inv]

/-- Exact covolume fraction $\sum_i M_{j,i} b_i = \frac{2n + 1}{2(n + 1)}$ at
`simplexVertexMidpoint`. -/
theorem simplexVertexMidpoint_covolumeSum {b : Fin n → ℝ} (hb : ∀ i, b i ≠ 0) (j : Fin n) :
    ∑ i : Fin n, simplexVertexMidpoint b j i * b i = (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by
  have hsplit : ∀ i : Fin n, simplexVertexMidpoint b j i * b i =
      1 / (2 * ((n : ℝ) + 1)) + if i = j then ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) else 0 := by
    intro i
    rw [simplexVertexMidpoint_def]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have hbi := hb j
      field_simp [hbi]
      ring
    · simp only [hij, ↓reduceIte, add_zero]
      field_simp [hb i]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- `simplexBarycenter` is strictly positive and satisfies `IsCovolumeFeasible`. -/
theorem isCovolumeFeasible_simplexBarycenter {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) :
    (∀ i, 0 < simplexBarycenter b i) ∧ IsCovolumeFeasible b (simplexBarycenter b) := by
  have hpos : ∀ i, 0 < simplexBarycenter b i := fun i ↦ by
    rw [simplexBarycenter_def]; have := hb i; positivity
  refine ⟨hpos, hb, fun i ↦ (hpos i).le, ?_⟩
  rw [simplexBarycenter_covolumeSum fun i ↦ (hb i).ne', div_lt_one (by positivity)]
  linarith

/-- `simplexOriginMidpoint` is strictly positive and satisfies `IsCovolumeFeasible`. -/
theorem isCovolumeFeasible_simplexOriginMidpoint {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) :
    (∀ i, 0 < simplexOriginMidpoint b i) ∧ IsCovolumeFeasible b (simplexOriginMidpoint b) := by
  have hpos : ∀ i, 0 < simplexOriginMidpoint b i := fun i ↦ by
    rw [simplexOriginMidpoint_def]; have := hb i; positivity
  refine ⟨hpos, hb, fun i ↦ (hpos i).le, ?_⟩
  rw [simplexOriginMidpoint_covolumeSum fun i ↦ (hb i).ne', div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- `simplexVertexMidpoint b j` is strictly positive and satisfies `IsCovolumeFeasible` for
every $n \ge 1$ and $j \in \mathrm{Fin}\, n$. -/
theorem isCovolumeFeasible_simplexVertexMidpoint {b : Fin n → ℝ} (hb : ∀ i, 0 < b i)
    (j : Fin n) :
    (∀ i, 0 < simplexVertexMidpoint b j i) ∧ IsCovolumeFeasible b (simplexVertexMidpoint b j) := by
  have hpos : ∀ i, 0 < simplexVertexMidpoint b j i := fun i ↦ by
    rw [simplexVertexMidpoint_def]
    have := hb i
    split_ifs <;> positivity
  refine ⟨hpos, hb, fun i ↦ (hpos i).le, ?_⟩
  rw [simplexVertexMidpoint_covolumeSum (fun i ↦ (hb i).ne') j, div_lt_one (by positivity)]
  linarith

end StabilityAndSimplex

section ReducedFlashSpace

/-- Canonical reduced $TVN$ optimization space for a $p$-phase, $n$-component flash problem:
$\mathbf{x} = (T, (V^{(k)}, \mathbf{N}^{(k)})_{k=1}^{p-1})$. -/
abbrev TvnReducedState (p n : ℕ) :=
  ℝ × (Fin (p - 1) → ℝ × (Fin n → ℝ))

/-- Canonical reduced $UVN$ optimization space for a $p$-phase, $n$-component flash problem:
$\mathbf{y} = (U^{(k)}, V^{(k)}, \mathbf{N}^{(k)})_{k=1}^{p-1}$. -/
abbrev UvnReducedState (p n : ℕ) :=
  Fin (p - 1) → ℝ × ℝ × (Fin n → ℝ)

/-- Dimension of the reduced $TVN$ optimization space: $(p - 1)(n + 1) + 1$. -/
theorem finrank_tvnReducedState (p n : ℕ) :
    Module.finrank ℝ (TvnReducedState p n) = (p - 1) * (n + 1) + 1 := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_self]
  simp [Finset.sum_const]
  ring

/-- Dimension of the reduced $UVN$ optimization space: $(p - 1)(n + 2)$. -/
theorem finrank_uvnReducedState (p n : ℕ) :
    Module.finrank ℝ (UvnReducedState p n) = (p - 1) * (n + 2) := by
  rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_self]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Exact equation-count comparison between the extended $TVN$ KKT system in $(\mathbf{x}, \lambda)$
and the reduced $UVN$ system $\mathbf{y}$: $((p - 1)(n + 1) + 2) - (p - 1)(n + 2) = 3 - p$
for all $p \ge 1$. -/
theorem finrank_tvn_kkt_sub_uvn (p n : ℕ) (hp : 1 ≤ p) :
    ((Module.finrank ℝ (TvnReducedState p n) + 1 : ℕ) : ℤ) -
      (Module.finrank ℝ (UvnReducedState p n) : ℤ) = 3 - (p : ℤ) := by
  rw [finrank_tvnReducedState, finrank_uvnReducedState]
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  push_cast
  rw [hp1]
  ring

/-- Residual phase volume $V^{(\xi)} = V^\star - \sum_{k=1}^{p-1} V^{(k)}$. -/
def residualVolume {p n : ℕ} (Vstar : ℝ) (x : TvnReducedState p n) : ℝ :=
  Vstar - ∑ k : Fin (p - 1), (x.2 k).1

/-- Definitional unfolding for `PaperLib.Thermodynamics.residualVolume`. -/
theorem residualVolume_def {p n : ℕ} (Vstar : ℝ) (x : TvnReducedState p n) :
    residualVolume Vstar x = Vstar - ∑ k : Fin (p - 1), (x.2 k).1 := by rfl

/-- Residual phase mole numbers $N_i^{(\xi)} = N_i^\star - \sum_{k=1}^{p-1} N_i^{(k)}$. -/
def residualMoles {p n : ℕ} (Nstar : Fin n → ℝ) (x : TvnReducedState p n) : Fin n → ℝ :=
  fun i ↦ Nstar i - ∑ k : Fin (p - 1), (x.2 k).2 i

/-- Definitional unfolding for `PaperLib.Thermodynamics.residualMoles`. -/
theorem residualMoles_def {p n : ℕ} (Nstar : Fin n → ℝ) (x : TvnReducedState p n) (i : Fin n) :
    residualMoles Nstar x i = Nstar i - ∑ k : Fin (p - 1), (x.2 k).2 i := by rfl

/-- State tuple $(T, V^{(k)}, \mathbf{N}^{(k)})$ of independent phase $k$. -/
def phaseState {p n : ℕ} (x : TvnReducedState p n) (k : Fin (p - 1)) :
    ℝ × ℝ × (Fin n → ℝ) :=
  (x.1, (x.2 k).1, (x.2 k).2)

/-- Definitional unfolding for `PaperLib.Thermodynamics.phaseState`. -/
theorem phaseState_def {p n : ℕ} (x : TvnReducedState p n) (k : Fin (p - 1)) :
    phaseState x k = (x.1, (x.2 k).1, (x.2 k).2) := by rfl

/-- State tuple $(T, V^{(\xi)}, \mathbf{N}^{(\xi)})$ of residual phase $p$. -/
def residualState {p n : ℕ} (Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    ℝ × ℝ × (Fin n → ℝ) :=
  (x.1, residualVolume Vstar x, residualMoles Nstar x)

/-- Definitional unfolding for `PaperLib.Thermodynamics.residualState`. -/
theorem residualState_def {p n : ℕ} (Vstar : ℝ) (Nstar : Fin n → ℝ)
    (x : TvnReducedState p n) :
    residualState Vstar Nstar x = (x.1, residualVolume Vstar x, residualMoles Nstar x) := by rfl

/-- Reduced total entropy $S_{\mathrm{red}}(\mathbf{x}) =
\sum_{k=1}^{p-1} S(T, V^{(k)}, \mathbf{N}^{(k)}) + S(T, V^{(\xi)}, \mathbf{N}^{(\xi)})$. -/
noncomputable def reducedEntropy {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) : ℝ :=
  ∑ k : Fin (p - 1), entropy A x.1 (x.2 k).1 (x.2 k).2 +
    entropy A x.1 (residualVolume Vstar x) (residualMoles Nstar x)

/-- Definitional unfolding for `PaperLib.Thermodynamics.reducedEntropy`. -/
theorem reducedEntropy_def {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    reducedEntropy A Vstar Nstar x =
      ∑ k : Fin (p - 1), entropy A x.1 (x.2 k).1 (x.2 k).2 +
        entropy A x.1 (residualVolume Vstar x) (residualMoles Nstar x) := by rfl

/-- Internal-energy constraint functional $\mathcal{C}(\mathbf{x}) =
\sum_{k=1}^{p-1} U(T, V^{(k)}, \mathbf{N}^{(k)}) + U(T, V^{(\xi)}, \mathbf{N}^{(\xi)}) -
U^\star$. -/
noncomputable def reducedEnergyConstraint {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) : ℝ :=
  ∑ k : Fin (p - 1), internalEnergy A x.1 (x.2 k).1 (x.2 k).2 +
    internalEnergy A x.1 (residualVolume Vstar x) (residualMoles Nstar x) - Ustar

/-- Definitional unfolding for `PaperLib.Thermodynamics.reducedEnergyConstraint`. -/
theorem reducedEnergyConstraint_def {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    reducedEnergyConstraint A Ustar Vstar Nstar x =
      ∑ k : Fin (p - 1), internalEnergy A x.1 (x.2 k).1 (x.2 k).2 +
        internalEnergy A x.1 (residualVolume Vstar x) (residualMoles Nstar x) - Ustar := by rfl

/-- Entropy-based Lagrangian $\mathcal{L}_{S\mathcal{C}}(\mathbf{x}) =
S_{\mathrm{red}}(\mathbf{x}) - \frac{1}{T}\,\mathcal{C}(\mathbf{x})$. -/
noncomputable def entropyLagrangian {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) : ℝ :=
  reducedEntropy A Vstar Nstar x - (1 / x.1) * reducedEnergyConstraint A Ustar Vstar Nstar x

/-- Definitional unfolding for `PaperLib.Thermodynamics.entropyLagrangian`. -/
theorem entropyLagrangian_def {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    entropyLagrangian A Ustar Vstar Nstar x =
      reducedEntropy A Vstar Nstar x -
        (1 / x.1) * reducedEnergyConstraint A Ustar Vstar Nstar x := by rfl

/-- Helmholtz-based Lagrangian $\mathcal{L}_{A\mathcal{C}}(\mathbf{x}) =
\frac{1}{T}\bigl(U^\star - \sum_{k=1}^{p-1} A^{(k)} - A^{(\xi)}\bigr)$. -/
noncomputable def helmholtzLagrangian {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) : ℝ :=
  (Ustar - (∑ k : Fin (p - 1), A x.1 (x.2 k).1 (x.2 k).2 +
    A x.1 (residualVolume Vstar x) (residualMoles Nstar x))) / x.1

/-- Definitional unfolding for `PaperLib.Thermodynamics.helmholtzLagrangian`. -/
theorem helmholtzLagrangian_def {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    helmholtzLagrangian A Ustar Vstar Nstar x =
      (Ustar - (∑ k : Fin (p - 1), A x.1 (x.2 k).1 (x.2 k).2 +
        A x.1 (residualVolume Vstar x) (residualMoles Nstar x))) / x.1 := by rfl

/-- Parametric KKT Lagrangian $\mathcal{L}_{\mathrm{KKT}}(\mathbf{x}, \lambda) =
S_{\mathrm{red}}(\mathbf{x}) + \lambda\,\mathcal{C}(\mathbf{x})$. -/
noncomputable def kktLagrangian {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) (lam : ℝ) : ℝ :=
  reducedEntropy A Vstar Nstar x + lam * reducedEnergyConstraint A Ustar Vstar Nstar x

/-- Definitional unfolding for `PaperLib.Thermodynamics.kktLagrangian`. -/
theorem kktLagrangian_def {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) (lam : ℝ) :
    kktLagrangian A Ustar Vstar Nstar x lam =
      reducedEntropy A Vstar Nstar x + lam * reducedEnergyConstraint A Ustar Vstar Nstar x := by rfl

/-- Exact algebraic equivalence between the entropy-based Lagrangian $\mathcal{L}_{S\mathcal{C}}$
and the Helmholtz-based Lagrangian $\mathcal{L}_{A\mathcal{C}}$ for $T \neq 0$. -/
theorem entropyLagrangian_eq_helmholtzLagrangian {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) {x : TvnReducedState p n} (hT : x.1 ≠ 0) :
    entropyLagrangian A Ustar Vstar Nstar x = helmholtzLagrangian A Ustar Vstar Nstar x := by
  rw [entropyLagrangian_def, helmholtzLagrangian_def, reducedEntropy_def,
    reducedEnergyConstraint_def]
  simp only [internalEnergy_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hT]
  ring

end ReducedFlashSpace

section GradientsAndEquivalence

/-- Continuous linear projection extracting phase-$k$ state `(T, V^{(k)}, N^{(k)})` from
`TvnReducedState p n`. -/
noncomputable def phaseLinear (p n : ℕ) (k : Fin (p - 1)) :
    TvnReducedState p n →L[ℝ] (ℝ × ℝ × (Fin n → ℝ)) :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ))).prod
    (((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
      ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ))))).prod
      ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
        ((ContinuousLinearMap.proj k).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ))))))

@[simp]
theorem phaseLinear_apply (p n : ℕ) (k : Fin (p - 1)) (v : TvnReducedState p n) :
    phaseLinear p n k v = (v.1, (v.2 k).1, (v.2 k).2) := by rfl

/-- Continuous linear map computing the homogeneous part of the residual phase state
`(T, -∑ V^{(k)}, -∑ N^{(k)})` from `TvnReducedState p n`. -/
noncomputable def residualLinear (p n : ℕ) :
    TvnReducedState p n →L[ℝ] (ℝ × ℝ × (Fin n → ℝ)) :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ))).prod
    ((-(∑ k : Fin (p - 1), (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
      ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ)))))).prod
      (-(∑ k : Fin (p - 1), (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
        ((ContinuousLinearMap.proj k).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ)))))))

@[simp]
theorem residualLinear_apply (p n : ℕ) (v : TvnReducedState p n) :
    residualLinear p n v =
      (v.1, -∑ k : Fin (p - 1), (v.2 k).1, fun i ↦ -∑ k : Fin (p - 1), (v.2 k).2 i) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [residualLinear]
  · ext i
    simp [residualLinear, Finset.sum_apply]

private theorem hasFDerivAt_phaseState {p n : ℕ} (k : Fin (p - 1)) (x : TvnReducedState p n) :
    HasFDerivAt (fun y : TvnReducedState p n ↦ phaseState y k) (phaseLinear p n k) x := by
  have heq : (fun y : TvnReducedState p n ↦ phaseState y k) = ⇑(phaseLinear p n k) := by
    funext y
    simp [phaseState_def, phaseLinear_apply]
  rw [heq]
  exact (phaseLinear p n k).hasFDerivAt

private theorem hasFDerivAt_residualState {p n : ℕ} (Vstar : ℝ) (Nstar : Fin n → ℝ)
    (x : TvnReducedState p n) :
    HasFDerivAt (fun y : TvnReducedState p n ↦ residualState Vstar Nstar y)
      (residualLinear p n) x := by
  have hadd : (fun y : TvnReducedState p n ↦ residualState Vstar Nstar y) =
      fun y ↦ ((0 : ℝ), Vstar, Nstar) + residualLinear p n y := by
    funext y
    refine Prod.ext (by simp [residualState_def]) (Prod.ext ?_ ?_)
    · simp [residualState_def, residualVolume_def, sub_eq_add_neg]
    · ext i; simp [residualState_def, residualMoles_def, sub_eq_add_neg]
  rw [hadd]
  simpa using (hasFDerivAt_const ((0 : ℝ), Vstar, Nstar) x).fun_add (residualLinear p n).hasFDerivAt

private theorem contDiffAt_phaseState {p n : ℕ} (k : Fin (p - 1)) (x : TvnReducedState p n)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun y : TvnReducedState p n ↦ phaseState y k) x := by
  have heq : (fun y : TvnReducedState p n ↦ phaseState y k) = ⇑(phaseLinear p n k) := by
    funext y
    simp [phaseState_def, phaseLinear_apply]
  rw [heq]
  exact (phaseLinear p n k).contDiff.contDiffAt

private theorem contDiffAt_residualState {p n : ℕ} (Vstar : ℝ) (Nstar : Fin n → ℝ)
    (x : TvnReducedState p n) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun y : TvnReducedState p n ↦ residualState Vstar Nstar y) x := by
  have hadd : (fun y : TvnReducedState p n ↦ residualState Vstar Nstar y) =
      fun y ↦ ((0 : ℝ), Vstar, Nstar) + residualLinear p n y := by
    funext y
    refine Prod.ext (by simp [residualState_def]) (Prod.ext ?_ ?_)
    · simp [residualState_def, residualVolume_def, sub_eq_add_neg]
    · ext i; simp [residualState_def, residualMoles_def, sub_eq_add_neg]
  rw [hadd]
  exact contDiffAt_const.add (residualLinear p n).contDiff.contDiffAt

/-- Linear form giving the exact Fréchet derivative of `reducedEntropy A Vstar Nstar` at `x`. -/
noncomputable def reducedEntropyFDeriv {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    TvnReducedState p n →L[ℝ] ℝ :=
  ∑ k : Fin (p - 1), (fderiv ℝ (uncurryPotential (entropy A)) (phaseState x k)).comp
    (phaseLinear p n k) +
    (fderiv ℝ (uncurryPotential (entropy A)) (residualState Vstar Nstar x)).comp
      (residualLinear p n)

/-- Definitional unfolding for `PaperLib.Thermodynamics.reducedEntropyFDeriv`. -/
theorem reducedEntropyFDeriv_def {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    reducedEntropyFDeriv A Vstar Nstar x =
      ∑ k : Fin (p - 1), (fderiv ℝ (uncurryPotential (entropy A)) (phaseState x k)).comp
        (phaseLinear p n k) +
        (fderiv ℝ (uncurryPotential (entropy A)) (residualState Vstar Nstar x)).comp
          (residualLinear p n) := by rfl

/-- Fréchet differentiability of `reducedEntropy` at any point where all $p$ phase states are
$C^2$ for `uncurryPotential A`. -/
theorem hasFDerivAt_reducedEntropy {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n}
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x)) :
    HasFDerivAt (reducedEntropy A Vstar Nstar) (reducedEntropyFDeriv A Vstar Nstar x) x := by
  have hsum : HasFDerivAt
      (fun y : TvnReducedState p n ↦ ∑ k : Fin (p - 1), entropy A y.1 (y.2 k).1 (y.2 k).2)
      (∑ k : Fin (p - 1), (fderiv ℝ (uncurryPotential (entropy A)) (phaseState x k)).comp
        (phaseLinear p n k)) x := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hSk := ((contDiffAt_entropy (m := 1) (hAk k)).differentiableAt one_ne_zero).hasFDerivAt
    exact hSk.comp x (hasFDerivAt_phaseState k x)
  have hSr := ((contDiffAt_entropy (m := 1) hAr).differentiableAt one_ne_zero).hasFDerivAt
  have hres := hSr.comp x (hasFDerivAt_residualState Vstar Nstar x)
  change HasFDerivAt
    (fun y : TvnReducedState p n ↦
      ∑ k : Fin (p - 1), entropy A y.1 (y.2 k).1 (y.2 k).2 +
        entropy A y.1 (residualVolume Vstar y) (residualMoles Nstar y))
    (reducedEntropyFDeriv A Vstar Nstar x) x
  exact (hsum.fun_add hres).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [reducedEntropyFDeriv, residualState_def])

/-- Exact evaluation of `reducedEntropyFDeriv` at any increment `(dT, dX)`, exposing the Maxwell
cross-terms $\partial_T P$ and $\partial_T \mu_i$. -/
theorem reducedEntropyFDeriv_apply {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n} (hT : x.1 ≠ 0)
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x))
    (dT : ℝ) (dX : Fin (p - 1) → ℝ × (Fin n → ℝ)) :
    reducedEntropyFDeriv A Vstar Nstar x (dT, dX) =
      ((∑ k : Fin (p - 1), isochoricHeatCapacity A x.1 (x.2 k).1 (x.2 k).2 +
          isochoricHeatCapacity A x.1 (residualVolume Vstar x)
            (residualMoles Nstar x)) / x.1) * dT +
        ∑ k : Fin (p - 1),
          (deriv (fun t ↦ pressure A t (x.2 k).1 (x.2 k).2) x.1 -
            deriv (fun t ↦ pressure A t (residualVolume Vstar x) (residualMoles Nstar x)) x.1) *
            (dX k).1 +
        ∑ k : Fin (p - 1), ∑ i : Fin n,
          (-deriv (fun t ↦ chemicalPotential A i t (x.2 k).1 (x.2 k).2) x.1 +
            deriv (fun t ↦
              chemicalPotential A i t (residualVolume Vstar x) (residualMoles Nstar x)) x.1) *
            (dX k).2 i := by
  have hk_eq : ∀ k : Fin (p - 1), fderiv ℝ (uncurryPotential (entropy A)) (phaseState x k) =
      (deriv (fun t ↦ entropy A t (x.2 k).1 (x.2 k).2) x.1) •
        ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)) +
        ((deriv (fun t ↦ pressure A t (x.2 k).1 (x.2 k).2) x.1) •
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))) +
        ∑ i : Fin n, (-deriv (fun t ↦ chemicalPotential A i t (x.2 k).1 (x.2 k).2) x.1) •
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))) := fun k ↦
    (hasFDerivAt_entropy (hAk k)).fderiv
  have hr_eq : fderiv ℝ (uncurryPotential (entropy A)) (residualState Vstar Nstar x) =
      (deriv (fun t ↦ entropy A t (residualVolume Vstar x) (residualMoles Nstar x)) x.1) •
        ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)) +
        ((deriv (fun t ↦
          pressure A t (residualVolume Vstar x) (residualMoles Nstar x)) x.1) •
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))) +
        ∑ i : Fin n, (-deriv (fun t ↦
          chemicalPotential A i t (residualVolume Vstar x) (residualMoles Nstar x)) x.1) •
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))) :=
    (hasFDerivAt_entropy hAr).fderiv
  have hCv_k : ∀ k : Fin (p - 1),
      deriv (fun t ↦ entropy A t (x.2 k).1 (x.2 k).2) x.1 =
        isochoricHeatCapacity A x.1 (x.2 k).1 (x.2 k).2 / x.1 := fun k ↦ by
    rw [isochoricHeatCapacity_eq (hAk k)]; field_simp [hT]
  have hCv_r :
      deriv (fun t ↦ entropy A t (residualVolume Vstar x) (residualMoles Nstar x)) x.1 =
        isochoricHeatCapacity A x.1 (residualVolume Vstar x) (residualMoles Nstar x) / x.1 := by
    rw [isochoricHeatCapacity_eq hAr]; field_simp [hT]
  rw [reducedEntropyFDeriv, add_apply, sum_apply]
  simp only [ContinuousLinearMap.comp_apply, phaseLinear_apply, residualLinear_apply,
    hk_eq, hr_eq, add_apply, smul_apply, sum_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul, hCv_k, hCv_r]
  simp only [div_eq_mul_inv, sub_eq_add_neg, mul_neg, neg_mul, neg_neg, add_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  have hswap :
      (∑ i : Fin n, ∑ k : Fin (p - 1),
        deriv (fun t ↦ chemicalPotential A i t (residualVolume Vstar x)
          (residualMoles Nstar x)) x.1 * (dX k).2 i) =
      ∑ k : Fin (p - 1), ∑ i : Fin n,
        deriv (fun t ↦ chemicalPotential A i t (residualVolume Vstar x)
          (residualMoles Nstar x)) x.1 * (dX k).2 i :=
    Finset.sum_comm
  rw [hswap]
  ring

/-- Linear form giving the exact Fréchet derivative of `reducedEnergyConstraint A Ustar Vstar Nstar`
at `x`. -/
noncomputable def reducedEnergyFDeriv {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    TvnReducedState p n →L[ℝ] ℝ :=
  ∑ k : Fin (p - 1), (fderiv ℝ (uncurryPotential (internalEnergy A)) (phaseState x k)).comp
    (phaseLinear p n k) +
    (fderiv ℝ (uncurryPotential (internalEnergy A)) (residualState Vstar Nstar x)).comp
      (residualLinear p n)

/-- Definitional unfolding for `PaperLib.Thermodynamics.reducedEnergyFDeriv`. -/
theorem reducedEnergyFDeriv_def {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    reducedEnergyFDeriv A Vstar Nstar x =
      ∑ k : Fin (p - 1), (fderiv ℝ (uncurryPotential (internalEnergy A)) (phaseState x k)).comp
        (phaseLinear p n k) +
        (fderiv ℝ (uncurryPotential (internalEnergy A)) (residualState Vstar Nstar x)).comp
          (residualLinear p n) := by rfl

/-- Fréchet differentiability of `reducedEnergyConstraint` at any $C^2$ point. -/
theorem hasFDerivAt_reducedEnergyConstraint {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n}
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x)) :
    HasFDerivAt (reducedEnergyConstraint A Ustar Vstar Nstar)
      (reducedEnergyFDeriv A Vstar Nstar x) x := by
  have hsum : HasFDerivAt
      (fun y : TvnReducedState p n ↦ ∑ k : Fin (p - 1), internalEnergy A y.1 (y.2 k).1 (y.2 k).2)
      (∑ k : Fin (p - 1), (fderiv ℝ (uncurryPotential (internalEnergy A)) (phaseState x k)).comp
        (phaseLinear p n k)) x := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hUk := ((contDiffAt_internalEnergy (m := 1) (hAk k)).differentiableAt
      one_ne_zero).hasFDerivAt
    exact hUk.comp x (hasFDerivAt_phaseState k x)
  have hUr := ((contDiffAt_internalEnergy (m := 1) hAr).differentiableAt one_ne_zero).hasFDerivAt
  have hres := hUr.comp x (hasFDerivAt_residualState Vstar Nstar x)
  change HasFDerivAt
    (fun y : TvnReducedState p n ↦
      ∑ k : Fin (p - 1), internalEnergy A y.1 (y.2 k).1 (y.2 k).2 +
        internalEnergy A y.1 (residualVolume Vstar y) (residualMoles Nstar y) - Ustar)
    (reducedEnergyFDeriv A Vstar Nstar x) x
  exact ((hsum.fun_add hres).sub_const Ustar).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [reducedEnergyFDeriv, residualState_def])

/-- Exact evaluation of `reducedEnergyFDeriv` at `(dT, dX)`, exposing $C_v^{(k)}$,
$T \partial_T P^{(k)} - P^{(k)}$, and $\mu_i^{(k)} - T \partial_T \mu_i^{(k)}$. -/
theorem reducedEnergyFDeriv_apply {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n}
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x))
    (dT : ℝ) (dX : Fin (p - 1) → ℝ × (Fin n → ℝ)) :
    reducedEnergyFDeriv A Vstar Nstar x (dT, dX) =
      (∑ k : Fin (p - 1), isochoricHeatCapacity A x.1 (x.2 k).1 (x.2 k).2 +
          isochoricHeatCapacity A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) * dT +
        ∑ k : Fin (p - 1),
          ((x.1 * deriv (fun t ↦ pressure A t (x.2 k).1 (x.2 k).2) x.1 -
              pressure A x.1 (x.2 k).1 (x.2 k).2) -
            (x.1 * deriv (fun t ↦
              pressure A t (residualVolume Vstar x) (residualMoles Nstar x)) x.1 -
              pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x))) * (dX k).1 +
        ∑ k : Fin (p - 1), ∑ i : Fin n,
          ((chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2 -
              x.1 * deriv (fun t ↦ chemicalPotential A i t (x.2 k).1 (x.2 k).2) x.1) -
            (chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
              x.1 * deriv (fun t ↦
                chemicalPotential A i t (residualVolume Vstar x) (residualMoles Nstar x)) x.1)) *
            (dX k).2 i := by
  have hk_eq : ∀ k : Fin (p - 1),
      fderiv ℝ (uncurryPotential (internalEnergy A)) (phaseState x k) =
      (isochoricHeatCapacity A x.1 (x.2 k).1 (x.2 k).2) •
        ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)) +
        ((x.1 * deriv (fun t ↦ pressure A t (x.2 k).1 (x.2 k).2) x.1 -
          pressure A x.1 (x.2 k).1 (x.2 k).2) •
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))) +
        ∑ i : Fin n,
          (chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2 -
            x.1 * deriv (fun t ↦ chemicalPotential A i t (x.2 k).1 (x.2 k).2) x.1) •
            ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
              ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
                (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))) := fun k ↦
    (hasFDerivAt_internalEnergy (hAk k)).fderiv
  have hr_eq : fderiv ℝ (uncurryPotential (internalEnergy A)) (residualState Vstar Nstar x) =
      (isochoricHeatCapacity A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) •
        ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)) +
        ((x.1 * deriv (fun t ↦
          pressure A t (residualVolume Vstar x) (residualMoles Nstar x)) x.1 -
            pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) •
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))) +
        ∑ i : Fin n,
          (chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
            x.1 * deriv (fun t ↦
              chemicalPotential A i t (residualVolume Vstar x) (residualMoles Nstar x)) x.1) •
            ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
              ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
                (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))) :=
    (hasFDerivAt_internalEnergy hAr).fderiv
  rw [reducedEnergyFDeriv, add_apply, sum_apply]
  simp only [ContinuousLinearMap.comp_apply, phaseLinear_apply, residualLinear_apply,
    hk_eq, hr_eq, add_apply, smul_apply, sum_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp only [mul_neg, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum,
    Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  have hswap1 :
      (∑ i : Fin n, ∑ k : Fin (p - 1),
        chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) *
          (dX k).2 i) =
      ∑ k : Fin (p - 1), ∑ i : Fin n,
        chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) *
          (dX k).2 i :=
    Finset.sum_comm
  have hswap2 :
      (∑ i : Fin n, ∑ k : Fin (p - 1),
        x.1 * deriv (fun t ↦ chemicalPotential A i t (residualVolume Vstar x)
          (residualMoles Nstar x)) x.1 * (dX k).2 i) =
      ∑ k : Fin (p - 1), ∑ i : Fin n,
        x.1 * deriv (fun t ↦ chemicalPotential A i t (residualVolume Vstar x)
          (residualMoles Nstar x)) x.1 * (dX k).2 i :=
    Finset.sum_comm
  rw [hswap1, hswap2]
  ring

/-- Fréchet differentiability of the parametric KKT Lagrangian
$\mathbf{y} \mapsto \mathcal{L}_{\mathrm{KKT}}(\mathbf{y}, \lambda)$ at any $C^2$ point. -/
theorem hasFDerivAt_kktLagrangian {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n} (lam : ℝ)
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x)) :
    HasFDerivAt (fun y ↦ kktLagrangian A Ustar Vstar Nstar y lam)
      (reducedEntropyFDeriv A Vstar Nstar x + lam • reducedEnergyFDeriv A Vstar Nstar x) x := by
  change HasFDerivAt
    (fun y ↦ reducedEntropy A Vstar Nstar y + lam * reducedEnergyConstraint A Ustar Vstar Nstar y)
    (reducedEntropyFDeriv A Vstar Nstar x + lam • reducedEnergyFDeriv A Vstar Nstar x) x
  exact (hasFDerivAt_reducedEntropy hAk hAr).fun_add
    ((hasFDerivAt_reducedEnergyConstraint hAk hAr).const_smul lam)

/-- **Explicit Lagrange multiplier recovery**: any KKT stationary point
$\nabla_{\mathbf{x}} \mathcal{L}_{\mathrm{KKT}}(\mathbf{x}, \lambda) = 0$ with $T \neq 0$ and
nonzero total heat capacity $\sum_{k=1}^p C_v^{(k)} \neq 0$ forces $\lambda = -1 / T$. -/
theorem lagrangeMultiplier_eq_neg_inv_of_fderiv_kktLagrangian {p n : ℕ}
    {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ}
    {x : TvnReducedState p n} {lam : ℝ} (hT : x.1 ≠ 0)
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x))
    (hCv : (∑ k : Fin (p - 1), isochoricHeatCapacity A x.1 (x.2 k).1 (x.2 k).2 +
      isochoricHeatCapacity A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) ≠ 0)
    (hstat : fderiv ℝ (fun y ↦ kktLagrangian A Ustar Vstar Nstar y lam) x = 0) :
    lam = -1 / x.1 := by
  have hderiv := (hasFDerivAt_kktLagrangian (Ustar := Ustar) lam hAk hAr).fderiv
  rw [hstat] at hderiv
  have heval := congr_arg (fun φ : TvnReducedState p n →L[ℝ] ℝ ↦ φ (1, 0)) hderiv.symm
  simp only [zero_apply, add_apply, smul_apply, smul_eq_mul,
    reducedEntropyFDeriv_apply hT hAk hAr 1 0, reducedEnergyFDeriv_apply hAk hAr 1 0] at heval
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one,
    Finset.sum_const_zero, add_zero] at heval
  set Ctot := ∑ k : Fin (p - 1), isochoricHeatCapacity A x.1 (x.2 k).1 (x.2 k).2 +
    isochoricHeatCapacity A x.1 (residualVolume Vstar x) (residualMoles Nstar x)
  have hfac : (1 / x.1 + lam) * Ctot = 0 := by
    have : Ctot / x.1 + lam * Ctot = (1 / x.1 + lam) * Ctot := by ring
    linarith [heval]
  rcases mul_eq_zero.mp hfac with h0 | hC0
  · rw [eq_neg_of_add_eq_zero_right h0, neg_div]
  · exact absurd hC0 hCv

/-- Exact Fréchet derivative linear map of both $\mathcal{L}_{S\mathcal{C}}$ and
$\mathcal{L}_{A\mathcal{C}}$ at `x` (when $T \neq 0$), exhibiting complete cancellation of all
temperature partial derivatives $\partial_T P$ and $\partial_T \mu_i$. -/
noncomputable def simplifiedLagrangianFDeriv {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) :
    TvnReducedState p n →L[ℝ] ℝ :=
  (reducedEnergyConstraint A Ustar Vstar Nstar x / x.1 ^ 2) •
      ContinuousLinearMap.fst ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ)) +
    ∑ k : Fin (p - 1),
      ((pressure A x.1 (x.2 k).1 (x.2 k).2 -
          pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) / x.1) •
        ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
          ((ContinuousLinearMap.proj k).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ))))) +
    ∑ k : Fin (p - 1), ∑ i : Fin n,
      ((chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
          chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2) / x.1) •
        ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
            ((ContinuousLinearMap.proj k).comp
              (ContinuousLinearMap.snd ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ))))))

@[simp]
theorem simplifiedLagrangianFDeriv_apply {p n : ℕ} (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ustar Vstar : ℝ) (Nstar : Fin n → ℝ) (x : TvnReducedState p n) (dT : ℝ)
    (dX : Fin (p - 1) → ℝ × (Fin n → ℝ)) :
    simplifiedLagrangianFDeriv A Ustar Vstar Nstar x (dT, dX) =
      (reducedEnergyConstraint A Ustar Vstar Nstar x / x.1 ^ 2) * dT +
        ∑ k : Fin (p - 1),
          ((pressure A x.1 (x.2 k).1 (x.2 k).2 -
            pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) / x.1) * (dX k).1 +
        ∑ k : Fin (p - 1), ∑ i : Fin n,
          ((chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
            chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2) / x.1) * (dX k).2 i := by
  simp [simplifiedLagrangianFDeriv, smul_eq_mul, mul_comm]

/-- Fréchet differentiability of the entropy-based Lagrangian $\mathcal{L}_{S\mathcal{C}}$
at any $C^2$ point with $T \neq 0$, yielding `simplifiedLagrangianFDeriv`. -/
theorem hasFDerivAt_entropyLagrangian {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n} (hT : x.1 ≠ 0)
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x)) :
    HasFDerivAt (entropyLagrangian A Ustar Vstar Nstar)
      (simplifiedLagrangianFDeriv A Ustar Vstar Nstar x) x := by
  have hS := hasFDerivAt_reducedEntropy hAk hAr
  have hC := hasFDerivAt_reducedEnergyConstraint (Ustar := Ustar) hAk hAr
  have hTinv : HasFDerivAt (fun y : TvnReducedState p n ↦ 1 / y.1)
      ((-1 / x.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ))) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / t) (-1 / x.1 ^ 2) x.1 := by
      have := (hasDerivAt_const x.1 (1 : ℝ)).fun_div (hasDerivAt_id' x.1) hT
      convert this using 1; ring
    have hf := hd.hasFDerivAt.comp x
      (ContinuousLinearMap.fst ℝ ℝ (Fin (p - 1) → ℝ × (Fin n → ℝ))).hasFDerivAt
    refine hf.congr_fderiv (ContinuousLinearMap.ext fun ⟨dT, dX⟩ ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hprod := hTinv.fun_mul hC
  have hdiff := hS.fun_sub hprod
  refine hdiff.congr_fderiv (ContinuousLinearMap.ext fun ⟨dT, dX⟩ ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
    reducedEntropyFDeriv_apply hT hAk hAr dT dX, reducedEnergyFDeriv_apply hAk hAr dT dX,
    simplifiedLagrangianFDeriv_apply]
  have hdivT : ∀ k : Fin (p - 1),
      (pressure A x.1 (x.2 k).1 (x.2 k).2 -
        pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) / x.1 * (dX k).1 =
      (deriv (fun t ↦ pressure A t (x.2 k).1 (x.2 k).2) x.1 -
        deriv (fun t ↦ pressure A t (residualVolume Vstar x) (residualMoles Nstar x)) x.1) *
          (dX k).1 -
      (1 / x.1) * (((x.1 * deriv (fun t ↦ pressure A t (x.2 k).1 (x.2 k).2) x.1 -
          pressure A x.1 (x.2 k).1 (x.2 k).2) -
        (x.1 * deriv (fun t ↦
          pressure A t (residualVolume Vstar x) (residualMoles Nstar x)) x.1 -
          pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x))) * (dX k).1) := by
    intro k; field_simp [hT]; ring
  have hdivM : ∀ (k : Fin (p - 1)) (i : Fin n),
      (chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
        chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2) / x.1 * (dX k).2 i =
      (-deriv (fun t ↦ chemicalPotential A i t (x.2 k).1 (x.2 k).2) x.1 +
        deriv (fun t ↦ chemicalPotential A i t (residualVolume Vstar x)
          (residualMoles Nstar x)) x.1) * (dX k).2 i -
      (1 / x.1) * (((chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2 -
          x.1 * deriv (fun t ↦ chemicalPotential A i t (x.2 k).1 (x.2 k).2) x.1) -
        (chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
          x.1 * deriv (fun t ↦ chemicalPotential A i t (residualVolume Vstar x)
            (residualMoles Nstar x)) x.1)) * (dX k).2 i) := by
    intro k i; field_simp [hT]; ring
  simp_rw [hdivT, hdivM, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp [hT]
  ring

/-- Fréchet differentiability of the Helmholtz-based Lagrangian $\mathcal{L}_{A\mathcal{C}}$
at any $C^2$ point with $T \neq 0$, yielding the same derivative `simplifiedLagrangianFDeriv`. -/
theorem hasFDerivAt_helmholtzLagrangian {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n} (hT : x.1 ≠ 0)
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x)) :
    HasFDerivAt (helmholtzLagrangian A Ustar Vstar Nstar)
      (simplifiedLagrangianFDeriv A Ustar Vstar Nstar x) x := by
  refine (hasFDerivAt_entropyLagrangian hT hAk hAr).congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : TvnReducedState p n | y.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  filter_upwards [hopen.mem_nhds hT] with y hy
  exact (entropyLagrangian_eq_helmholtzLagrangian A Ustar Vstar Nstar hy).symm

/-- **Thermodynamic equilibrium characterization**: at any $C^2$ point $\mathbf{x}$ with
$T \neq 0$, $\nabla_{\mathbf{x}} \mathcal{L}_{A\mathcal{C}}(\mathbf{x}) = 0$ holds iff
$\mathcal{C}(\mathbf{x}) = 0$, $P^{(k)} = P^{(\xi)}$ for every $k$, and
$\mu_i^{(k)} = \mu_i^{(\xi)}$ for every $k, i$. -/
theorem fderiv_helmholtzLagrangian_eq_zero_iff {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n} (hT : x.1 ≠ 0)
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x)) :
    fderiv ℝ (helmholtzLagrangian A Ustar Vstar Nstar) x = 0 ↔
      reducedEnergyConstraint A Ustar Vstar Nstar x = 0 ∧
        (∀ k : Fin (p - 1),
          pressure A x.1 (x.2 k).1 (x.2 k).2 =
            pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) ∧
        (∀ k : Fin (p - 1), ∀ i : Fin n,
          chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2 =
            chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x)) := by
  rw [(hasFDerivAt_helmholtzLagrangian hT hAk hAr).fderiv]
  constructor
  · intro h0
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congr_arg (fun φ : TvnReducedState p n →L[ℝ] ℝ ↦ φ (1, 0)) h0
      simp only [zero_apply, simplifiedLagrangianFDeriv_apply, Pi.zero_apply, Prod.fst_zero,
        Prod.snd_zero, mul_zero, mul_one, Finset.sum_const_zero, add_zero] at h1
      exact (div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 hT)
    · intro k
      have hk := congr_arg (fun φ : TvnReducedState p n →L[ℝ] ℝ ↦
        φ (0, Pi.single k ((1 : ℝ), (0 : Fin n → ℝ)))) h0
      simp only [zero_apply, simplifiedLagrangianFDeriv_apply, mul_zero, zero_add,
        Pi.single_apply, apply_ite Prod.fst, Prod.fst_zero, apply_ite Prod.snd, Prod.snd_zero,
        Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero] at hk
      have hV : ∑ l : Fin (p - 1),
          ((pressure A x.1 (x.2 l).1 (x.2 l).2 -
            pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) / x.1) *
            (if l = k then (1 : ℝ) else 0) =
          (pressure A x.1 (x.2 k).1 (x.2 k).2 -
            pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) / x.1 := by
        simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      rw [hV] at hk
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hk).resolve_right hT)
    · intro k i
      have hki := congr_arg (fun φ : TvnReducedState p n →L[ℝ] ℝ ↦
        φ (0, Pi.single k ((0 : ℝ), (Pi.single i (1 : ℝ) : Fin n → ℝ)))) h0
      simp only [zero_apply, simplifiedLagrangianFDeriv_apply, mul_zero, zero_add,
        Pi.single_apply, apply_ite Prod.fst, Prod.fst_zero, ite_self,
        Finset.sum_const_zero] at hki
      have hM : ∑ l : Fin (p - 1), ∑ j : Fin n,
          ((chemicalPotential A j x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
            chemicalPotential A j x.1 (x.2 l).1 (x.2 l).2) / x.1) *
            ((if l = k then ((0 : ℝ), (Pi.single i (1 : ℝ) : Fin n → ℝ))
              else (0 : ℝ × (Fin n → ℝ))).2 j) =
          (chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
            chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2) / x.1 := by
        have hinner : ∀ l : Fin (p - 1), ∑ j : Fin n,
            ((chemicalPotential A j x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
              chemicalPotential A j x.1 (x.2 l).1 (x.2 l).2) / x.1) *
              ((if l = k then ((0 : ℝ), (Pi.single i (1 : ℝ) : Fin n → ℝ))
                else (0 : ℝ × (Fin n → ℝ))).2 j) =
            if l = k then
              (chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x) -
                chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2) / x.1
            else 0 := fun l ↦ by
          by_cases hlk : l = k
          · subst hlk
            simp [Pi.single_apply]
          · simp [hlk]
        simp [hinner]
      rw [hM] at hki
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hki).resolve_right hT)).symm
  · rintro ⟨hC, hP, hμ⟩
    refine ContinuousLinearMap.ext fun ⟨dT, dX⟩ ↦ ?_
    simp [simplifiedLagrangianFDeriv_apply, hC, hP, hμ]

/-- Identical equilibrium characterization for the entropy-based Lagrangian
$\mathcal{L}_{S\mathcal{C}}$. -/
theorem fderiv_entropyLagrangian_eq_zero_iff {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n} (hT : x.1 ≠ 0)
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x)) :
    fderiv ℝ (entropyLagrangian A Ustar Vstar Nstar) x = 0 ↔
      reducedEnergyConstraint A Ustar Vstar Nstar x = 0 ∧
        (∀ k : Fin (p - 1),
          pressure A x.1 (x.2 k).1 (x.2 k).2 =
            pressure A x.1 (residualVolume Vstar x) (residualMoles Nstar x)) ∧
        (∀ k : Fin (p - 1), ∀ i : Fin n,
          chemicalPotential A i x.1 (x.2 k).1 (x.2 k).2 =
            chemicalPotential A i x.1 (residualVolume Vstar x) (residualMoles Nstar x)) := by
  rw [(hasFDerivAt_entropyLagrangian hT hAk hAr).fderiv,
    ← (hasFDerivAt_helmholtzLagrangian hT hAk hAr).fderiv]
  exact fderiv_helmholtzLagrangian_eq_zero_iff hT hAk hAr

/-- Second-order Schwarz Hessian symmetry of the Helmholtz-based Lagrangian
$\mathcal{L}_{A\mathcal{C}}$ at any $C^2$ point with $T \neq 0$. -/
theorem isSymmSndFDerivAt_helmholtzLagrangian {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n} (hT : x.1 ≠ 0)
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x)) :
    IsSymmSndFDerivAt ℝ (helmholtzLagrangian A Ustar Vstar Nstar) x := by
  have hsum : ContDiffAt ℝ 2
      (fun y : TvnReducedState p n ↦
        ∑ k : Fin (p - 1), A y.1 (y.2 k).1 (y.2 k).2) x :=
    ContDiffAt.sum fun k _ ↦ (hAk k).comp x (contDiffAt_phaseState k x)
  have hres : ContDiffAt ℝ 2
      (fun y : TvnReducedState p n ↦ A y.1 (residualVolume Vstar y) (residualMoles Nstar y)) x :=
    hAr.comp x (contDiffAt_residualState Vstar Nstar x)
  have hdiv : ContDiffAt ℝ 2 (helmholtzLagrangian A Ustar Vstar Nstar) x := by
    change ContDiffAt ℝ 2
      (fun y : TvnReducedState p n ↦
        (Ustar - (∑ k : Fin (p - 1), A y.1 (y.2 k).1 (y.2 k).2 +
          A y.1 (residualVolume Vstar y) (residualMoles Nstar y))) / y.1) x
    exact (contDiffAt_const.sub (hsum.add hres)).div contDiffAt_fst hT
  exact hdiv.isSymmSndFDerivAt (by simp)

/-- Second-order Schwarz Hessian symmetry of the entropy-based Lagrangian
$\mathcal{L}_{S\mathcal{C}}$ at any $C^2$ point with $T \neq 0$. -/
theorem isSymmSndFDerivAt_entropyLagrangian {p n : ℕ} {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ustar Vstar : ℝ} {Nstar : Fin n → ℝ} {x : TvnReducedState p n} (hT : x.1 ≠ 0)
    (hAk : ∀ k : Fin (p - 1), ContDiffAt ℝ 2 (uncurryPotential A) (phaseState x k))
    (hAr : ContDiffAt ℝ 2 (uncurryPotential A) (residualState Vstar Nstar x)) :
    IsSymmSndFDerivAt ℝ (entropyLagrangian A Ustar Vstar Nstar) x := by
  have hev : entropyLagrangian A Ustar Vstar Nstar =ᶠ[𝓝 x]
      helmholtzLagrangian A Ustar Vstar Nstar := by
    have hopen : IsOpen {y : TvnReducedState p n | y.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    filter_upwards [hopen.mem_nhds hT] with y hy
    exact entropyLagrangian_eq_helmholtzLagrangian A Ustar Vstar Nstar hy
  have hfeq : fderiv ℝ (fderiv ℝ (entropyLagrangian A Ustar Vstar Nstar)) x =
      fderiv ℝ (fderiv ℝ (helmholtzLagrangian A Ustar Vstar Nstar)) x :=
    hev.fderiv.fderiv_eq
  intro v w
  rw [hfeq]
  exact isSymmSndFDerivAt_helmholtzLagrangian hT hAk hAr v w

end GradientsAndEquivalence

end PaperLib.Thermodynamics
