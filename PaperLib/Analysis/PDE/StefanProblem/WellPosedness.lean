module

public import PaperLib.Analysis.PDE.StefanProblem.Defs

import PaperLib.Analysis.PDE.StefanProblem.Conservation
import PaperLib.Analysis.PDE.StefanProblem.MaximumPrinciple
import PaperLib.Analysis.PDE.StefanProblem.OnePhaseBridge
import PaperLib.Analysis.PDE.StefanProblem.TwoPhaseExistence
import PaperLib.Analysis.PDE.StefanProblem.TwoPhaseUniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Classical Well-Posedness, Stationary Base Cases, and Hypothesis Sharpness

Global classical existence and uniqueness theorems, ergonomic well-posedness corollaries,
stationary equilibrium base cases, and hypothesis-sharpness counterexamples for the
one-dimensional classical one-phase and two-phase Stefan free-boundary problems under standard
Lean axioms:
1. Canonical one-phase global classical existence and uniqueness on the physical domain
   (`StefanProblem.cannon_friedman_onePhaseStefan_wellPosedness`) under `C^1([0, s₀])` super-melting
   compatible initial data and nonnegative bounded piecewise-continuous boundary heat flux, together
   with ergonomic existence, super-melting positivity, interface monotonicity, cumulative enthalpy
   upper bound, uniqueness, and continuous-flux (`J = ∅`) corollaries.
2. Canonical Cannon–Primicerio two-phase global classical well-posedness and phase validity inside
   `(0, L)` (`StefanProblem.cannon_primicerio_twoPhaseStefan_wellPosedness`) under liquid and solid
   exponential initial barriers, nonnegative continuous bounded boundary fluxes, Cannon–Primicerio
   `γ / 4` smallness, and global enthalpy containment in `(0, γ * L)`, together with existence and
   uniqueness corollaries.
3. Stationary equilibrium base cases: full global existence and physical-domain uniqueness for the
   one-phase isothermal stationary equilibrium
   (`StefanProblem.exists_unique_isOnePhaseClassicalSol_stationary_baseCase`) and explicit joint
   inhabitation and global classical solution for the full Cannon–Primicerio hypothesis bundle on a
   two-phase slab (`StefanProblem.exists_cannonPrimicerio_stationary_baseCase`).
4. Hypothesis-sharpness counterexamples: vacuity of the solid-phase exponential initial barrier if
   the negative sign in `-L * η_s * α_s⁻¹ * (x - s₀)` is omitted
   (`StefanProblem.solid_initial_barrier_vacuous_without_neg_sign`), refutation of global
   super-melting positivity when `T₀` drops below `T_m` on `[0, s₀]`
   (`StefanProblem.not_onePhase_superMelting_of_submelting_init`), and impossibility of a one-phase
   classical solution when `s₀ ≤ 0` (`StefanProblem.not_isOnePhaseClassicalSol_of_nonpos_s₀`).

## Main results

* `StefanProblem.cannon_friedman_onePhaseStefan_wellPosedness`
* `StefanProblem.exists_isOnePhaseClassicalSol`
* `StefanProblem.isOnePhaseClassicalSol_unique`
* `StefanProblem.exists_isOnePhaseClassicalSol_continuousFlux`
* `StefanProblem.cannon_primicerio_twoPhaseStefan_wellPosedness`
* `StefanProblem.exists_isTwoPhaseClassicalSol_cannonPrimicerio`
* `StefanProblem.isTwoPhaseClassicalSol_unique_cannonPrimicerio`
* `StefanProblem.exists_unique_isOnePhaseClassicalSol_stationary_baseCase`
* `StefanProblem.exists_cannonPrimicerio_stationary_baseCase`
* `StefanProblem.solid_initial_barrier_vacuous_without_neg_sign`
* `StefanProblem.not_onePhase_superMelting_of_submelting_init`
* `StefanProblem.not_isOnePhaseClassicalSol_of_nonpos_s₀`

## References

* J. R. Cannon, *The One-Dimensional Heat Equation*, Encyclopedia of Mathematics and its
  Applications, Vol. 23, Addison-Wesley, 1984, Ch. 17, Theorems 17.3.1–17.3.2.
* J. R. Cannon and M. Primicerio, *A two phase Stefan problem with flux boundary conditions*,
  Ann. Mat. Pura Appl. (4) **88** (1971), 193–205.
* A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  J. Math. Anal. Appl. **57** (1977), 694–723.
* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Ch. 8.
* S. C. Gupta, *The Classical Stefan Problem*, 2nd ed., Elsevier, 2017, Ch. 3.
* D. Kinderlehrer and L. Nirenberg, *Regularity in free boundary problems*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **4** (1977), 373–437.
-/

public section

open Set

namespace StefanProblem

/-! ### 1. One-Phase Global Classical Well-Posedness and Corollaries -/

section OnePhaseWellPosedness

/-- **One-phase Stefan global classical existence and uniqueness** (Cannon 1984, *The
One-Dimensional Heat Equation*, Ch. 17, Theorems 17.3.1–17.3.2; Friedman 1964, *Partial
Differential Equations of Parabolic Type*, Ch. 8; Gupta 2017, *The Classical Stefan Problem*, Ch. 3;
Kinderlehrer–Nirenberg 1977, *Ann. Scuola Norm. Sup. Pisa Cl. Sci.* (4) 4, 373–437): for any
one-phase material `M`, initial interface position `0 < s₀`, initial temperature `T₀ ∈ C¹([0, s₀])`
satisfying `T_m ≤ T₀` on `[0, s₀]` and `T₀(s₀) = T_m`, and nonnegative bounded
piecewise-continuous boundary heat flux `q_c` with jump set `J`, there exists a global classical
solution `(T, s)` of the 1D one-phase Stefan problem on `[0, ∞)` that is unique on `[0, ∞)` and
`[0, s(t)]`. -/
theorem cannon_friedman_onePhaseStefan_wellPosedness
    (M : OnePhaseMaterial) {s₀ : ℝ} (hs₀ : 0 < s₀) {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    (hT₀_c1 : ContDiffOn ℝ 1 T₀ (Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Icc 0 s₀, M.meltingTemp ≤ T₀ x)
    (hT₀_s₀ : T₀ s₀ = M.meltingTemp)
    (hqc_flux : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqc_nonneg : ∀ t ≥ 0, 0 ≤ q_c t) :
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseClassicalSol M s₀ T₀ q_c J T s ∧
      ∀ (T' : ℝ → ℝ → ℝ) (s' : ℝ → ℝ),
        IsOnePhaseClassicalSol M s₀ T₀ q_c J T' s' →
        (∀ t ≥ 0, s' t = s t) ∧
        (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), T' x t = T x t) :=
  PaperLib.StefanProblem.onePhase_wellPosedness_proof M hs₀ hT₀_c1 hT₀_ge hT₀_s₀ hqc_flux hqc_nonneg

private theorem onePhase_apriori_bounds_of_sol
    {M : OnePhaseMaterial} {s₀ : ℝ} {T₀ q_c : ℝ → ℝ} {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hT₀_ge : ∀ x ∈ Icc 0 s₀, M.meltingTemp ≤ T₀ x)
    (hqc_flux : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqc_nonneg : ∀ t ≥ 0, 0 ≤ q_c t) :
    (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), M.meltingTemp ≤ T x t) ∧
      (∀ t ∈ Ioi 0 \ J, 0 ≤ deriv s t) ∧
      (∀ t ≥ 0, s₀ ≤ s t ∧
        s t ≤ s₀ + (M.stefanCoeff / M.thermalDiffusivity) *
            (∫ x in (0 : ℝ)..s₀, (T₀ x - M.meltingTemp)) +
          (M.stefanCoeff / M.conductivity) * (∫ τ in (0 : ℝ)..t, q_c τ)) := by
  obtain ⟨hge, hderiv, hmono⟩ :=
    onePhase_superMelting_and_interface_monotone hsol hqc_flux.jump_locally_finite hT₀_ge
      (fun t ht ↦ hqc_nonneg t ht.1.le)
  refine ⟨hge, fun t ht ↦ (hderiv t ht).2, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [← hsol.interface_init]
    exact hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  · have hbal := onePhase_enthalpy_balance hsol hqc_flux ht
    rw [onePhaseEnthalpy_def, onePhaseEnthalpy_def] at hbal
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), (T x t - M.meltingTemp) :=
      intervalIntegral.integral_nonneg (hsol.interface_pos t ht).le fun x hx ↦
        sub_nonneg.mpr (hge t ht x hx)
    have htherm_nn : 0 ≤ (M.conductivity / M.thermalDiffusivity) *
        (∫ x in (0 : ℝ)..(s t), (T x t - M.meltingTemp)) :=
      mul_nonneg M.conductivity_div_thermalDiffusivity_pos.le hint_nn
    have hle_lat : (M.conductivity / M.stefanCoeff) * s t ≤
        (M.conductivity / M.stefanCoeff) * s₀ +
          (M.conductivity / M.thermalDiffusivity) *
            (∫ x in (0 : ℝ)..s₀, (T₀ x - M.meltingTemp)) +
          (∫ τ in (0 : ℝ)..t, q_c τ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle_lat
      (div_pos M.stefanCoeff_pos M.conductivity_pos).le
    have hk := M.conductivity_ne_zero
    have hβ := M.stefanCoeff_ne_zero
    have hα := M.thermalDiffusivity_ne_zero
    have hlhs : (M.stefanCoeff / M.conductivity) *
        ((M.conductivity / M.stefanCoeff) * s t) = s t := by field_simp
    have hrhs : (M.stefanCoeff / M.conductivity) *
        ((M.conductivity / M.stefanCoeff) * s₀ +
          (M.conductivity / M.thermalDiffusivity) *
            (∫ x in (0 : ℝ)..s₀, (T₀ x - M.meltingTemp)) +
          (∫ τ in (0 : ℝ)..t, q_c τ)) =
        s₀ + (M.stefanCoeff / M.thermalDiffusivity) *
            (∫ x in (0 : ℝ)..s₀, (T₀ x - M.meltingTemp)) +
          (M.stefanCoeff / M.conductivity) * (∫ τ in (0 : ℝ)..t, q_c τ) := by
      field_simp
    linarith

/-- Global classical existence, super-melting positivity, interface monotonicity, and cumulative
enthalpy interface bound for the 1D one-phase Stefan problem under `C¹([0, s₀])` compatible
super-melting initial data and nonnegative bounded piecewise-continuous boundary flux. -/
theorem exists_isOnePhaseClassicalSol
    (M : OnePhaseMaterial) {s₀ : ℝ} (hs₀ : 0 < s₀) {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    (hT₀_c1 : ContDiffOn ℝ 1 T₀ (Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Icc 0 s₀, M.meltingTemp ≤ T₀ x)
    (hT₀_s₀ : T₀ s₀ = M.meltingTemp)
    (hqc_flux : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqc_nonneg : ∀ t ≥ 0, 0 ≤ q_c t) :
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseClassicalSol M s₀ T₀ q_c J T s ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), M.meltingTemp ≤ T x t) ∧
      (∀ t ∈ Ioi 0 \ J, 0 ≤ deriv s t) ∧
      (∀ t ≥ 0, s₀ ≤ s t ∧
        s t ≤ s₀ + (M.stefanCoeff / M.thermalDiffusivity) *
            (∫ x in (0 : ℝ)..s₀, (T₀ x - M.meltingTemp)) +
          (M.stefanCoeff / M.conductivity) * (∫ τ in (0 : ℝ)..t, q_c τ)) := by
  obtain ⟨T, s, hsol, -⟩ :=
    cannon_friedman_onePhaseStefan_wellPosedness M hs₀ hT₀_c1 hT₀_ge hT₀_s₀ hqc_flux hqc_nonneg
  obtain ⟨hge, hvel, hbd⟩ := onePhase_apriori_bounds_of_sol hsol hT₀_ge hqc_flux hqc_nonneg
  exact ⟨T, s, hsol, hge, hvel, hbd⟩

/-- Physical-domain uniqueness for classical solutions of the 1D one-phase Stefan problem: any two
classical solutions for the same `C¹([0, s₀])` compatible super-melting initial profile and
nonnegative bounded piecewise-continuous boundary flux have identical interfaces on `[0, ∞)` and
identical temperatures on `[0, s₁(t)]` for all `t ≥ 0`. -/
theorem isOnePhaseClassicalSol_unique
    (M : OnePhaseMaterial) {s₀ : ℝ} (hs₀ : 0 < s₀) {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    (hT₀_c1 : ContDiffOn ℝ 1 T₀ (Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Icc 0 s₀, M.meltingTemp ≤ T₀ x)
    (hT₀_s₀ : T₀ s₀ = M.meltingTemp)
    (hqc_flux : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqc_nonneg : ∀ t ≥ 0, 0 ≤ q_c t)
    {T₁ T₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hsol₁ : IsOnePhaseClassicalSol M s₀ T₀ q_c J T₁ s₁)
    (hsol₂ : IsOnePhaseClassicalSol M s₀ T₀ q_c J T₂ s₂) :
    (∀ t ≥ 0, s₁ t = s₂ t) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 (s₁ t), T₁ x t = T₂ x t) := by
  obtain ⟨T, s, -, huniq⟩ :=
    cannon_friedman_onePhaseStefan_wellPosedness M hs₀ hT₀_c1 hT₀_ge hT₀_s₀ hqc_flux hqc_nonneg
  obtain ⟨hs₁, hT₁⟩ := huniq T₁ s₁ hsol₁
  obtain ⟨hs₂, hT₂⟩ := huniq T₂ s₂ hsol₂
  refine ⟨fun t ht ↦ (hs₁ t ht).trans (hs₂ t ht).symm, fun t ht x hx ↦ ?_⟩
  have hx' : x ∈ Icc 0 (s t) := by rwa [← hs₁ t ht]
  exact (hT₁ t ht x hx').trans (hT₂ t ht x hx').symm

/-- Jump-free (`J = ∅`) specialization of one-phase global classical well-posedness when the
nonnegative boundary heat flux `q_c` is continuous and uniformly bounded on `[0, ∞)`. -/
theorem exists_isOnePhaseClassicalSol_continuousFlux
    (M : OnePhaseMaterial) {s₀ : ℝ} (hs₀ : 0 < s₀) {T₀ q_c : ℝ → ℝ}
    (hT₀_c1 : ContDiffOn ℝ 1 T₀ (Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Icc 0 s₀, M.meltingTemp ≤ T₀ x)
    (hT₀_s₀ : T₀ s₀ = M.meltingTemp)
    (hqc_cont : ContinuousOn q_c (Ici 0))
    (hqc_bdd : ∃ B, ∀ t ≥ 0, |q_c t| ≤ B)
    (hqc_nonneg : ∀ t ≥ 0, 0 ≤ q_c t) :
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseClassicalSol M s₀ T₀ q_c ∅ T s ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), M.meltingTemp ≤ T x t) ∧
      (∀ t > 0, 0 ≤ deriv s t) ∧
      (∀ t ≥ 0, s₀ ≤ s t ∧
        s t ≤ s₀ + (M.stefanCoeff / M.thermalDiffusivity) *
            (∫ x in (0 : ℝ)..s₀, (T₀ x - M.meltingTemp)) +
          (M.stefanCoeff / M.conductivity) * (∫ τ in (0 : ℝ)..t, q_c τ)) ∧
      ∀ (T' : ℝ → ℝ → ℝ) (s' : ℝ → ℝ),
        IsOnePhaseClassicalSol M s₀ T₀ q_c ∅ T' s' →
        (∀ t ≥ 0, s' t = s t) ∧
        (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), T' x t = T x t) := by
  obtain ⟨B, hB⟩ := hqc_bdd
  have hflux : IsBoundedPiecewiseContinuousFlux q_c ∅ :=
    IsBoundedPiecewiseContinuousFlux.of_continuousOn_bounded hqc_cont
      ⟨max B 0, le_max_right B 0, fun t ht ↦ (hB t ht).trans (le_max_left B 0)⟩
  obtain ⟨T, s, hsol, huniq⟩ :=
    cannon_friedman_onePhaseStefan_wellPosedness M hs₀ hT₀_c1 hT₀_ge hT₀_s₀ hflux hqc_nonneg
  obtain ⟨hge, hvel, hbd⟩ := onePhase_apriori_bounds_of_sol hsol hT₀_ge hflux hqc_nonneg
  exact ⟨T, s, hsol, hge, fun t ht ↦ hvel t ⟨ht, notMem_empty t⟩, hbd, huniq⟩

end OnePhaseWellPosedness

/-! ### 2. Cannon–Primicerio Two-Phase Global Well-Posedness and Corollaries -/

section TwoPhaseWellPosedness

/-- **Cannon–Primicerio two-phase global classical well-posedness**
(Cannon–Primicerio 1971, *Ann. Mat. Pura Appl.* 88, 193–205, Theorems 1 and 4; Fasano–Primicerio
1977, *J. Math. Anal. Appl.* 57, 694–723): for any two-phase material `M`, initial interface
`s₀ ∈ (0, L)`, continuous initial liquid and solid temperatures `Tl₀` on `[0, s₀]` and `Ts₀` on
`[s₀, L]` matching `T_m` at `s₀` and satisfying exponential barriers with parameters
`TlBar, TsBar, ηl, ηs > 0`, and continuous boundary fluxes `0 ≤ q_c ≤ qcBar` and `0 ≤ q_f ≤ qfBar`
(`qcBar, qfBar > 0`) satisfying the Cannon–Primicerio `γ / 4` smallness condition and the global
enthalpy containment `0 < γ * s_∞ + ∫ τ in 0..t, (q_c τ - q_f τ) < γ * L` for all `t ≥ 0`, there
exists a global classical solution `(Tl, Ts, s)` of the 1D two-phase Stefan problem on `[0, ∞)`
inside `(0, L)` with empty jump set `∅` that is unique on `[0, ∞)`, `[0, s(t)]`, and
`[s(t), L]`. -/
theorem cannon_primicerio_twoPhaseStefan_wellPosedness
    (M : TwoPhaseMaterial) {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hs₀ : s₀ ∈ Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Icc s₀ M.domainLength))
    (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar)
    (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hTl₀_barrier : ∀ x ∈ Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_cont : ContinuousOn q_c (Ici 0))
    (hqf_cont : ContinuousOn q_f (Ici 0))
    (hqcBar : 0 < qcBar) (hqfBar : 0 < qfBar)
    (hqc_bounds : ∀ t ≥ 0, q_c t ∈ Icc 0 qcBar)
    (hqf_bounds : ∀ t ≥ 0, q_f t ∈ Icc 0 qfBar)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    (henthalpy :
      let s_inf := s₀ +
        (M.liquidConductivity / (M.liquidDiffusivity * M.latentHeatVol)) *
          (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) +
        (M.solidConductivity / (M.solidDiffusivity * M.latentHeatVol)) *
          (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp))
      ∀ t ≥ 0,
        M.latentHeatVol * s_inf + ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈
          Ioo 0 (M.latentHeatVol * M.domainLength)) :
    ∃ (Tl Ts : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl Ts s ∧
      ∀ (Tl' Ts' : ℝ → ℝ → ℝ) (s' : ℝ → ℝ),
        IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl' Ts' s' →
        (∀ t ≥ 0, s' t = s t) ∧
        (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), Tl' x t = Tl x t) ∧
        (∀ t ≥ 0, ∀ x ∈ Icc (s t) M.domainLength, Ts' x t = Ts x t) := by
  obtain ⟨Tl, Ts, s, hsol⟩ :=
    PaperLib.StefanProblem.exists_twoPhaseClassicalSol_cannonPrimicerio_proof M hs₀ hTl₀_cont
      hTs₀_cont hTl₀_s₀ hTs₀_s₀ hTlBar hTsBar hηl hηs hTl₀_barrier hTs₀_barrier hqc_cont hqf_cont
      hqcBar hqfBar hqc_bounds hqf_bounds hsmall henthalpy
  refine ⟨Tl, Ts, s, hsol, fun Tl' Ts' s' hsol' ↦ ?_⟩
  obtain ⟨hs_eq, hTl_eq, hTs_eq⟩ :=
    PaperLib.StefanProblem.twoPhaseClassicalSol_unique_of_horizon_exists M hs₀ hTl₀_cont hTs₀_cont
      hTl₀_s₀ hTlBar hTsBar hηl hηs hTl₀_barrier hTs₀_barrier hqc_cont hqf_cont
      (fun t ht ↦ (hqc_bounds t ht).1) (fun t ht ↦ (hqf_bounds t ht).1) henthalpy
      (fun T hT s₀' Tl₀' Ts₀' hs₀' hTl₀' hTs₀' hTl₀s' hTs₀s' hTl₀b' hTs₀b' hE' ↦
        PaperLib.StefanProblem.exists_twoPhaseHorizonSol_cannonPrimicerio hT hs₀' hTl₀' hTs₀'
          hTl₀s' hTs₀s' hTlBar hTsBar hηl hηs hqcBar hqfBar hTl₀b' hTs₀b'
          (hqc_cont.mono fun _ h ↦ h.1) (hqf_cont.mono fun _ h ↦ h.1)
          (fun τ hτ ↦ hqc_bounds τ hτ.1) (fun τ hτ ↦ hqf_bounds τ hτ.1) hsmall hE')
      hsol hsol'
  exact ⟨fun t ht ↦ (hs_eq t ht).symm,
    fun t ht x hx ↦ (hTl_eq t ht x hx).symm,
    fun t ht x hx ↦ (hTs_eq t ht x hx).symm⟩

/-- Global classical existence and phase validity inside `(0, L)` for the 1D two-phase Stefan
problem under the Cannon–Primicerio exponential initial barriers, `γ / 4` smallness condition, and
global enthalpy window. -/
theorem exists_isTwoPhaseClassicalSol_cannonPrimicerio
    (M : TwoPhaseMaterial) {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hs₀ : s₀ ∈ Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Icc s₀ M.domainLength))
    (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar)
    (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hTl₀_barrier : ∀ x ∈ Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_cont : ContinuousOn q_c (Ici 0))
    (hqf_cont : ContinuousOn q_f (Ici 0))
    (hqcBar : 0 < qcBar) (hqfBar : 0 < qfBar)
    (hqc_bounds : ∀ t ≥ 0, q_c t ∈ Icc 0 qcBar)
    (hqf_bounds : ∀ t ≥ 0, q_f t ∈ Icc 0 qfBar)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    (henthalpy :
      let s_inf := s₀ +
        (M.liquidConductivity / (M.liquidDiffusivity * M.latentHeatVol)) *
          (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) +
        (M.solidConductivity / (M.solidDiffusivity * M.latentHeatVol)) *
          (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp))
      ∀ t ≥ 0,
        M.latentHeatVol * s_inf + ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈
          Ioo 0 (M.latentHeatVol * M.domainLength)) :
    ∃ (Tl Ts : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl Ts s ∧
      (∀ t ≥ 0, s t ∈ Ioo 0 M.domainLength) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), M.meltingTemp ≤ Tl x t) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc (s t) M.domainLength, Ts x t ≤ M.meltingTemp) := by
  obtain ⟨Tl, Ts, s, hsol, -⟩ :=
    cannon_primicerio_twoPhaseStefan_wellPosedness M hs₀ hTl₀_cont hTs₀_cont hTl₀_s₀ hTs₀_s₀
      hTlBar hTsBar hηl hηs hTl₀_barrier hTs₀_barrier hqc_cont hqf_cont hqcBar hqfBar
      hqc_bounds hqf_bounds hsmall henthalpy
  have hbox := twoPhase_box_barriers hsol (fun _ _ ↦ by simp) hTlBar.le hTsBar.le hqcBar.le
    hqfBar.le
    (fun x hx ↦ ⟨(hTl₀_barrier x hx).1, (hTl₀_barrier x hx).2.trans <| by
      nlinarith [Real.exp_pos (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀))]⟩)
    (fun x hx ↦ ⟨by linarith [(hTs₀_barrier x hx).2], by
      nlinarith [(hTs₀_barrier x hx).1,
        Real.exp_pos (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀))]⟩)
    (fun t ht ↦ hqc_bounds t ht.1.le)
    (fun t ht ↦ hqf_bounds t ht.1.le)
  exact ⟨Tl, Ts, s, hsol, hsol.interface_mem_Ioo,
    fun t ht x hx ↦ by linarith [((hbox t ht).1 x hx).1],
    fun t ht x hx ↦ by linarith [((hbox t ht).2 x hx).1]⟩

/-- Physical-domain uniqueness for classical solutions of the 1D two-phase Stefan problem under the
Cannon–Primicerio hypotheses: any two classical solutions for the same initial and boundary data
have identical interfaces on `[0, ∞)`, identical liquid temperatures on `[0, s₁(t)]`, and identical
solid temperatures on `[s₁(t), L]` for all `t ≥ 0`. -/
theorem isTwoPhaseClassicalSol_unique_cannonPrimicerio
    (M : TwoPhaseMaterial) {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hs₀ : s₀ ∈ Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Icc s₀ M.domainLength))
    (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar)
    (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hTl₀_barrier : ∀ x ∈ Icc 0 s₀,
      0 ≤ Tl₀ x - M.meltingTemp ∧
        Tl₀ x - M.meltingTemp ≤
          TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀))))
    (hTs₀_barrier : ∀ x ∈ Icc s₀ M.domainLength,
      -TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀))) ≤
          Ts₀ x - M.meltingTemp ∧
        Ts₀ x - M.meltingTemp ≤ 0)
    (hqc_cont : ContinuousOn q_c (Ici 0))
    (hqf_cont : ContinuousOn q_f (Ici 0))
    (hqcBar : 0 < qcBar) (hqfBar : 0 < qfBar)
    (hqc_bounds : ∀ t ≥ 0, 0 ≤ q_c t ∧ q_c t ≤ qcBar)
    (hqf_bounds : ∀ t ≥ 0, 0 ≤ q_f t ∧ q_f t ≤ qfBar)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    (henthalpy :
      let s_inf := s₀ +
        (M.liquidConductivity / (M.liquidDiffusivity * M.latentHeatVol)) *
          (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) +
        (M.solidConductivity / (M.solidDiffusivity * M.latentHeatVol)) *
          (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp))
      ∀ t ≥ 0,
        0 < M.latentHeatVol * s_inf + ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∧
          M.latentHeatVol * s_inf + ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) <
            M.latentHeatVol * M.domainLength)
    {Tl₁ Ts₁ Tl₂ Ts₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hsol₁ : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl₁ Ts₁ s₁)
    (hsol₂ : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl₂ Ts₂ s₂) :
    (∀ t ≥ 0, s₁ t = s₂ t) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 (s₁ t), Tl₁ x t = Tl₂ x t) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc (s₁ t) M.domainLength, Ts₁ x t = Ts₂ x t) := by
  obtain ⟨Tl, Ts, s, -, huniq⟩ :=
    cannon_primicerio_twoPhaseStefan_wellPosedness M hs₀ hTl₀_cont hTs₀_cont hTl₀_s₀ hTs₀_s₀
      hTlBar hTsBar hηl hηs hTl₀_barrier hTs₀_barrier hqc_cont hqf_cont hqcBar hqfBar
      hqc_bounds hqf_bounds hsmall henthalpy
  obtain ⟨hs₁, hTl₁, hTs₁⟩ := huniq Tl₁ Ts₁ s₁ hsol₁
  obtain ⟨hs₂, hTl₂, hTs₂⟩ := huniq Tl₂ Ts₂ s₂ hsol₂
  refine ⟨fun t ht ↦ (hs₁ t ht).trans (hs₂ t ht).symm, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have hx' : x ∈ Icc 0 (s t) := by rwa [← hs₁ t ht]
    exact (hTl₁ t ht x hx').trans (hTl₂ t ht x hx').symm
  · have hx' : x ∈ Icc (s t) M.domainLength := by rwa [← hs₁ t ht]
    exact (hTs₁ t ht x hx').trans (hTs₂ t ht x hx').symm

end TwoPhaseWellPosedness

/-! ### 3. Unconditional Base Cases and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Unconditional global existence and physical-domain uniqueness (proved under standard Lean
axioms) for the isothermal stationary one-phase Stefan base case `T₀ ≡ T_m`, `q_c ≡ 0`, `J = ∅`:
for any one-phase material `M` and `s₀ > 0`, `T(x, t) = T_m` and `s(t) = s₀` form a global
classical solution, and any classical solution `(T', s')` for the same data satisfies `s'(t) = s₀`
and `T'(x, t) = T_m` for all `t ≥ 0` and `x ∈ [0, s₀]`. -/
theorem exists_unique_isOnePhaseClassicalSol_stationary_baseCase
    (M : OnePhaseMaterial) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseClassicalSol M s₀ (fun _ ↦ M.meltingTemp) (fun _ ↦ 0) ∅ T s ∧
      (∀ t ≥ 0, s t = s₀) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), T x t = M.meltingTemp) ∧
      ∀ (T' : ℝ → ℝ → ℝ) (s' : ℝ → ℝ),
        IsOnePhaseClassicalSol M s₀ (fun _ ↦ M.meltingTemp) (fun _ ↦ 0) ∅ T' s' →
        (∀ t ≥ 0, s' t = s t) ∧
        (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), T' x t = T x t) := by
  refine ⟨fun _ _ ↦ M.meltingTemp, fun _ ↦ s₀, isOnePhaseClassicalSol_stationary M hs₀,
    fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun T' s' hsol' ↦ ?_⟩
  have hbar := onePhase_linear_upper_barrier (dT₀ := 0) (qBar := 0) hsol'
    (fun _ _ ↦ by simp) le_rfl le_rfl
    (fun _ _ ↦ ⟨le_rfl, by simp⟩)
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
  have hT'_eq : ∀ t ≥ 0, ∀ x ∈ Icc 0 (s' t), T' x t = M.meltingTemp := fun t ht x hx ↦ by
    obtain ⟨hlo, hhi⟩ := hbar t ht x hx
    simp only [zero_div, max_self, zero_mul, zero_add] at hhi
    exact le_antisymm hhi hlo
  have hs'_deriv : ∀ t > 0, deriv s' t = 0 := fun t ht ↦ by
    have ht_compl : t ∈ Ioi 0 \ (∅ : Set ℝ) := ⟨ht, notMem_empty t⟩
    have hs'_pos : 0 < s' t := hsol'.interface_pos t ht.le
    have hdw_zero : derivWithin (fun y ↦ T' y t) (Icc 0 (s' t)) (s' t) = 0 := by
      have hd : HasDerivWithinAt (fun y ↦ T' y t) 0 (Icc 0 (s' t)) (s' t) :=
        (hasDerivWithinAt_const (s' t) (Icc 0 (s' t)) M.meltingTemp).congr
          (fun y hy ↦ hT'_eq t ht.le y hy) (hT'_eq t ht.le (s' t) (right_mem_Icc.mpr hs'_pos.le))
      exact hd.derivWithin (uniqueDiffOn_Icc hs'_pos (s' t) (right_mem_Icc.mpr hs'_pos.le))
    rw [hsol'.deriv_interface_eq ht_compl, hdw_zero, mul_zero]
  have hs'_const : ∀ t ≥ 0, s' t = s₀ := fun t ht ↦ by
    have hdiff_int : DifferentiableOn ℝ s' (interior (Ici 0)) := fun r hr ↦ by
      rw [interior_Ici] at hr
      exact (hsol'.interface_differentiable_compl r ⟨hr, notMem_empty r⟩).differentiableWithinAt
    have hmono : MonotoneOn s' (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hsol'.interface_continuousOn hdiff_int fun r hr ↦ by
        rw [interior_Ici] at hr
        exact (hs'_deriv r hr).ge
    have hanti : AntitoneOn s' (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) hsol'.interface_continuousOn hdiff_int fun r hr ↦ by
        rw [interior_Ici] at hr
        exact (hs'_deriv r hr).le
    exact (le_antisymm (hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht)
      (hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht)).trans hsol'.interface_init
  refine ⟨hs'_const, fun t ht x hx ↦ ?_⟩
  have hx' : x ∈ Icc 0 (s' t) := by rwa [hs'_const t ht]
  exact hT'_eq t ht x hx'

/-- Explicit intended-domain inhabitation and global classical solution (proved under standard
Lean axioms) for the full Cannon–Primicerio two-phase hypothesis bundle on the unit two-phase
material `unitTwoPhaseMaterial L hL Tm` (`L > 0`) at `s₀ = L / 2` with isothermal initial profiles
`Tl₀ ≡ Tm`, `Ts₀ ≡ Tm` and zero boundary fluxes `q_c = q_f = 0`. -/
theorem exists_cannonPrimicerio_stationary_baseCase {L : ℝ} (hL : 0 < L) (Tm : ℝ) :
    let M := unitTwoPhaseMaterial L hL Tm
    let s₀ := L / 2
    let Tl₀ : ℝ → ℝ := fun _ ↦ Tm
    let Ts₀ : ℝ → ℝ := fun _ ↦ Tm
    let q_c : ℝ → ℝ := fun _ ↦ 0
    let q_f : ℝ → ℝ := fun _ ↦ 0
    ∃ (TlBar TsBar ηl ηs qcBar qfBar : ℝ) (Tl Ts : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      s₀ ∈ Ioo 0 M.domainLength ∧
      ContinuousOn Tl₀ (Icc 0 s₀) ∧
      ContinuousOn Ts₀ (Icc s₀ M.domainLength) ∧
      Tl₀ s₀ = M.meltingTemp ∧
      Ts₀ s₀ = M.meltingTemp ∧
      0 < TlBar ∧ 0 < TsBar ∧ 0 < ηl ∧ 0 < ηs ∧
      (∀ x ∈ Icc 0 s₀,
        0 ≤ Tl₀ x - M.meltingTemp ∧
          Tl₀ x - M.meltingTemp ≤
            TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))) ∧
      (∀ x ∈ Icc s₀ M.domainLength,
        -TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀))) ≤
            Ts₀ x - M.meltingTemp ∧
          Ts₀ x - M.meltingTemp ≤ 0) ∧
      ContinuousOn q_c (Ici 0) ∧
      ContinuousOn q_f (Ici 0) ∧
      0 < qcBar ∧ 0 < qfBar ∧
      (∀ t ≥ 0, 0 ≤ q_c t ∧ q_c t ≤ qcBar) ∧
      (∀ t ≥ 0, 0 ≤ q_f t ∧ q_f t ≤ qfBar) ∧
      (let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
        let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
        max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
              (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
            ((M.solidConductivity * εs / M.solidDiffusivity) *
              (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
          M.latentHeatVol / 4) ∧
      (let s_inf := s₀ +
          (M.liquidConductivity / (M.liquidDiffusivity * M.latentHeatVol)) *
            (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) +
          (M.solidConductivity / (M.solidDiffusivity * M.latentHeatVol)) *
            (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp))
        ∀ t ≥ 0,
          0 < M.latentHeatVol * s_inf + ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∧
            M.latentHeatVol * s_inf + ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) <
              M.latentHeatVol * M.domainLength) ∧
      IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl Ts s ∧
      (∀ t ≥ 0, s t = s₀) := by
  intro M s₀ Tl₀ Ts₀ q_c q_f
  have hs₀ : s₀ ∈ Ioo 0 M.domainLength := by
    simp only [M, s₀, unitTwoPhaseMaterial_domainLength, mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  refine ⟨1 / 16, 1 / 16, 1 / L ^ 2, 1 / L ^ 2, 1 / (16 * L), 1 / (16 * L),
    fun _ _ ↦ Tm, fun _ _ ↦ Tm, fun _ ↦ s₀,
    hs₀, continuousOn_const, continuousOn_const,
    by simp [M, Tl₀], by simp [M, Ts₀],
    by norm_num, by norm_num, div_pos one_pos hL2, div_pos one_pos hL2,
    ?_, ?_, continuousOn_const, continuousOn_const,
    div_pos one_pos (by positivity), div_pos one_pos (by positivity),
    fun _ _ ↦ ⟨le_rfl, by positivity⟩,
    fun _ _ ↦ ⟨le_rfl, by positivity⟩,
    ?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · intro x hx
    simp only [M, Tl₀, unitTwoPhaseMaterial_meltingTemp, unitTwoPhaseMaterial_domainLength,
      unitTwoPhaseMaterial_liquidDiffusivity, inv_one, mul_one, sub_self]
    refine ⟨le_rfl, mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)⟩
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr hx.2))
  · intro x hx
    simp only [M, Ts₀, unitTwoPhaseMaterial_meltingTemp, unitTwoPhaseMaterial_domainLength,
      unitTwoPhaseMaterial_solidDiffusivity, inv_one, mul_one, sub_self]
    have hnonneg : 0 ≤ 1 - Real.exp (-L * (1 / L ^ 2) * (x - s₀)) := by
      refine sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
      have hexp_le : -L * (1 / L ^ 2) * (x - s₀) = -(L * (1 / L ^ 2) * (x - s₀)) := by ring
      rw [hexp_le, neg_nonpos]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hx.1)
    exact ⟨by nlinarith, le_rfl⟩
  · simp only [M, unitTwoPhaseMaterial_domainLength, unitTwoPhaseMaterial_liquidConductivity,
      unitTwoPhaseMaterial_liquidDiffusivity, unitTwoPhaseMaterial_solidConductivity,
      unitTwoPhaseMaterial_solidDiffusivity, unitTwoPhaseMaterial_latentHeatVol]
    have hL_ne : L ≠ 0 := hL.ne'
    have h1 : 1 / (16 * L) * L * (1 : ℝ)⁻¹ = 1 / 16 := by field_simp
    have h2 : L ^ 2 * (1 / L ^ 2) = 1 := by field_simp
    rw [h1, h2]
    norm_num
  · dsimp only [M, Tl₀, Ts₀, q_c, q_f, s₀]
    intro t _
    simp only [unitTwoPhaseMaterial_meltingTemp, unitTwoPhaseMaterial_latentHeatVol,
      unitTwoPhaseMaterial_domainLength, sub_self, intervalIntegral.integral_zero, mul_zero,
      add_zero, one_mul]
    exact ⟨by linarith, by linarith⟩
  · simpa [M, Tl₀, Ts₀, q_c, q_f] using isTwoPhaseClassicalSol_stationaryLinear M hs₀ 0

/-- Sharpness of the negative sign in the solid-phase initial exponential barrier: for any
two-phase material `M`, initial interface `s₀ ∈ (0, L)`, and `TsBar, ηs > 0`, omitting the minus
sign in `-L * ηs * αs⁻¹ * (x - s₀)` makes `-TsBar * (1 - exp (L * ηs * αs⁻¹ * (x - s₀))) > 0` at
`x = L`, so no function `Ts₀ : ℝ → ℝ` can simultaneously satisfy that un-negated lower bound and
`Ts₀(x) - T_m ≤ 0` on `[s₀, L]`. -/
theorem solid_initial_barrier_vacuous_without_neg_sign
    (M : TwoPhaseMaterial) {s₀ TsBar ηs : ℝ}
    (hs₀ : s₀ ∈ Ioo 0 M.domainLength) (hTsBar : 0 < TsBar) (hηs : 0 < ηs) :
    0 < -TsBar *
        (1 - Real.exp (M.domainLength * ηs * M.solidDiffusivity⁻¹ * (M.domainLength - s₀))) ∧
      ¬ ∃ Ts₀ : ℝ → ℝ, ∀ x ∈ Icc s₀ M.domainLength,
        -TsBar * (1 - Real.exp (M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀))) ≤
            Ts₀ x - M.meltingTemp ∧
          Ts₀ x - M.meltingTemp ≤ 0 := by
  have hexp_arg_pos :
      0 < M.domainLength * ηs * M.solidDiffusivity⁻¹ * (M.domainLength - s₀) :=
    mul_pos (mul_pos (mul_pos M.domainLength_pos hηs) (inv_pos.mpr M.solidDiffusivity_pos))
      (sub_pos.mpr hs₀.2)
  have hexp_gt_one :
      1 < Real.exp (M.domainLength * ηs * M.solidDiffusivity⁻¹ * (M.domainLength - s₀)) :=
    Real.one_lt_exp_iff.mpr hexp_arg_pos
  have hpos :
      0 < -TsBar *
          (1 - Real.exp (M.domainLength * ηs * M.solidDiffusivity⁻¹ * (M.domainLength - s₀))) := by
    nlinarith
  refine ⟨hpos, ?_⟩
  rintro ⟨Ts₀, hTs₀⟩
  obtain ⟨hlo, hhi⟩ := hTs₀ M.domainLength (right_mem_Icc.mpr hs₀.2.le)
  linarith

/-- Sharpness of the initial super-melting hypothesis `T₀ ≥ T_m` on `[0, s₀]`: if `T₀(x₀) < T_m`
for some `x₀ ∈ [0, s₀]`, then no classical solution `(T, s)` of the 1D one-phase Stefan problem can
satisfy `T(x, t) ≥ T_m` for all `t ≥ 0` and `x ∈ [0, s(t)]`. -/
theorem not_onePhase_superMelting_of_submelting_init
    {M : OnePhaseMaterial} {s₀ x₀ : ℝ} {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hx₀ : x₀ ∈ Icc 0 s₀) (hsub : T₀ x₀ < M.meltingTemp)
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s) :
    ¬ ∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), M.meltingTemp ≤ T x t := by
  intro hsuper
  have hx₀' : x₀ ∈ Icc 0 (s 0) := by rwa [hsol.interface_init]
  have hge := hsuper 0 le_rfl x₀ hx₀'
  rw [hsol.temp_init x₀ hx₀] at hge
  linarith

/-- Sharpness of the initial domain positivity hypothesis `0 < s₀`: when `s₀ ≤ 0`, no pair `(T, s)`
satisfies `IsOnePhaseClassicalSol M s₀ T₀ q_c J T s`. -/
theorem not_isOnePhaseClassicalSol_of_nonpos_s₀
    {M : OnePhaseMaterial} {s₀ : ℝ} (hs₀ : s₀ ≤ 0) {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ} :
    ¬ IsOnePhaseClassicalSol M s₀ T₀ q_c J T s :=
  fun hsol ↦ not_lt_of_ge hs₀ hsol.s₀_pos

end BaseCasesAndSharpness

end StefanProblem
