/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.IsotropicLandau.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.PDE.IsotropicLandau.Poisson
import PaperLib.Meta.Megatheorem

/-!
# Global Smooth Radial Existence for the Three-Dimensional Isotropic Landau Equation

This module formalizes the Gualdani–Guillen global smooth strictly positive radial existence
theorem for the three-dimensional isotropic Landau equation (`Gualdani and Guillen 2016,
Analysis & PDE 9(8), 1772–1809, Theorem 1.1`), together with its nonnegative initial-data
dichotomy, singular weak-$L^7$ instantiation, divergence-form PDE consequences, and positive-time
slab-shift properties.

## Main results

* `PaperLib.Analysis.PDE.IsotropicLandau.gualdani_guillen_radial_global_existence`: global smooth
  strictly positive radial existence for nonnegative radially symmetric, punctured-radially
  nonincreasing initial data `u₀ ∈ L^1(ℝ³)` with `0 < ∫ u₀`, finite second moment, finite
  Boltzmann entropy, and `u₀ ∈ L^{p,∞}(ℝ³)` for some `p > 6`.
* `PaperLib.Analysis.PDE.IsotropicLandau.gualdani_guillen_radial_nonneg_existence`: nonnegative
  initial-data dichotomy (global smooth nonnegative radial existence for all `0 ≤ ∫ u₀`,
  upgrading to strict positivity whenever `0 < ∫ u₀`).
* `PaperLib.Analysis.PDE.IsotropicLandau` corollary
  `exists_global_radial_solution_singularRadialWeakSevenDatum`: instantiation on the unbounded
  singular radial profile `singularRadialWeakSevenDatum` (`‖x‖^(-3/7) 1_{0 < ‖x‖ < 1}`).
* `PaperLib.Analysis.PDE.IsotropicLandau.IsGlobalSmoothNonnegRadialLandauSolution.contDiff_of_pos`
  (spatial $C^k$ smoothness at positive times, under standard Lean axioms).
* `PaperLib.Analysis.PDE.IsotropicLandau` theorem
  `IsGlobalSmoothNonnegRadialLandauSolution.neg_laplacian_newtonianConvPotential_eq`:
  whole-space Poisson identity `-Δ a_3[u(t)] = u(t)` at positive times (under standard Lean
  axioms).
* `PaperLib.Analysis.PDE.IsotropicLandau.IsGlobalSmoothNonnegRadialLandauSolution.pde_div_of_pos`
  and
  `PaperLib.Analysis.PDE.IsotropicLandau.IsGlobalSmoothPositiveRadialLandauSolution.pde_div_of_pos`:
  pointwise divergence-form isotropic Landau PDE at positive times (under standard Lean axioms).
* `PaperLib.Analysis.PDE.IsotropicLandau` theorem
  `IsGlobalSmoothPositiveRadialLandauSolution.timeShift_properties`: smoothness, strict
  positivity, compact-slab $L^\infty$ boundedness, mass conservation, divergence-form PDE, and
  integrated moment/entropy balances for `u(t + t₀, x)` (`t₀ > 0`, under standard Lean axioms).

## References

* M. Gualdani and N. Guillen, *Estimates for radial solutions of the homogeneous Landau equation
  with Coulomb potential*, Analysis & PDE 9(8) (2016), 1772–1809, Theorem 1.1.
  DOI: `10.2140/apde.2016.9.1772`.
* C. Villani, *On a new class of weak solutions to the spatially homogeneous Boltzmann and Landau
  equations*, Archive for Rational Mechanics and Analysis 143(3) (1998), 273–307.
  DOI: `10.1007/s002050050106`.
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Applied Mathematical Sciences 67,
  Springer, New York, 1988. DOI: `10.1007/978-1-4612-1039-9`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010. DOI: `10.1090/gsm/019`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.IsotropicLandau

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal ContDiff

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Canonical Megatheorem: Gualdani–Guillen Global Smooth Radial Existence -/

/-- **Gualdani–Guillen Global Smooth Radial Existence Theorem** (M. Gualdani and N. Guillen,
*Estimates for radial solutions of the homogeneous Landau equation with Coulomb potential*,
Analysis & PDE 9(8) (2016), 1772–1809, Theorem 1.1; DOI: `10.2140/apde.2016.9.1772`):
for every nonnegative radially symmetric initial density `u₀ : ℝ³ → ℝ` that is radially
nonincreasing on `ℝ³ \ {0}`, belongs to `L^1(ℝ³)` with strictly positive mass `0 < ∫ u₀`, has
finite second moment and finite Boltzmann entropy, and lies in the weak Lebesgue space
`L^{p,∞}(ℝ³)` for some `p > 6`, there exists a global smooth strictly positive radial solution of
the three-dimensional isotropic Landau equation with initial datum `u₀`. -/
megatheorem gualdani_guillen_radial_global_existence
    {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_int : Integrable u₀)
    (hu₀_pos : 0 < ∫ x, u₀ x)
    (hu₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * u₀ x))
    (hu₀_ent : Integrable (fun x ↦ u₀ x * Real.log (u₀ x)))
    (hu₀_sym : IsRadiallySymmetricProfile u₀)
    (hu₀_dec : IsRadiallyNonincreasingPunctured u₀)
    {p : ℝ} (hp : 6 < p)
    (hu₀_weak : MeasureTheory.MemLorentz u₀ (ENNReal.ofReal p) ∞ volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      IsGlobalSmoothPositiveRadialLandauSolution u u₀

/-! ### 2. `@[megatheorem_corollary]` Consequences -/

/-- Nonnegative initial-data dichotomy: without assuming strictly positive mass, any nonnegative
radially symmetric and punctured-radially nonincreasing initial datum `u₀` with finite mass, second
moment, Boltzmann entropy, and `u₀ ∈ L^{p,∞}(ℝ³)` (`p > 6`) admits a global smooth nonnegative
radial solution, which is strictly positive for `t > 0` whenever `0 < ∫ x, u₀ x`. -/
@[megatheorem_corollary]
theorem gualdani_guillen_radial_nonneg_existence
    {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_int : Integrable u₀)
    (hu₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * u₀ x))
    (hu₀_ent : Integrable (fun x ↦ u₀ x * Real.log (u₀ x)))
    (hu₀_sym : IsRadiallySymmetricProfile u₀)
    (hu₀_dec : IsRadiallyNonincreasingPunctured u₀)
    {p : ℝ} (hp : 6 < p)
    (hu₀_weak : MeasureTheory.MemLorentz u₀ (ENNReal.ofReal p) ∞ volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      IsGlobalSmoothNonnegRadialLandauSolution u u₀ ∧
        (0 < ∫ x, u₀ x → IsGlobalSmoothPositiveRadialLandauSolution u u₀) := by
  by_cases hpos : 0 < ∫ x, u₀ x
  · obtain ⟨u, hu⟩ := gualdani_guillen_radial_global_existence
      hu₀_nn hu₀_int hpos hu₀_mom hu₀_ent hu₀_sym hu₀_dec hp hu₀_weak
    exact ⟨u, hu.toIsGlobalSmoothNonnegRadialLandauSolution, fun _ ↦ hu⟩
  · have h0 : ∫ x, u₀ x = 0 :=
      le_antisymm (not_lt.mp hpos) (integral_nonneg hu₀_nn)
    exact ⟨fun t x ↦ if t = 0 then u₀ x else 0,
      isGlobalSmoothNonnegRadialLandauSolution_of_integral_zero hu₀_nn hu₀_int h0,
      fun hp' ↦ absurd hp' hpos⟩

/-- Domain-authentic singular weak-$L^7$ instantiation: the unbounded punctured power profile
`singularRadialWeakSevenDatum` (`‖x‖^(-3/7)` on `0 < ‖x‖ < 1`) admits a global smooth strictly
positive radial solution of the 3D isotropic Landau equation. -/
@[megatheorem_corollary]
theorem exists_global_radial_solution_singularRadialWeakSevenDatum :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      IsGlobalSmoothPositiveRadialLandauSolution u singularRadialWeakSevenDatum := by
  obtain ⟨hnn, hsym, hdec, _, hint, hpos, hmom, hent, hweak⟩ :=
    singularRadialWeakSevenDatum_properties
  exact gualdani_guillen_radial_global_existence
    hnn hint hpos hmom hent hsym hdec (by norm_num : (6 : ℝ) < 7) hweak

/-! ### 3. Non-Vacuity and Sharpness Witnesses (under standard Lean axioms) -/

-- Non-vacuity witness: all hypotheses of `gualdani_guillen_radial_global_existence` are jointly
-- satisfied by the unbounded singular weak-$L^7$ profile `singularRadialWeakSevenDatum` (`p = 7`).
example :
    ∃ u₀ : EuclideanSpace ℝ (Fin 3) → ℝ, ∃ p : ℝ,
      (∀ x, 0 ≤ u₀ x) ∧
      Integrable u₀ ∧
      0 < ∫ x, u₀ x ∧
      Integrable (fun x ↦ ‖x‖ ^ 2 * u₀ x) ∧
      Integrable (fun x ↦ u₀ x * Real.log (u₀ x)) ∧
      IsRadiallySymmetricProfile u₀ ∧
      IsRadiallyNonincreasingPunctured u₀ ∧
      6 < p ∧
      MeasureTheory.MemLorentz u₀ (ENNReal.ofReal p) ∞ volume := by
  obtain ⟨hnn, hsym, hdec, _, hint, hpos, hmom, hent, hweak⟩ :=
    singularRadialWeakSevenDatum_properties
  exact ⟨singularRadialWeakSevenDatum, 7, hnn, hint, hpos, hmom, hent, hsym, hdec,
    by norm_num, hweak⟩

-- Sharpness witness: dropping `0 < ∫ x, u₀ x` refutes strict positivity (`u₀ = 0` satisfies all
-- remaining hypotheses of `gualdani_guillen_radial_global_existence` with `p = 7`, admits the
-- zero nonnegative solution, yet admits no `IsGlobalSmoothPositiveRadialLandauSolution`).
example :
    IsGlobalSmoothNonnegRadialLandauSolution 0 0 ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∧
    Integrable (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖ ^ 2 * (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x * Real.log ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) ∧
    IsRadiallySymmetricProfile (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
    IsRadiallyNonincreasingPunctured (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
    MeasureTheory.MemLorentz (0 : EuclideanSpace ℝ (Fin 3) → ℝ) (ENNReal.ofReal 7) ∞ volume ∧
    ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      IsGlobalSmoothPositiveRadialLandauSolution u 0 := by
  obtain ⟨⟨hnn, hint, hmom, hent, hsym, hdec, hweak⟩, _, hno⟩ :=
    not_exists_pos_massConserving_zero_datum
  exact ⟨isGlobalSmoothNonnegRadialLandauSolution_zero, hnn, hint, hmom, hent, hsym,
    hdec.punctured, hweak, hno⟩

/-! ### 4. Divergence-Form PDE and Positive-Slab Shifting (under standard Lean axioms) -/

/-- Spatial $C^k$ smoothness (`k : ℕ∞`) of a global smooth nonnegative radial solution at any
positive time `t > 0`. -/
theorem IsGlobalSmoothNonnegRadialLandauSolution.contDiff_of_pos
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsGlobalSmoothNonnegRadialLandauSolution u u₀) {t : ℝ} (ht : 0 < t) (k : ℕ∞) :
    ContDiff ℝ k (u t) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  have hmem : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Euc3) := ⟨ht, trivial⟩
  have hcd : ContDiffAt ℝ k (Function.uncurry u) (t, x) :=
    (h.contDiffOn_pos.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact hcd.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- At every `t > 0`, the Coulomb potential `newtonianConvPotential 3 (u t)` of a global smooth
nonnegative radial solution is $C^2$ and solves `-Δ a_3[u(t)] = u(t)` pointwise on `ℝ³`. -/
theorem IsGlobalSmoothNonnegRadialLandauSolution.neg_laplacian_newtonianConvPotential_eq
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsGlobalSmoothNonnegRadialLandauSolution u u₀) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 2 (newtonianConvPotential 3 (u t)) ∧
      -Δ (newtonianConvPotential 3 (u t)) x = u t x := by
  have hu2 : ContDiff ℝ 2 (u t) := h.contDiff_of_pos ht 2
  have huint : Integrable (u t) := h.integrable_of_nonneg ht.le
  exact ⟨contDiff_newtonianConvPotential (by omega) hu2 huint,
    neg_laplacian_newtonianConvPotential (by omega) hu2 huint x⟩

/-- Pointwise divergence-form isotropic Landau PDE
`∂_t u(t, x) = div(a_3[u(t)] ∇u(t) - u(t) ∇a_3[u(t)])(x)` at every `t > 0` and `x ∈ ℝ³`. -/
theorem IsGlobalSmoothNonnegRadialLandauSolution.pde_div_of_pos
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsGlobalSmoothNonnegRadialLandauSolution u u₀) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun τ ↦ u τ x) t =
      isotropicLandauDivOp 3 (newtonianConvPotential 3 (u t)) (u t) x := by
  rw [h.pde_of_pos ht x, ← isotropicLandauDivOp_newtonianConvPotential_eq (by omega)
    (h.contDiff_of_pos ht 2) (h.integrable_of_nonneg ht.le) x]

/-- Divergence-form isotropic Landau PDE for a global smooth strictly positive radial solution. -/
theorem IsGlobalSmoothPositiveRadialLandauSolution.pde_div_of_pos
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsGlobalSmoothPositiveRadialLandauSolution u u₀) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun τ ↦ u τ x) t =
      isotropicLandauDivOp 3 (newtonianConvPotential 3 (u t)) (u t) x :=
  h.toIsGlobalSmoothNonnegRadialLandauSolution.pde_div_of_pos ht x

/-- Positive-time shift properties: for any global smooth strictly positive radial solution `u` and
any shift `t₀ > 0`, `ũ(t, x) := u(t + t₀, x)` is smooth and strictly positive on `[0, ∞) × ℝ³`,
uniformly bounded on `[0, T] × ℝ³` for every `T ≥ 0`, conserves mass `∫ u₀`, and satisfies the
divergence-form PDE together with the integrated second-moment and entropy-dissipation inequalities
on `[0, T]`. -/
theorem IsGlobalSmoothPositiveRadialLandauSolution.timeShift_properties
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsGlobalSmoothPositiveRadialLandauSolution u u₀) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    let uShift : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ u (t + t₀) x
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry uShift) (Ici (0 : ℝ) ×ˢ univ) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x, 0 < uShift t x) ∧
      (∀ T ≥ 0, ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x, uShift t x ≤ M) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∫ x, uShift t x = ∫ x, u₀ x) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
        deriv (fun τ ↦ uShift τ x) t =
          isotropicLandauDivOp 3 (newtonianConvPotential 3 (uShift t)) (uShift t) x) ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
        (∫ x, (‖x‖ ^ 2 / 2) * uShift t x) ≤ (∫ x, (‖x‖ ^ 2 / 2) * uShift s x) +
          ∫ τ in Ioc s t, 2 * ∫ x, uShift τ x * newtonianConvPotential 3 (uShift τ) x) ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
        boltzmannEntropy (uShift t) +
          (4 * Real.pi)⁻¹ * (∫ τ in Ioc s t, landauEntropyDissipation (uShift τ)) ≤
            boltzmannEntropy (uShift s)) := by
  intro uShift
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmap :
        ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc3 ↦ (p.1 + t₀, p.2)) (Ici (0 : ℝ) ×ˢ univ) :=
      (contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd
    refine h.contDiffOn_pos.comp hmap fun p hp ↦ ?_
    exact ⟨lt_of_lt_of_le ht₀ (by simpa using hp.1), trivial⟩
  · intro t ht x
    exact h.pos_of_pos (by linarith) x
  · intro T _
    obtain ⟨M, hM_nn, hM⟩ := h.bounded_on_Icc (t₁ := t₀) (t₂ := T + t₀) ht₀
    exact ⟨M, hM_nn, fun t ht x ↦ hM (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x⟩
  · intro t ht
    exact h.mass_eq (by linarith)
  · intro t ht x
    have ht_pos : 0 < t + t₀ := by linarith
    have hd : deriv (fun τ : ℝ ↦ u (τ + t₀) x) t = deriv (fun τ : ℝ ↦ u τ x) (t + t₀) :=
      deriv_comp_add_const (fun τ : ℝ ↦ u τ x) t₀ t
    rw [hd]
    exact h.pde_div_of_pos ht_pos x
  · intro s t hs hst
    have hshift : ∫ τ in Ioc s t,
        (2 * ∫ x, u (τ + t₀) x * newtonianConvPotential 3 (u (τ + t₀)) x) =
        ∫ σ in Ioc (s + t₀) (t + t₀),
          2 * ∫ x, u σ x * newtonianConvPotential 3 (u σ) x := by
      simpa only [intervalIntegral.integral_of_le hst,
        intervalIntegral.integral_of_le (show s + t₀ ≤ t + t₀ by linarith)] using
        (intervalIntegral.integral_comp_add_right (a := s) (b := t)
          (f := fun σ ↦ 2 * ∫ x, u σ x * newtonianConvPotential 3 (u σ) x) t₀)
    dsimp only [uShift]
    rw [hshift]
    exact h.secondMoment_le (by linarith) (by linarith)
  · intro s t hs hst
    have hshift : ∫ τ in Ioc s t, landauEntropyDissipation (u (τ + t₀)) =
        ∫ σ in Ioc (s + t₀) (t + t₀), landauEntropyDissipation (u σ) := by
      simpa only [intervalIntegral.integral_of_le hst,
        intervalIntegral.integral_of_le (show s + t₀ ≤ t + t₀ by linarith)] using
        (intervalIntegral.integral_comp_add_right (a := s) (b := t)
          (f := fun σ ↦ landauEntropyDissipation (u σ)) t₀)
    dsimp only [uShift]
    rw [hshift]
    exact h.entropy_dissipation_le (by linarith) (by linarith)

end PaperLib.Analysis.PDE.IsotropicLandau

end
