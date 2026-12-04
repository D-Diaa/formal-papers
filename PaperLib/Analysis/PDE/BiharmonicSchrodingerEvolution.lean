module

public import PaperLib.Analysis.PDE.BiharmonicRegularizedEstimates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Energy-Critical $H^2$ Solutions and Virial Evolution for IBNLS

This module defines energy-critical $H^2$ solutions `IsEnergyCritIBNLSSolution` to the focusing
inhomogeneous biharmonic nonlinear Schrödinger equation (IBNLS) on `ℝ^N` (`N ≥ 5`,
`0 < b < min 4 (N / 2)`), and extends the localized virial identity from smooth `(ε, δ)`-regularized
approximations to energy-critical `H^2` solutions under standard Lean axioms.

## Main declarations

* `BiharmonicSchrodinger.IsEnergyCritIBNLSSolution`,
  `BiharmonicSchrodinger.isEnergyCritIBNLSSolution_def`,
  `BiharmonicSchrodinger.not_isEnergyCritIBNLSSolution_zero_tmax`, and projection theorems
  (`.pos_tmax`, `.init`, `.continuousOn`, `.mass_const`, `.energy_const`, `.radial_const`,
  `.exists_smoothReg_approx`)
* `BiharmonicSchrodinger.virial_intervalIntegral_of_solution`,
  `BiharmonicSchrodinger.virial_hasDerivWithinAt_of_solution`,
  `BiharmonicSchrodinger.virial_identity_of_solution`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter Function InnerProductSpace MeasureTheory Metric Module PaperLib.Analysis.PDE
  PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal Gradient Laplacian Real RealInnerProductSpace
  Topology

section EnergyCritSolution

/-- Predicate characterizing an energy-critical `H^2` solution `u : ℝ → H^{2}(ℝ^N, ℂ)` on
`[0, Tmax)` to `i ∂_t u + Δ² u = |x|⁻ᵇ |u|^{(8-2b)/(N-4)} u`: positive existence time `Tmax`,
initial datum `u 0 = u₀`, `H^2` continuity, mass/energy/radiality conservation, and on every compact
subinterval `[0, T] ⊂ [0, Tmax)` existence of smooth `(ε_k, δ_k)`-regularized solutions
converging uniformly to `u` in `H^2` as `ε_k, δ_k → 0⁺`. -/
def IsEnergyCritIBNLSSolution (N : ℕ) (hN : 5 ≤ N) (b : ℝ)
    (u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) (Tmax : ENNReal)
    (u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : Prop :=
  0 < Tmax ∧ u 0 = u₀ ∧
    ContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax} ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → biharmonicMass (u t) = biharmonicMass u₀) ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
      biharmonicEnergy (by simp [hN] : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b (u t) =
        biharmonicEnergy (by simp [hN] : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b u₀) ∧
    (IsRadialH2 u₀ → ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → IsRadialH2 (u t)) ∧
    (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tmax →
      ∃ (ε δ : ℕ → ℝ) (U : ℕ → ℝ × EuclideanSpace ℝ (Fin N) → ℂ),
        (∀ k : ℕ, 0 < ε k) ∧ (∀ k : ℕ, 0 < δ k) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ k : ℕ, IsSmoothRegIBNLSSolution N b (ε k) (δ k) T (U k)) ∧
        (∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k ≥ K, ∀ t : ℝ, ∀ ht : t ∈ Set.Icc 0 T,
          ∀ hUk : IsSmoothRegIBNLSSolution N b (ε k) (δ k) T (U k),
            ‖ofContDiffMemLpH2
              ((hUk.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
                ContDiff ℝ 2 (fun x ↦ U k (t, x)))
              (hUk.memLp t ht) (hUk.memLp_laplacian t ht) - u t‖ < η))

/-- Definitional unfolding of `BiharmonicSchrodinger.IsEnergyCritIBNLSSolution`. -/
theorem isEnergyCritIBNLSSolution_def (N : ℕ) (hN : 5 ≤ N) (b : ℝ)
    (u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) (Tmax : ENNReal)
    (u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    IsEnergyCritIBNLSSolution N hN b u₀ Tmax u ↔
      0 < Tmax ∧ u 0 = u₀ ∧
        ContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax} ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → biharmonicMass (u t) = biharmonicMass u₀) ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
          biharmonicEnergy (by simp [hN] : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b
            (u t) =
            biharmonicEnergy (by simp [hN] : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b
              u₀) ∧
        (IsRadialH2 u₀ → ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → IsRadialH2 (u t)) ∧
        (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tmax →
          ∃ (ε δ : ℕ → ℝ) (U : ℕ → ℝ × EuclideanSpace ℝ (Fin N) → ℂ),
            (∀ k : ℕ, 0 < ε k) ∧ (∀ k : ℕ, 0 < δ k) ∧
            Tendsto ε atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
            (∀ k : ℕ, IsSmoothRegIBNLSSolution N b (ε k) (δ k) T (U k)) ∧
            (∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k ≥ K, ∀ t : ℝ, ∀ ht : t ∈ Set.Icc 0 T,
              ∀ hUk : IsSmoothRegIBNLSSolution N b (ε k) (δ k) T (U k),
                ‖ofContDiffMemLpH2
                  ((hUk.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
                    ContDiff ℝ 2 (fun x ↦ U k (t, x)))
                  (hUk.memLp t ht) (hUk.memLp_laplacian t ht) - u t‖ < η)) := by
  rw [IsEnergyCritIBNLSSolution]

/-- Non-trivial guard: no function is an energy-critical solution with `Tmax = 0`. -/
theorem not_isEnergyCritIBNLSSolution_zero_tmax {N : ℕ} (hN : 5 ≤ N) (b : ℝ)
    (u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) (u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    ¬ IsEnergyCritIBNLSSolution N hN b u₀ 0 u := fun h ↦
  (lt_irrefl (0 : ENNReal)) ((isEnergyCritIBNLSSolution_def N hN b u₀ 0 u).1 h).1

/-- Existence time `Tmax` of an energy-critical solution is positive. -/
theorem IsEnergyCritIBNLSSolution.pos_tmax {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u) :
    0 < Tmax := ((isEnergyCritIBNLSSolution_def N hN b u₀ Tmax u).1 hu).1

/-- Initial condition `u 0 = u₀`. -/
theorem IsEnergyCritIBNLSSolution.init {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u) :
    u 0 = u₀ := ((isEnergyCritIBNLSSolution_def N hN b u₀ Tmax u).1 hu).2.1

/-- `H^2` continuity of `u` on `[0, Tmax)`. -/
theorem IsEnergyCritIBNLSSolution.continuousOn {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u) :
    ContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax} :=
  ((isEnergyCritIBNLSSolution_def N hN b u₀ Tmax u).1 hu).2.2.1

/-- Conservation of mass along `[0, Tmax)`. -/
theorem IsEnergyCritIBNLSSolution.mass_const {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < Tmax) :
    biharmonicMass (u t) = biharmonicMass u₀ :=
  ((isEnergyCritIBNLSSolution_def N hN b u₀ Tmax u).1 hu).2.2.2.1 t ht0 htT

/-- Conservation of energy along `[0, Tmax)`. -/
theorem IsEnergyCritIBNLSSolution.energy_const {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u)
    (hn : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : ENNReal.ofReal t < Tmax) : biharmonicEnergy hn b (u t) = biharmonicEnergy hn b u₀ :=
  ((isEnergyCritIBNLSSolution_def N hN b u₀ Tmax u).1 hu).2.2.2.2.1 t ht0 htT

/-- Preservation of radial symmetry along `[0, Tmax)`. -/
theorem IsEnergyCritIBNLSSolution.radial_const {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u)
    (hrad : IsRadialH2 u₀) {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < Tmax) :
    IsRadialH2 (u t) :=
  ((isEnergyCritIBNLSSolution_def N hN b u₀ Tmax u).1 hu).2.2.2.2.2.1 hrad t ht0 htT

/-- Smooth `(ε_k, δ_k)`-regularized approximations converging uniformly to `u` in `H^2`. -/
theorem IsEnergyCritIBNLSSolution.exists_smoothReg_approx {N : ℕ} {hN : 5 ≤ N} {b : ℝ}
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u)
    {T : ℝ} (hT0 : 0 ≤ T) (hTT : ENNReal.ofReal T < Tmax) :
    ∃ (ε δ : ℕ → ℝ) (U : ℕ → ℝ × EuclideanSpace ℝ (Fin N) → ℂ),
      (∀ k : ℕ, 0 < ε k) ∧ (∀ k : ℕ, 0 < δ k) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k : ℕ, IsSmoothRegIBNLSSolution N b (ε k) (δ k) T (U k)) ∧
      (∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k ≥ K, ∀ t : ℝ, ∀ ht : t ∈ Set.Icc 0 T,
        ∀ hUk : IsSmoothRegIBNLSSolution N b (ε k) (δ k) T (U k),
          ‖ofContDiffMemLpH2
            ((hUk.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
              ContDiff ℝ 2 (fun x ↦ U k (t, x)))
            (hUk.memLp t ht) (hUk.memLp_laplacian t ht) - u t‖ < η) :=
  ((isEnergyCritIBNLSSolution_def N hN b u₀ Tmax u).1 hu).2.2.2.2.2.2 T hT0 hTT

end EnergyCritSolution

section VirialExtension

private lemma add_rpow_le_two_rpow' {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hm : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  refine (Real.rpow_le_rpow (add_nonneg hx hy) hm hp).trans ?_
  rw [Real.mul_rpow two_pos.le (hx.trans (le_max_left _ _))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le _)
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
  · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

private def virialQuadPart (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : ℝ :=
  -4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        sobolevH2Partial (EuclideanSpace.single j 1) u x *
        starRingEnd ℂ (sobolevH2Partial (EuclideanSpace.single k 1) u x)).re +
    (∫ x, Δ (Δ (Δ φ)) x * ‖sobolevH2Value u x‖ ^ 2) +
    8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        sobolevH2SecondPartial (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) u x *
        starRingEnd ℂ (sobolevH2SecondPartial (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) u x)).re -
    2 * (∫ x, Δ (Δ φ) x * ∑ j : Fin N,
        ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2)

private def virialNonlinRegPart (N : ℕ) (b ε δ : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : ℝ :=
  2 * (∫ x, Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
      ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
        ((‖sobolevH2Value u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
       (‖sobolevH2Value u x‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) *
         ‖sobolevH2Value u x‖ ^ 2)) +
    2 * (∫ x, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
      ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
        ((‖sobolevH2Value u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))))

private def virialNonlinEpsPart (N : ℕ) (b ε : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : ℝ :=
  -((8 - 2 * b) / ((N : ℝ) - b)) *
      (∫ x, Δ φ x * ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
        ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b)) -
    ((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) *
      (∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) *
        ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b))

private def virialNonlinLimPart (N : ℕ) (b : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : ℝ :=
  -((8 - 2 * b) / ((N : ℝ) - b)) *
      (∫ x, Δ φ x * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b)) -
    ((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) *
      (∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) *
        (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp N b))

private lemma ae_ne_zero_euclidean {N : ℕ} (hN : 5 ≤ N) :
    ∀ᵐ (x : EuclideanSpace ℝ (Fin N)) ∂volume, x ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    have h0 : 0 < N := by omega
    exact ⟨⟨0, EuclideanSpace.single ⟨0, h0⟩ 1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, h0⟩) h
      simp at this⟩⟩
  exact ae_iff.2 (by simp [measure_singleton])

private lemma eps_weight_le_rpow_neg_b {N : ℕ} {b ε : ℝ} (hb0 : 0 < b)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) ≤ ‖x‖ ^ (-b) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
  have hle := Real.rpow_le_rpow_of_nonpos hsq_pos (le_add_of_nonneg_right (sq_nonneg ε))
    (by linarith : -b / 2 ≤ 0)
  have hrw : (‖x‖ ^ 2) ^ (-b / 2) = ‖x‖ ^ (-b) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
  exact hrw ▸ hle

private abbrev DeltaRegBound (N : ℕ) (b A₁ A₂ α β : ℝ) : Prop :=
  ∀ δ s : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ s →
    |((s ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
        (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) - s ^ rellichSobolevExp N b| ≤
      A₁ * δ ^ α + A₂ * δ ^ β * s ^ rellichSobolevExp N b ∧
    |(s ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) * s ^ 2 - s ^ rellichSobolevExp N b| ≤
      A₁ * δ ^ α + A₂ * δ ^ β * s ^ rellichSobolevExp N b

private def deltaMajorant {N : ℕ} (b R A₁ A₂ α β δ : ℝ)
    (w_u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  A₁ * δ ^ α * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R).indicator
      (fun y ↦ ‖y‖ ^ (-b)) x +
    A₂ * δ ^ β * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b)

private lemma abs_f5_reg_sub_le {N : ℕ} (hN : 5 ≤ N) {b : ℝ} (hb0 : 0 < b) (hb4 : b < 4)
    (hN_b : 0 < (N : ℝ) - b) {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hΔ_cd4 : ContDiff ℝ 4 (Δ φ))
    {C R : ℝ} (hC0 : 0 ≤ C) (hΔ_b : ∀ x, |Δ φ x| ≤ C) (hΔ_out : ∀ x, R ≤ ‖x‖ → Δ φ x = 0)
    {A₁ A₂ α β ε δ : ℝ} (hδ_bd : DeltaRegBound N b A₁ A₂ α β) (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (hδ1 : δ ≤ 1) {w_u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hint_w : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b) volume)
    (hD₀_int : Integrable (deltaMajorant b R A₁ A₂ α β δ w_u) volume)
    (hD₀_nn : ∀ x, 0 ≤ deltaMajorant b R A₁ A₂ α β δ w_u x) :
    |2 * (∫ x, Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
            ((‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
              (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
           (‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) *
             ‖sobolevH2Value w_u x‖ ^ 2)) -
        (-((8 - 2 * b) / ((N : ℝ) - b)) * ∫ x, Δ φ x * ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b))| ≤
      (2 * C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1)) *
        ∫ x, deltaMajorant b R A₁ A₂ α β δ w_u x := by
  have hN_sub : 0 < (N : ℝ) - 4 := sub_pos.2 (by exact_mod_cast (by omega : 4 < N))
  set p : ℝ := rellichSobolevExp N b
  let f₅_reg : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
    ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
      ((‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
        (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
     (‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) * ‖sobolevH2Value w_u x‖ ^ 2)
  let f₅_0 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -(((4 - b) / ((N : ℝ) - b)) *
    (Δ φ x * ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ p)))
  have hf₅_pt : ∀ᵐ (x : EuclideanSpace ℝ (Fin N)) ∂volume, |f₅_reg x - f₅_0 x| ≤
      (C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1)) * deltaMajorant b R A₁ A₂ α β δ w_u x := by
    filter_upwards [ae_ne_zero_euclidean hN] with x hx
    rcases lt_or_ge ‖x‖ R with hxR | hxR
    · obtain ⟨hdA, hdB⟩ := hδ_bd δ ‖sobolevH2Value w_u x‖ hδ_pos hδ1 (norm_nonneg _)
      have halg : f₅_reg x - f₅_0 x = Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
            (((‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
              (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) - ‖sobolevH2Value w_u x‖ ^ p) -
           ((‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) *
             ‖sobolevH2Value w_u x‖ ^ 2 - ‖sobolevH2Value w_u x‖ ^ p)) := by
        dsimp only [f₅_reg, f₅_0]
        have hcoef : ((N : ℝ) - 4) / ((N : ℝ) - b) - 1 = -((4 - b) / ((N : ℝ) - b)) := by
          field_simp [hN_b.ne']; ring
        linear_combination Δ φ x * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          ‖sobolevH2Value w_u x‖ ^ p * hcoef
      rw [halg, abs_mul, abs_mul]
      set dA : ℝ := ((‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) - ‖sobolevH2Value w_u x‖ ^ p
      set dB : ℝ := (‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) *
          ‖sobolevH2Value w_u x‖ ^ 2 - ‖sobolevH2Value w_u x‖ ^ p
      have h2 : |(‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2)| ≤ ‖x‖ ^ (-b) := by
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact eps_weight_le_rpow_neg_b hb0 hx
      have h3 : |(((N : ℝ) - 4) / ((N : ℝ) - b)) * dA - dB| ≤
          (((N : ℝ) - 4) / ((N : ℝ) - b) + 1) *
            (A₁ * δ ^ α + A₂ * δ ^ β * ‖sobolevH2Value w_u x‖ ^ p) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (show 0 ≤ ((N : ℝ) - 4) / ((N : ℝ) - b) by positivity)]
        have hmulA := mul_le_mul_of_nonneg_left hdA
          (show 0 ≤ ((N : ℝ) - 4) / ((N : ℝ) - b) by positivity)
        linarith
      have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hxR.le
      have hmul_D : ‖x‖ ^ (-b) * (A₁ * δ ^ α + A₂ * δ ^ β * ‖sobolevH2Value w_u x‖ ^ p) =
          deltaMajorant b R A₁ A₂ α β δ w_u x := by
        dsimp only [deltaMajorant]; rw [Set.indicator_of_mem hmem]; ring
      calc |Δ φ x| * |(‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2)| * |(((N : ℝ) - 4) / ((N : ℝ) - b)) * dA - dB|
          ≤ (C * ‖x‖ ^ (-b)) * ((((N : ℝ) - 4) / ((N : ℝ) - b) + 1) *
              (A₁ * δ ^ α + A₂ * δ ^ β * ‖sobolevH2Value w_u x‖ ^ p)) :=
            mul_le_mul (mul_le_mul (hΔ_b x) h2 (abs_nonneg _) hC0) h3 (abs_nonneg _) (by positivity)
        _ = (C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1)) * deltaMajorant b R A₁ A₂ α β δ w_u x := by
            rw [← hmul_D]; ring
    · dsimp only [f₅_reg, f₅_0]; rw [hΔ_out x hxR]
      simp only [zero_mul, mul_zero, neg_zero, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (hD₀_nn x)
  have hc_rpow_b2 : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2)) :=
    ((continuous_norm.pow 2).add continuous_const).rpow_const fun x ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (sq_pos_of_pos hε_pos)).ne'
  have hm_vp : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖sobolevH2Value w_u x‖ ^ p) volume :=
    ((Lp.aestronglyMeasurable (sobolevH2Value w_u)).norm.aemeasurable.pow_const
      p).aestronglyMeasurable
  have hf₅_0_int : Integrable f₅_0 volume := by
    have hm : AEStronglyMeasurable f₅_0 volume :=
      ((hΔ_cd4.continuous.aestronglyMeasurable.mul
        (hc_rpow_b2.aestronglyMeasurable.mul hm_vp)).const_mul _).neg
    refine (hint_w.const_mul (((4 - b) / ((N : ℝ) - b)) * C)).mono' hm ?_
    filter_upwards [ae_ne_zero_euclidean hN] with x hx
    dsimp only [f₅_0]
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ (4 - b) / ((N : ℝ) - b) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 : |Δ φ x| ≤ C := hΔ_b x
    have h2 := eps_weight_le_rpow_neg_b (ε := ε) hb0 hx
    calc (4 - b) / ((N : ℝ) - b) *
          (|Δ φ x| * ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ p))
        ≤ (4 - b) / ((N : ℝ) - b) * (C * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p)) := by gcongr
      _ = (4 - b) / ((N : ℝ) - b) * C * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p) := by ring
  have hf₅_reg_int : Integrable f₅_reg volume := by
    have hm : AEStronglyMeasurable f₅_reg volume := by
      have hsn2 : AEMeasurable (fun x ↦ ‖sobolevH2Value w_u x‖ ^ 2) volume :=
        (continuous_pow 2).measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (sobolevH2Value w_u)).norm.aemeasurable
      exact (hΔ_cd4.continuous.mul hc_rpow_b2).aestronglyMeasurable.mul
        (((((hsn2.add_const (δ ^ 2)).pow_const (((N : ℝ) - b) / ((N : ℝ) - 4))).sub_const
            ((δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))).const_mul
            (((N : ℝ) - 4) / ((N : ℝ) - b))).sub
          (((hsn2.add_const (δ ^ 2)).pow_const ((4 - b) / ((N : ℝ) - 4))).mul
            hsn2)).aestronglyMeasurable
    refine (hf₅_0_int.abs.add (hD₀_int.const_mul
      (C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1)))).mono' hm ?_
    filter_upwards [hf₅_pt] with x hx
    rw [Real.norm_eq_abs]
    calc |f₅_reg x| = |(f₅_reg x - f₅_0 x) + f₅_0 x| := by ring_nf
      _ ≤ |f₅_reg x - f₅_0 x| + |f₅_0 x| := abs_add_le _ _
      _ ≤ |f₅_0 x| + (C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1)) *
            deltaMajorant b R A₁ A₂ α β δ w_u x := by linarith
  have heq_f5 : -((8 - 2 * b) / ((N : ℝ) - b)) *
      ∫ x, Δ φ x * ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ p) =
      2 * (∫ x, f₅_0 x) := by dsimp only [f₅_0]; rw [integral_neg, integral_const_mul]; ring
  change |2 * (∫ x, f₅_reg x) - _| ≤ _
  rw [heq_f5, ← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    ← integral_sub hf₅_reg_int hf₅_0_int]
  calc 2 * |∫ x, f₅_reg x - f₅_0 x|
      ≤ 2 * ∫ x, |f₅_reg x - f₅_0 x| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ ≤ 2 * ∫ x, (C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1)) *
          deltaMajorant b R A₁ A₂ α β δ w_u x :=
        mul_le_mul_of_nonneg_left (integral_mono_ae (hf₅_reg_int.sub hf₅_0_int).abs
          (hD₀_int.const_mul _) hf₅_pt) (by norm_num)
    _ = (2 * C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1)) *
          ∫ x, deltaMajorant b R A₁ A₂ α β δ w_u x := by rw [integral_const_mul]; ring

private lemma abs_f6_reg_sub_le {N : ℕ} (hN : 5 ≤ N) {b : ℝ} (hb0 : 0 < b) (hN_b : 0 < (N : ℝ) - b)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hgrad_c : Continuous (∇ φ))
    (hrad_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) volume)
    {C R : ℝ} (hC0 : 0 ≤ C) (hrad_b : ∀ x, |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| ≤ C)
    (hgrad_out : ∀ x, R ≤ ‖x‖ → ∇ φ x = 0) {A₁ A₂ α β ε δ : ℝ}
    (hδ_bd : DeltaRegBound N b A₁ A₂ α β) (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1)
    {w_u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hint_w : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b) volume)
    (hD₀_int : Integrable (deltaMajorant b R A₁ A₂ α β δ w_u) volume)
    (hD₀_nn : ∀ x, 0 ≤ deltaMajorant b R A₁ A₂ α β δ w_u x) :
    |2 * (∫ x, (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
          ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
            ((‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
              (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))))) -
        (-((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) *
          ∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) *
            ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b))| ≤
      (2 * C * b * (((N : ℝ) - 4) / ((N : ℝ) - b))) *
        ∫ x, deltaMajorant b R A₁ A₂ α β δ w_u x := by
  have hN_sub : 0 < (N : ℝ) - 4 := sub_pos.2 (by exact_mod_cast (by omega : 4 < N))
  set p : ℝ := rellichSobolevExp N b
  let f₆_reg : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (-b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) *
      ((((N : ℝ) - 4) / ((N : ℝ) - b)) *
        ((‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))))
  let f₆_0 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -(b * (((N : ℝ) - 4) / ((N : ℝ) - b))) *
    ((⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) *
      ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ p))
  have hf₆_pt : ∀ᵐ (x : EuclideanSpace ℝ (Fin N)) ∂volume, |f₆_reg x - f₆_0 x| ≤
      (C * b * (((N : ℝ) - 4) / ((N : ℝ) - b))) * deltaMajorant b R A₁ A₂ α β δ w_u x := by
    filter_upwards [ae_ne_zero_euclidean hN] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rcases lt_or_ge ‖x‖ R with hxR | hxR
    · obtain ⟨hdA, _⟩ := hδ_bd δ ‖sobolevH2Value w_u x‖ hδ_pos hδ1 (norm_nonneg _)
      have hε_pow : (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) =
          (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) / (‖x‖ ^ 2 + ε ^ 2) := by
        have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
        rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg hpos.le, Real.rpow_one,
          ← div_eq_mul_inv]
      have halg : f₆_reg x - f₆_0 x =
          -b * (((N : ℝ) - 4) / ((N : ℝ) - b)) * (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) *
            (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
            (((‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
              (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) - ‖sobolevH2Value w_u x‖ ^ p) := by
        dsimp only [f₆_reg, f₆_0]; rw [hε_pow]
        field_simp [hx_pos.ne', (show 0 < ‖x‖ ^ 2 + ε ^ 2 by positivity).ne']; ring
      rw [halg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hb0.le,
        abs_of_nonneg (show 0 ≤ ((N : ℝ) - 4) / ((N : ℝ) - b) by positivity),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      set dA : ℝ := ((‖sobolevH2Value w_u x‖ ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
          (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) - ‖sobolevH2Value w_u x‖ ^ p
      have h1 : |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| ≤ C := hrad_b x
      have h2 : |‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
      have h3 : (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) ≤ ‖x‖ ^ (-b) := eps_weight_le_rpow_neg_b hb0 hx
      have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hxR.le
      have hmul_D : ‖x‖ ^ (-b) * (A₁ * δ ^ α + A₂ * δ ^ β * ‖sobolevH2Value w_u x‖ ^ p) =
          deltaMajorant b R A₁ A₂ α β δ w_u x := by
        dsimp only [deltaMajorant]; rw [Set.indicator_of_mem hmem]; ring
      calc b * (((N : ℝ) - 4) / ((N : ℝ) - b)) * |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| *
            |‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)| * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * |dA|
          ≤ b * (((N : ℝ) - 4) / ((N : ℝ) - b)) * C * 1 * ‖x‖ ^ (-b) *
              (A₁ * δ ^ α + A₂ * δ ^ β * ‖sobolevH2Value w_u x‖ ^ p) := by gcongr
        _ = (C * b * (((N : ℝ) - 4) / ((N : ℝ) - b))) *
              deltaMajorant b R A₁ A₂ α β δ w_u x := by rw [← hmul_D]; ring
    · dsimp only [f₆_reg, f₆_0]; rw [hgrad_out x hxR]
      simp only [inner_zero_left, zero_div, zero_mul, mul_zero, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (hD₀_nn x)
  have hc_rpow_b2 : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2)) :=
    ((continuous_norm.pow 2).add continuous_const).rpow_const fun x ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (sq_pos_of_pos hε_pos)).ne'
  have hm_vp : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖sobolevH2Value w_u x‖ ^ p) volume :=
    ((Lp.aestronglyMeasurable (sobolevH2Value w_u)).norm.aemeasurable.pow_const
      p).aestronglyMeasurable
  have hf₆_0_int : Integrable f₆_0 volume := by
    have hm : AEStronglyMeasurable f₆_0 volume :=
      (((hrad_meas.mul (((continuous_norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
        fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖)
          (sq_pos_of_pos hε_pos)).ne').aestronglyMeasurable)).mul
        (hc_rpow_b2.aestronglyMeasurable.mul hm_vp)).const_mul _)
    refine (hint_w.const_mul (b * (((N : ℝ) - 4) / ((N : ℝ) - b)) * C)).mono' hm ?_
    filter_upwards [ae_ne_zero_euclidean hN] with x hx
    dsimp only [f₆_0]
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (show 0 ≤ b * (((N : ℝ) - 4) / ((N : ℝ) - b)) by positivity),
      abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ ‖x‖ ^ 2 + ε ^ 2 by positivity) _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h12 : |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| * |‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)| ≤ C * 1 :=
      mul_le_mul (hrad_b x) (by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
        (abs_nonneg _) hC0
    have h3p : (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ p ≤
        ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p :=
      mul_le_mul_of_nonneg_right (eps_weight_le_rpow_neg_b hb0 hx)
        (Real.rpow_nonneg (norm_nonneg _) _)
    calc b * (((N : ℝ) - 4) / ((N : ℝ) - b)) *
          (|⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| * |‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)| *
            ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ p))
        ≤ b * (((N : ℝ) - 4) / ((N : ℝ) - b)) *
            (C * 1 * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h12 h3p (by positivity) (by positivity)) (by positivity)
      _ = b * (((N : ℝ) - 4) / ((N : ℝ) - b)) * C *
            (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p) := by ring
  have hf₆_reg_int : Integrable f₆_reg volume := by
    have hm : AEStronglyMeasurable f₆_reg volume := by
      have hc_x : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
          -b * (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2 - 1) * ⟪∇ φ x, x⟫_ℝ) :=
        (continuous_const.mul (((continuous_norm.pow 2).add continuous_const).rpow_const
          fun x ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖)
            (sq_pos_of_pos hε_pos)).ne')).mul (hgrad_c.inner continuous_id)
      have hsn2 : AEMeasurable (fun x ↦ ‖sobolevH2Value w_u x‖ ^ 2) volume :=
        (continuous_pow 2).measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (sobolevH2Value w_u)).norm.aemeasurable
      exact hc_x.aestronglyMeasurable.mul
        ((((hsn2.add_const (δ ^ 2)).pow_const (((N : ℝ) - b) / ((N : ℝ) - 4))).sub_const
          ((δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)))).const_mul
          (((N : ℝ) - 4) / ((N : ℝ) - b))).aestronglyMeasurable
    refine (hf₆_0_int.abs.add
      (hD₀_int.const_mul (C * b * (((N : ℝ) - 4) / ((N : ℝ) - b))))).mono' hm ?_
    filter_upwards [hf₆_pt] with x hx
    rw [Real.norm_eq_abs]
    calc |f₆_reg x| = |(f₆_reg x - f₆_0 x) + f₆_0 x| := by ring_nf
      _ ≤ |f₆_reg x - f₆_0 x| + |f₆_0 x| := abs_add_le _ _
      _ ≤ |f₆_0 x| + (C * b * (((N : ℝ) - 4) / ((N : ℝ) - b))) *
            deltaMajorant b R A₁ A₂ α β δ w_u x := by linarith
  have heq_f6 : -((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) *
      ∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) *
        ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ p) =
      2 * (∫ x, f₆_0 x) := by dsimp only [f₆_0]; rw [integral_const_mul]; ring
  change |2 * (∫ x, f₆_reg x) - _| ≤ _
  rw [heq_f6, ← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    ← integral_sub hf₆_reg_int hf₆_0_int]
  calc 2 * |∫ x, f₆_reg x - f₆_0 x|
      ≤ 2 * ∫ x, |f₆_reg x - f₆_0 x| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ ≤ 2 * ∫ x, (C * b * (((N : ℝ) - 4) / ((N : ℝ) - b))) *
          deltaMajorant b R A₁ A₂ α β δ w_u x :=
        mul_le_mul_of_nonneg_left (integral_mono_ae (hf₆_reg_int.sub hf₆_0_int).abs
          (hD₀_int.const_mul _) hf₆_pt) (by norm_num)
    _ = (2 * C * b * (((N : ℝ) - 4) / ((N : ℝ) - b))) *
          ∫ x, deltaMajorant b R A₁ A₂ α β δ w_u x := by rw [integral_const_mul]; ring

private lemma abs_virialNonlinRegPart_sub_eps_le {N : ℕ} (hN : 5 ≤ N) {b : ℝ}
    (hb0 : 0 < b) (hb4 : b < 4) (hN_b : 0 < (N : ℝ) - b) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΔ_cd4 : ContDiff ℝ 4 (Δ φ)) (hgrad_c : Continuous (∇ φ))
    (hrad_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) volume)
    {C R : ℝ} (hC0 : 0 ≤ C) (hΔ_b : ∀ x, |Δ φ x| ≤ C) (hΔ_out : ∀ x, R ≤ ‖x‖ → Δ φ x = 0)
    (hrad_b : ∀ x, |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| ≤ C) (hgrad_out : ∀ x, R ≤ ‖x‖ → ∇ φ x = 0)
    (hrad_int_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ (-b))
      (Metric.closedBall 0 R) volume)
    {A₁ A₂ α β ε δ Krel Cw : ℝ} (hA₁0 : 0 ≤ A₁) (hA₂0 : 0 ≤ A₂)
    (hδ_bd : DeltaRegBound N b A₁ A₂ α β) (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1)
    (hCw_pos : 0 < Cw)
    (hCw_ge : 2 * C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1) +
        2 * C * b * (((N : ℝ) - 4) / ((N : ℝ) - b)) ≤ Cw)
    {w_u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hrel_w : (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b) ≤ Krel)
    (hint_w : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b) volume) :
    |virialNonlinRegPart N b ε δ φ w_u - virialNonlinEpsPart N b ε φ w_u| ≤
      Cw * (A₁ * (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ‖x‖ ^ (-b)) *
          δ ^ α) + Cw * (A₂ * Krel * δ ^ β) := by
  have hint_ball_0 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R).indicator
        (fun y ↦ ‖y‖ ^ (-b)) x) volume :=
    hrad_int_ball.integrable_indicator measurableSet_closedBall
  have hD₀_int : Integrable (deltaMajorant b R A₁ A₂ α β δ w_u) volume :=
    (hint_ball_0.const_mul (A₁ * δ ^ α)).add (hint_w.const_mul (A₂ * δ ^ β))
  have hD₀_nn : ∀ x, 0 ≤ deltaMajorant b R A₁ A₂ α β δ w_u x := fun x ↦
    add_nonneg (mul_nonneg (mul_nonneg hA₁0 (Real.rpow_nonneg hδ_pos.le _))
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) x))
      (mul_nonneg (mul_nonneg hA₂0 (Real.rpow_nonneg hδ_pos.le _)) (by positivity))
  have hD₀_val : ∫ x, deltaMajorant b R A₁ A₂ α β δ w_u x =
      A₁ * (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ‖x‖ ^ (-b)) * δ ^ α +
        A₂ * (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b) * δ ^ β := by
    dsimp only [deltaMajorant]
    rw [integral_add (hint_ball_0.const_mul _) (hint_w.const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator measurableSet_closedBall]
    ring
  have hD₀_le : (2 * C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1) +
      2 * C * b * (((N : ℝ) - 4) / ((N : ℝ) - b))) *
        (∫ x, deltaMajorant b R A₁ A₂ α β δ w_u x) ≤
      Cw * (A₁ * (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ‖x‖ ^ (-b)) *
          δ ^ α) + Cw * (A₂ * Krel * δ ^ β) := by
    have h_int_le : ∫ x, deltaMajorant b R A₁ A₂ α β δ w_u x ≤
        A₁ * (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ‖x‖ ^ (-b)) * δ ^ α +
          A₂ * Krel * δ ^ β := by
      rw [hD₀_val]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrel_w hA₂0)
          (Real.rpow_nonneg hδ_pos.le _)) _
    exact (mul_le_mul hCw_ge h_int_le (integral_nonneg hD₀_nn) hCw_pos.le).trans_eq (by ring)
  have h₅ := abs_f5_reg_sub_le hN hb0 hb4 hN_b hΔ_cd4 hC0 hΔ_b hΔ_out hδ_bd hε_pos hδ_pos hδ1
    hint_w hD₀_int hD₀_nn
  have h₆ := abs_f6_reg_sub_le hN hb0 hN_b hgrad_c hrad_meas hC0 hrad_b hgrad_out hδ_bd hε_pos
    hδ_pos hδ1 hint_w hD₀_int hD₀_nn
  rw [virialNonlinRegPart, virialNonlinEpsPart,
    show ∀ a₁ a₂ b₁ c₂ I₂ : ℝ, (a₁ + a₂) - (b₁ - c₂ * I₂) =
      (a₁ - b₁) + (a₂ - (-c₂ * I₂)) by intros; ring]
  exact (abs_add_le _ _).trans (((add_le_add h₅ h₆).trans_eq (by ring)).trans hD₀_le)

private lemma abs_weighted_eps_integral_sub_le {N : ℕ} (hN : 5 ≤ N) {b : ℝ}
    (hb0 : 0 < b) (hb4 : b < 4) {C ε r Krel : ℝ} (hC0 : 0 ≤ C) (hε_pos : 0 < ε) (hr_pos : 0 < r)
    {w_u u_t : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hrel_w : (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b) ≤ Krel)
    (hint_w : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b) volume)
    (hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ rellichSobolevExp N b) volume)
    (w : EuclideanSpace ℝ (Fin N) → ℝ) (hw : AEStronglyMeasurable w volume) (hwC : ∀ x, |w x| ≤ C)
    (γ : ℝ) (hγ0 : 0 ≤ γ)
    (h_diff_ball : ∀ᵐ (x : EuclideanSpace ℝ (Fin N)) ∂volume,
      |((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ γ) - ‖x‖ ^ (-b)| ≤ ‖x‖ ^ (-b) ∧
      (r ≤ ‖x‖ →
        |((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
            (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ γ) - ‖x‖ ^ (-b)| ≤
          (b / 2 + 1) * (ε ^ 2 / r ^ 2) * ‖x‖ ^ (-b))) :
    |(∫ x, w x * (((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
        (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ γ) *
          ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b)) -
      (∫ x, w x * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b))| ≤
      C * ((2 ^ rellichSobolevExp N b *
            (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ rellichSobolevExp N b) +
          2 ^ rellichSobolevExp N b *
            (∫ x in Metric.ball 0 r, ‖x‖ ^ (-b) *
              ‖sobolevH2Value u_t x‖ ^ rellichSobolevExp N b)) +
        (b / 2 + 1) * (ε ^ 2 / r ^ 2) * Krel) := by
  have hfin : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by simp [hN]
  have hfin_eq : rellichSobolevExp (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b =
      rellichSobolevExp N b := by simp
  set p : ℝ := rellichSobolevExp N b
  have hp_pos : 0 < p := rellichSobolevExp_pos hN hb4.le
  have h_ae_ne := ae_ne_zero_euclidean hN
  have hc_rpow_b2 : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
      (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2)) :=
    ((continuous_norm.pow 2).add continuous_const).rpow_const fun x ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (sq_pos_of_pos hε_pos)).ne'
  have hm_vp : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖sobolevH2Value w_u x‖ ^ p) volume :=
    ((Lp.aestronglyMeasurable (sobolevH2Value w_u)).norm.aemeasurable.pow_const
      p).aestronglyMeasurable
  have h_int1 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      w x * (((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
        (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ γ) * ‖sobolevH2Value w_u x‖ ^ p)) volume := by
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
        w x * (((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ γ) * ‖sobolevH2Value w_u x‖ ^ p)) volume :=
      hw.mul (((hc_rpow_b2.mul
        (((continuous_norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
          fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖)
            (sq_pos_of_pos hε_pos)).ne').rpow_const
              fun _ ↦ Or.inr hγ0)).aestronglyMeasurable).mul hm_vp)
    refine (hint_w.const_mul C).mono' hm ?_
    filter_upwards [h_ae_ne] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _)),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hrat1 : (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ γ ≤ 1 :=
      Real.rpow_le_one (by positivity)
        (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)) hγ0
    have hε1 : (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ γ ≤ ‖x‖ ^ (-b) :=
      (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hrat1).trans
        (eps_weight_le_rpow_neg_b hb0 hx)
    exact mul_le_mul (hwC x)
      (mul_le_mul_of_nonneg_right hε1 (Real.rpow_nonneg (norm_nonneg _) _))
      (by positivity) hC0
  have h_int2 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      w x * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p)) volume := by
    refine (hint_w.const_mul C).mono' (hw.mul hint_w.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul_of_nonneg_right (hwC x) (by positivity)
  have hint_diff : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ p) volume := by
    simpa only [hfin_eq] using
      integrable_weightedRellichSobolev_of_h2 hfin hb0.le hb4.le (w_u - u_t)
  let B_dom : EuclideanSpace ℝ (Fin N) → ℝ := (fun x ↦
    C * ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r).indicator
      (fun y ↦ 2 ^ p * (‖y‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) y‖ ^ p +
        ‖y‖ ^ (-b) * ‖sobolevH2Value u_t y‖ ^ p)) x +
      (b / 2 + 1) * (ε ^ 2 / r ^ 2) * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p)))
  have hB_int : Integrable B_dom volume :=
    ((((hint_diff.add hint_u).const_mul (2 ^ p)).indicator measurableSet_ball).add
      (hint_w.const_mul ((b / 2 + 1) * (ε ^ 2 / r ^ 2)))).const_mul C
  have hae_sub : (sobolevH2Value (w_u - u_t) : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
      fun x ↦ sobolevH2Value w_u x - sobolevH2Value u_t x := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  have hpt_bd : ∀ᵐ (x : EuclideanSpace ℝ (Fin N)) ∂volume,
      |w x * (((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ γ) * ‖sobolevH2Value w_u x‖ ^ p) -
        w x * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p)| ≤ B_dom x := by
    filter_upwards [h_diff_ball, hae_sub] with x hx_ball hx_sub
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    set diff_x : ℝ := |((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
        (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ γ) - ‖x‖ ^ (-b)|
    by_cases hxr : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r
    · have hnorm_vk : ‖sobolevH2Value w_u x‖ ^ p ≤
          2 ^ p * (‖sobolevH2Value (w_u - u_t) x‖ ^ p + ‖sobolevH2Value u_t x‖ ^ p) := by
        have h1 : ‖sobolevH2Value w_u x‖ ≤
            ‖sobolevH2Value (w_u - u_t) x‖ + ‖sobolevH2Value u_t x‖ := by
          rw [hx_sub]; exact norm_le_norm_sub_add _ _
        exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le).trans
          (add_rpow_le_two_rpow' hp_pos.le (norm_nonneg _) (norm_nonneg _))
      have h1 : diff_x * ‖sobolevH2Value w_u x‖ ^ p ≤
          2 ^ p * (‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ p +
            ‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ p) :=
        ((mul_le_mul_of_nonneg_right hx_ball.1 (Real.rpow_nonneg (norm_nonneg _) _)).trans
          (mul_le_mul_of_nonneg_left hnorm_vk
            (Real.rpow_nonneg (norm_nonneg x) _))).trans_eq (by ring)
      refine (mul_le_mul (hwC x) h1 (by positivity) hC0).trans ?_
      dsimp only [B_dom]; rw [Set.indicator_of_mem hxr]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC0
    · have hxr' : r ≤ ‖x‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxr
      have h1 : diff_x ≤ (b / 2 + 1) * (ε ^ 2 / r ^ 2) * ‖x‖ ^ (-b) := hx_ball.2 hxr'
      have h1_mul : diff_x * ‖sobolevH2Value w_u x‖ ^ p ≤
          (b / 2 + 1) * (ε ^ 2 / r ^ 2) * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p) :=
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (by ring)
      refine (mul_le_mul (hwC x) h1_mul (by positivity) hC0).trans_eq ?_
      dsimp only [B_dom]; rw [Set.indicator_of_notMem hxr, zero_add]
  have hB_int_val : ∫ x, B_dom x ≤
      C * ((2 ^ p * (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ p) +
          2 ^ p * (∫ x in Metric.ball 0 r, ‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ p)) +
        (b / 2 + 1) * (ε ^ 2 / r ^ 2) * Krel) := by
    have hint_ind : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r).indicator (fun y ↦ 2 ^ p *
          (‖y‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) y‖ ^ p +
            ‖y‖ ^ (-b) * ‖sobolevH2Value u_t y‖ ^ p)) x) volume :=
      ((hint_diff.add hint_u).const_mul (2 ^ p)).indicator measurableSet_ball
    have hint_w_c : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
        (b / 2 + 1) * (ε ^ 2 / r ^ 2) * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p)) volume :=
      hint_w.const_mul ((b / 2 + 1) * (ε ^ 2 / r ^ 2))
    dsimp only [B_dom]
    rw [integral_const_mul, integral_add hint_ind hint_w_c,
      integral_indicator measurableSet_ball, integral_const_mul, integral_const_mul,
      integral_add hint_diff.integrableOn hint_u.integrableOn]
    have hdiff_set : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
        ‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ p ≤
        ∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ p :=
      setIntegral_le_integral hint_diff (Eventually.of_forall fun _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    have h1 : 2 ^ p * ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
          ‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ p) +
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
          ‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ p)) ≤
        2 ^ p * (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ p) +
          2 ^ p * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
            ‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ p) := by
      rw [mul_add]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left hdiff_set (Real.rpow_nonneg two_pos.le p)) _
    have h2 : (b / 2 + 1) * (ε ^ 2 / r ^ 2) *
        (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p) ≤
        (b / 2 + 1) * (ε ^ 2 / r ^ 2) * Krel :=
      mul_le_mul_of_nonneg_left hrel_w (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC0
  rw [← integral_sub h_int1 h_int2]
  exact (abs_integral_le_integral_abs.trans
    (integral_mono_ae (h_int1.sub h_int2).abs hB_int hpt_bd)).trans hB_int_val

private lemma abs_virialNonlinEpsPart_sub_lim_le {N : ℕ} (hN : 5 ≤ N) {b : ℝ}
    (hb0 : 0 < b) (hb4 : b < 4) (hN_b : 0 < (N : ℝ) - b) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΔ_cd4 : ContDiff ℝ 4 (Δ φ))
    (hrad_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) volume)
    {C ε r Krel : ℝ} (hC0 : 0 ≤ C) (hε_pos : 0 < ε) (hr_pos : 0 < r) (hΔ_b : ∀ x, |Δ φ x| ≤ C)
    (hrad_b : ∀ x, |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| ≤ C) {w_u u_t : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hrel_w : (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b) ≤ Krel)
    (hint_w : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ rellichSobolevExp N b) volume)
    (hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ rellichSobolevExp N b) volume) :
    |virialNonlinEpsPart N b ε φ w_u - virialNonlinLimPart N b φ w_u| ≤
      ((|8 - 2 * b| / ((N : ℝ) - b)) + (2 * b * ((N : ℝ) - 4) / ((N : ℝ) - b))) *
        (C * ((2 ^ rellichSobolevExp N b *
              (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ rellichSobolevExp N b) +
            2 ^ rellichSobolevExp N b * (∫ x in Metric.ball 0 r,
              ‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ rellichSobolevExp N b)) +
          (b / 2 + 1) * (ε ^ 2 / r ^ 2) * Krel)) := by
  have hN_sub : 0 < (N : ℝ) - 4 := sub_pos.2 (by exact_mod_cast (by omega : 4 < N))
  set p : ℝ := rellichSobolevExp N b
  have h_ae_ne := ae_ne_zero_euclidean hN
  have h_diff_ball_0 : ∀ᵐ (x : EuclideanSpace ℝ (Fin N)) ∂volume,
      |((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ (0 : ℝ)) - ‖x‖ ^ (-b)| ≤
        ‖x‖ ^ (-b) ∧
      (r ≤ ‖x‖ → |((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ (0 : ℝ)) - ‖x‖ ^ (-b)| ≤
        (b / 2 + 1) * (ε ^ 2 / r ^ 2) * ‖x‖ ^ (-b)) := by
    filter_upwards [h_ae_ne] with x hx
    simp only [Real.rpow_zero, mul_one]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hle : (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) ≤ ‖x‖ ^ (-b) := eps_weight_le_rpow_neg_b hb0 hx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    refine ⟨sub_le_self _ (Real.rpow_nonneg (by positivity) _), fun hxr ↦ ?_⟩
    have hsplit : ‖x‖ ^ (-b) - (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) =
        ‖x‖ ^ (-b) * (1 - (1 + (ε / ‖x‖) ^ 2) ^ (-(b / 2))) := by
      have hx2 : ‖x‖ ^ 2 + ε ^ 2 = ‖x‖ ^ 2 * (1 + (ε / ‖x‖) ^ 2) := by field_simp [hx_pos.ne']
      have hrw1 : (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) =
          ‖x‖ ^ (-b) * (1 + (ε / ‖x‖) ^ 2) ^ (-(b / 2)) := by
        rw [hx2, Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast ‖x‖ 2,
          ← Real.rpow_mul hx_pos.le, show ((2 : ℕ) : ℝ) * (-b / 2) = -b by push_cast; ring,
          show -b / 2 = -(b / 2) by ring]
      rw [hrw1]; ring
    rw [hsplit]
    have hmvt := (one_sub_one_add_rpow_neg_le (show 0 ≤ b / 2 by positivity)
      (sq_nonneg (ε / ‖x‖))).2
    have hdiv_r : (ε / ‖x‖) ^ 2 ≤ ε ^ 2 / r ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr_pos) (by gcongr)
    calc ‖x‖ ^ (-b) * (1 - (1 + (ε / ‖x‖) ^ 2) ^ (-(b / 2)))
        ≤ ‖x‖ ^ (-b) * (b / 2 * (ε / ‖x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hmvt (Real.rpow_nonneg (norm_nonneg x) _)
      _ ≤ ‖x‖ ^ (-b) * ((b / 2 + 1) * (ε ^ 2 / r ^ 2)) := by gcongr; linarith
      _ = (b / 2 + 1) * (ε ^ 2 / r ^ 2) * ‖x‖ ^ (-b) := by ring
  have h_diff_ball_1 : ∀ᵐ (x : EuclideanSpace ℝ (Fin N)) ∂volume,
      |((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ (1 : ℝ)) - ‖x‖ ^ (-b)| ≤
        ‖x‖ ^ (-b) ∧
      (r ≤ ‖x‖ → |((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ (1 : ℝ)) - ‖x‖ ^ (-b)| ≤
        (b / 2 + 1) * (ε ^ 2 / r ^ 2) * ‖x‖ ^ (-b)) := by
    filter_upwards [h_ae_ne] with x hx
    simp only [Real.rpow_one]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hrat : ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    have hle : (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ≤ ‖x‖ ^ (-b) :=
      (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hrat).trans
        (eps_weight_le_rpow_neg_b hb0 hx)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    refine ⟨sub_le_self _ (by positivity), fun hxr ↦ ?_⟩
    have hsplit : ‖x‖ ^ (-b) - (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) =
        ‖x‖ ^ (-b) * (1 - (1 + (ε / ‖x‖) ^ 2) ^ (-(b / 2 + 1))) := by
      have hx2 : ‖x‖ ^ 2 + ε ^ 2 = ‖x‖ ^ 2 * (1 + (ε / ‖x‖) ^ 2) := by field_simp [hx_pos.ne']
      have h1 : (‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) = ‖x‖ ^ (-b) * (1 + (ε / ‖x‖) ^ 2) ^ (-(b / 2)) := by
        rw [hx2, Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast ‖x‖ 2,
          ← Real.rpow_mul hx_pos.le, show ((2 : ℕ) : ℝ) * (-b / 2) = -b by push_cast; ring,
          show -b / 2 = -(b / 2) by ring]
      have h2 : ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) = (1 + (ε / ‖x‖) ^ 2) ^ (-1 : ℝ) := by
        rw [hx2, Real.rpow_neg (by positivity), Real.rpow_one, div_mul_eq_div_div,
          div_self (sq_pos_of_pos hx_pos).ne', one_div]
      rw [h1, h2, mul_assoc, ← Real.rpow_add (by positivity)]
      have hexp' : -(b / 2) + -1 = -(b / 2 + 1) := by ring
      rw [hexp']; ring
    rw [hsplit]
    have hmvt := (one_sub_one_add_rpow_neg_le (show 0 ≤ b / 2 + 1 by positivity)
      (sq_nonneg (ε / ‖x‖))).2
    have hdiv_r : (ε / ‖x‖) ^ 2 ≤ ε ^ 2 / r ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr_pos) (by gcongr)
    calc ‖x‖ ^ (-b) * (1 - (1 + (ε / ‖x‖) ^ 2) ^ (-(b / 2 + 1)))
        ≤ ‖x‖ ^ (-b) * ((b / 2 + 1) * (ε / ‖x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hmvt (Real.rpow_nonneg (norm_nonneg x) _)
      _ ≤ ‖x‖ ^ (-b) * ((b / 2 + 1) * (ε ^ 2 / r ^ 2)) := by gcongr
      _ = (b / 2 + 1) * (ε ^ 2 / r ^ 2) * ‖x‖ ^ (-b) := by ring
  have hb5 := abs_weighted_eps_integral_sub_le hN hb0 hb4 hC0 hε_pos hr_pos hrel_w hint_w hint_u
    (Δ φ) hΔ_cd4.continuous.aestronglyMeasurable hΔ_b 0 le_rfl h_diff_ball_0
  have hb6 := abs_weighted_eps_integral_sub_le hN hb0 hb4 hC0 hε_pos hr_pos hrel_w hint_w hint_u
    (fun x ↦ ⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) hrad_meas hrad_b 1 zero_le_one h_diff_ball_1
  simp only [Real.rpow_zero, mul_one, Real.rpow_one] at hb5 hb6
  set B_ε : ℝ := C * ((2 ^ p * (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (w_u - u_t) x‖ ^ p) +
      2 ^ p * (∫ x in Metric.ball 0 r, ‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ p)) +
    (b / 2 + 1) * (ε ^ 2 / r ^ 2) * Krel)
  have hb6' : |(∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) *
        ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ p)) -
      (∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p))| ≤ B_ε := by
    have heq_f : (fun x : EuclideanSpace ℝ (Fin N) ↦
        (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) *
          ((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) * ‖sobolevH2Value w_u x‖ ^ p)) =
        fun x ↦ (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (((‖x‖ ^ 2 + ε ^ 2) ^ (-b / 2) *
          (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2))) * ‖sobolevH2Value w_u x‖ ^ p) := by ext x; ring
    rw [heq_f]; exact hb6
  have hc5_abs : |((8 - 2 * b) / ((N : ℝ) - b))| = |8 - 2 * b| / ((N : ℝ) - b) := by
    rw [abs_div, abs_of_pos hN_b]
  have hc6_abs : |((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b))| =
      (2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b) := abs_of_pos (by positivity)
  dsimp only [virialNonlinEpsPart, virialNonlinLimPart]
  rw [show ∀ c₅ c₆ a₁ a₂ b₁ b₂ : ℝ, (-c₅ * a₁ - c₆ * b₁) - (-c₅ * a₂ - c₆ * b₂) =
    (-c₅) * (a₁ - a₂) + (-c₆) * (b₁ - b₂) by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_neg, hc5_abs, hc6_abs]
  calc (|8 - 2 * b| / ((N : ℝ) - b)) * |_ - _| + ((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) * |_ - _|
      ≤ (|8 - 2 * b| / ((N : ℝ) - b)) * B_ε + ((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) * B_ε :=
        add_le_add (mul_le_mul_of_nonneg_left hb5 (by positivity))
          (mul_le_mul_of_nonneg_left hb6' (by positivity))
    _ = ((|8 - 2 * b| / ((N : ℝ) - b)) + (2 * b * ((N : ℝ) - 4) / ((N : ℝ) - b))) * B_ε := by ring

private lemma abs_virialNonlinLimPart_sub_le {N : ℕ} (hN : 5 ≤ N) {b : ℝ}
    (hb0 : 0 < b) (hb4 : b < 4) (hN_b : 0 < (N : ℝ) - b) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΔ_cd4 : ContDiff ℝ 4 (Δ φ))
    (hrad_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) volume)
    {C θ : ℝ} (hΔ_b : ∀ x, |Δ φ x| ≤ C) (hrad_b : ∀ x, |⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2| ≤ C)
    (hθ_pos : 0 < θ) (w_u u_t : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    |virialNonlinLimPart N b φ w_u - virialNonlinLimPart N b φ u_t| ≤
      ((|8 - 2 * b| / ((N : ℝ) - b)) + (2 * b * ((N : ℝ) - 4) / ((N : ℝ) - b))) *
        (C * (rellichSobolevExp N b * θ * 2 ^ rellichSobolevExp N b *
            (rellichSobolevOptimalConst (EuclideanSpace ℝ (Fin N)) b *
                ‖sobolevH2Laplacian w_u‖ ^ rellichSobolevExp N b +
              rellichSobolevOptimalConst (EuclideanSpace ℝ (Fin N)) b *
                ‖sobolevH2Laplacian u_t‖ ^ rellichSobolevExp N b) +
          θ ^ (-rellichSobolevExp N b) * (rellichSobolevOptimalConst (EuclideanSpace ℝ (Fin N)) b *
            ‖sobolevH2Laplacian (w_u - u_t)‖ ^ rellichSobolevExp N b))) := by
  have hfin : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by simp [hN]
  have hfin_eq : rellichSobolevExp (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b =
      rellichSobolevExp N b := by simp
  have hN_sub : 0 < (N : ℝ) - 4 := sub_pos.2 (by exact_mod_cast (by omega : 4 < N))
  set p : ℝ := rellichSobolevExp N b
  set Kopt : ℝ := rellichSobolevOptimalConst (EuclideanSpace ℝ (Fin N)) b
  have hlip5 : |(∫ x, Δ φ x * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p)) -
      (∫ x, Δ φ x * (‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ p))| ≤
      C * (p * θ * 2 ^ p *
          (Kopt * ‖sobolevH2Laplacian w_u‖ ^ p + Kopt * ‖sobolevH2Laplacian u_t‖ ^ p) +
        θ ^ (-p) * (Kopt * ‖sobolevH2Laplacian (w_u - u_t)‖ ^ p)) := by
    simpa only [hfin_eq] using abs_weightedRellich_sub_le hfin hb0.le hb4.le
      hΔ_cd4.continuous.aestronglyMeasurable hΔ_b hθ_pos w_u u_t
  have hlip6 : |(∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (‖x‖ ^ (-b) * ‖sobolevH2Value w_u x‖ ^ p)) -
      (∫ x, (⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) * (‖x‖ ^ (-b) * ‖sobolevH2Value u_t x‖ ^ p))| ≤
      C * (p * θ * 2 ^ p *
          (Kopt * ‖sobolevH2Laplacian w_u‖ ^ p + Kopt * ‖sobolevH2Laplacian u_t‖ ^ p) +
        θ ^ (-p) * (Kopt * ‖sobolevH2Laplacian (w_u - u_t)‖ ^ p)) := by
    simpa only [hfin_eq] using abs_weightedRellich_sub_le hfin hb0.le hb4.le
      hrad_meas hrad_b hθ_pos w_u u_t
  set B_lip : ℝ := C * (p * θ * 2 ^ p *
      (Kopt * ‖sobolevH2Laplacian w_u‖ ^ p + Kopt * ‖sobolevH2Laplacian u_t‖ ^ p) +
    θ ^ (-p) * (Kopt * ‖sobolevH2Laplacian (w_u - u_t)‖ ^ p))
  have hc5_abs : |((8 - 2 * b) / ((N : ℝ) - b))| = |8 - 2 * b| / ((N : ℝ) - b) := by
    rw [abs_div, abs_of_pos hN_b]
  have hc6_abs : |((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b))| =
      (2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b) := abs_of_pos (by positivity)
  dsimp only [virialNonlinLimPart]
  rw [show ∀ c₅ c₆ a₁ a₂ b₁ b₂ : ℝ, (-c₅ * a₁ - c₆ * b₁) - (-c₅ * a₂ - c₆ * b₂) =
    (-c₅) * (a₁ - a₂) + (-c₆) * (b₁ - b₂) by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_neg, hc5_abs, hc6_abs]
  calc (|8 - 2 * b| / ((N : ℝ) - b)) * |_ - _| + ((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) * |_ - _|
      ≤ (|8 - 2 * b| / ((N : ℝ) - b)) * B_lip + ((2 * b * ((N : ℝ) - 4)) / ((N : ℝ) - b)) * B_lip :=
        add_le_add (mul_le_mul_of_nonneg_left hlip5 (by positivity))
          (mul_le_mul_of_nonneg_left hlip6 (by positivity))
    _ = ((|8 - 2 * b| / ((N : ℝ) - b)) + (2 * b * ((N : ℝ) - 4) / ((N : ℝ) - b))) * B_lip := by
        ring

private lemma virialDerivRHSReg_sub_virialDerivRHS_tendsto_zero {N : ℕ} (hN : 5 ≤ N) {b : ℝ}
    (hb0 : 0 < b) (hb4 : b < 4) (hbN : b < (N : ℝ))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    (hgrad0 : ∇ φ 0 = 0) {T : ℝ} (_hT0 : 0 ≤ T)
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} (hu_cont : ContinuousOn u (Set.Icc 0 T))
    {ε δ : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hδ_pos : ∀ k, 0 < δ k)
    (hε_lim : Tendsto ε atTop (𝓝 0)) (hδ_lim : Tendsto δ atTop (𝓝 0))
    {v : ℕ → ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hv_lim : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Set.Icc 0 T, ‖v k t - u t‖ < η) :
    ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Set.Icc 0 T,
      |virialDerivRHSReg N b (ε k) (δ k) φ (v k t) - virialDerivRHS N b φ (u t)| < η := by
  have hfin : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by simp [hN]
  have hfin_eq : rellichSobolevExp (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b =
      rellichSobolevExp N b := by simp
  set p : ℝ := rellichSobolevExp N b
  set Kopt : ℝ := rellichSobolevOptimalConst (EuclideanSpace ℝ (Fin N)) b
  have hp_pos : 0 < p := rellichSobolevExp_pos hN hb4.le
  have hKopt_pos : 0 < Kopt := rellichSobolevOptimalConst_pos hfin hb0.le hb4.le
  have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_sub : 0 < (N : ℝ) - 4 := by linarith
  have hN_b : 0 < (N : ℝ) - b := by linarith
  obtain ⟨Mu, hMu⟩ :=
    (isCompact_Icc.image_of_continuousOn hu_cont).bddAbove_image continuous_norm.continuousOn
  let M : ℝ := max Mu 0 + 1
  have hM_pos : 0 < M := by positivity
  have hu_bd : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ M := fun t ht ↦
    (hMu ⟨u t, ⟨t, ht, rfl⟩, rfl⟩).trans (by dsimp [M]; linarith [le_max_left Mu 0])
  obtain ⟨C, R, hC0, _, hΔ_b, hΔ_out, _, _, _, _, hrad_b, hgrad_out⟩ :=
    exists_compactSupport_gradient_bounds hφ hsupp hgrad0
  have hΔ_cd4 : ContDiff ℝ 4 (Δ φ) := hφ.laplacian (m := 4) (by norm_num)
  have hgrad_c : Continuous (∇ φ) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      ((hφ.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have hrad_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪∇ φ x, x⟫_ℝ / ‖x‖ ^ 2) volume :=
    ((hgrad_c.inner continuous_id).measurable.div
      (continuous_norm.pow 2).measurable).aestronglyMeasurable
  have hrad_int_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ (-b))
      (Metric.closedBall 0 R) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin N)) (mu := volume)
      (by simp; linarith) (R := R + 1)).mono_set (Metric.closedBall_subset_ball (lt_add_one R))
  let I_rpow : ℝ := ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ‖x‖ ^ (-b)
  obtain ⟨A₁, A₂, α, β, hA₁0, hA₂0, hα0, hβ0, hδ_bd⟩ := exists_delta_reg_power_bounds hN hb4
  obtain ⟨Lq, hLq_pos, hLq⟩ := abs_virialQuadDerivRHS_sub_le hφ hsupp hgrad0 hM_pos.le
  intro η hη
  let Krel : ℝ := Kopt * (4 * Real.pi ^ 2 * M) ^ p
  let Cnl : ℝ := (|8 - 2 * b| / ((N : ℝ) - b)) + (2 * b * ((N : ℝ) - 4) / ((N : ℝ) - b))
  have hCnl_pos : 0 < Cnl := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  let Cw : ℝ := 2 * C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1) +
    2 * C * b * (((N : ℝ) - 4) / ((N : ℝ) - b)) + Cnl * C + 1
  have hCw_pos : 0 < Cw := by positivity
  let η₁ : ℝ := η / 6
  have hη₁_pos : 0 < η₁ := by positivity
  let η_tail : ℝ := η₁ / (Cnl * C * 2 ^ p + 1)
  obtain ⟨r, hr_pos, hr_small⟩ := exists_ball_weightedRellich_lt_of_compact hN hb0.le hb4.le
    hu_cont (show 0 < η_tail by positivity)
  let θ : ℝ := min 1 ((η₁ / 2) / ((Cnl + 1) * (C + 1) * (p * 2 ^ p * (2 * Krel + 1))))
  have hθ_pos : 0 < θ := lt_min one_pos (div_pos (half_pos hη₁_pos) (by positivity))
  let D_den : ℝ := (Cnl * C * (2 ^ p + 1) + 1) * (θ ^ (-p) + 1) *
    (Kopt * (4 * Real.pi ^ 2) ^ p + 1)
  have hD_den_pos : 0 < D_den := by positivity
  let η_diff : ℝ := min 1 (min (η₁ / Lq) (((η₁ / 2) / D_den) ^ (1 / p)))
  have hη_diff_pos : 0 < η_diff := lt_min one_pos (lt_min (div_pos hη₁_pos hLq_pos)
    (Real.rpow_pos_of_pos (div_pos (half_pos hη₁_pos) hD_den_pos) _))
  obtain ⟨K_v, hK_v⟩ := hv_lim η_diff hη_diff_pos
  obtain ⟨K_d1, hK_d1⟩ : ∃ K_d1 : ℕ, ∀ k ≥ K_d1, δ k ≤ 1 := by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hδ_lim).2 1 one_pos)
    exact ⟨K, fun k hk ↦ (hK k hk).le⟩
  obtain ⟨K_dα, hK_dα⟩ : ∃ K_dα : ℕ, ∀ k ≥ K_dα, Cw * (A₁ * I_rpow * (δ k) ^ α) < η₁ / 2 := by
    have h0 : Tendsto (fun k ↦ (δ k) ^ α) atTop (𝓝 0) := by
      have hc := ((continuous_id.rpow_const (fun _ ↦ Or.inr hα0.le)).tendsto 0).comp hδ_lim
      dsimp only [id_eq, Function.comp_def] at hc; rwa [Real.zero_rpow hα0.ne'] at hc
    have hlim : Tendsto (fun k ↦ Cw * (A₁ * I_rpow * (δ k) ^ α)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul h0)
    exact Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 (η₁ / 2) (half_pos hη₁_pos))
  obtain ⟨K_dβ, hK_dβ⟩ : ∃ K_dβ : ℕ, ∀ k ≥ K_dβ, Cw * (A₂ * Krel * (δ k) ^ β) < η₁ / 2 := by
    have h0 : Tendsto (fun k ↦ (δ k) ^ β) atTop (𝓝 0) := by
      have hc := ((continuous_id.rpow_const (fun _ ↦ Or.inr hβ0.le)).tendsto 0).comp hδ_lim
      dsimp only [id_eq, Function.comp_def] at hc; rwa [Real.zero_rpow hβ0.ne'] at hc
    have hlim : Tendsto (fun k ↦ Cw * (A₂ * Krel * (δ k) ^ β)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul h0)
    exact Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 (η₁ / 2) (half_pos hη₁_pos))
  obtain ⟨K_e, hK_e⟩ : ∃ K_e : ℕ, ∀ k ≥ K_e,
      Cnl * C * (b / 2 + 1) * ((ε k) ^ 2 / r ^ 2) * Krel < η₁ := by
    have h0 : Tendsto (fun k ↦ (ε k) ^ 2 / r ^ 2) atTop (𝓝 0) := by
      simpa using ((hε_lim.pow 2).div_const (r ^ 2))
    have hlim : Tendsto (fun k ↦ Cnl * C * (b / 2 + 1) * ((ε k) ^ 2 / r ^ 2) * Krel)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
    exact Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 η₁ hη₁_pos)
  refine ⟨max K_v (max K_d1 (max K_dα (max K_dβ K_e))), fun k hk t ht ↦ ?_⟩
  have hk_v : K_v ≤ k := le_trans (le_max_left _ _) hk
  have hk_d1 : K_d1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
  have hk_dα : K_dα ≤ k :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hk_dβ : K_dβ ≤ k := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
  have hk_e : K_e ≤ k := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
  have hv_ut : ‖v k t - u t‖ < η_diff := hK_v k hk_v t ht
  have hv_M : ‖v k t‖ ≤ M := by
    have h1 : ‖v k t - u t‖ < 1 := hv_ut.trans_le (min_le_left _ _)
    have h2 : ‖u t‖ ≤ max Mu 0 := (hMu ⟨u t, ⟨t, ht, rfl⟩, rfl⟩).trans (le_max_left Mu 0)
    have htri := norm_add_le (u t) (v k t - u t)
    rw [add_sub_cancel] at htri; dsimp only [M]; linarith
  have hu_M : ‖u t‖ ≤ M := hu_bd t ht
  have hvk_lap : ‖sobolevH2Laplacian (v k t)‖ ≤ 4 * Real.pi ^ 2 * M :=
    (norm_sobolevH2Laplacian_le _).trans (mul_le_mul_of_nonneg_left hv_M (by positivity))
  have hut_lap : ‖sobolevH2Laplacian (u t)‖ ≤ 4 * Real.pi ^ 2 * M :=
    (norm_sobolevH2Laplacian_le _).trans (mul_le_mul_of_nonneg_left hu_M (by positivity))
  have hrel_vk : (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t) x‖ ^ p) ≤ Krel := by
    have hopt := integral_weightedRellichSobolev_le_optimal_of_h2 hfin hb0.le hb4.le (v k t)
    have h1 : (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t) x‖ ^ p) ≤
        Kopt * ‖sobolevH2Laplacian (v k t)‖ ^ p := by simpa only [hfin_eq] using hopt
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hvk_lap hp_pos.le) hKopt_pos.le)
  have hrel_diff : (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t - u t) x‖ ^ p) ≤
      Kopt * (4 * Real.pi ^ 2) ^ p * ‖v k t - u t‖ ^ p := by
    have hopt := integral_weightedRellichSobolev_le_optimal_of_h2 hfin hb0.le hb4.le (v k t - u t)
    have hlap := norm_sobolevH2Laplacian_le (v k t - u t)
    have h1 : (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t - u t) x‖ ^ p) ≤
        Kopt * ‖sobolevH2Laplacian (v k t - u t)‖ ^ p := by simpa only [hfin_eq] using hopt
    calc (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t - u t) x‖ ^ p)
        ≤ Kopt * (4 * Real.pi ^ 2 * ‖v k t - u t‖) ^ p :=
          h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hlap hp_pos.le) hKopt_pos.le)
      _ = Kopt * (4 * Real.pi ^ 2) ^ p * ‖v k t - u t‖ ^ p := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _)]; ring
  have hint_vk : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t) x‖ ^ p) volume := by
    simpa only [hfin_eq] using integrable_weightedRellichSobolev_of_h2 hfin hb0.le hb4.le (v k t)
  have hint_ut : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p) volume := by
    simpa only [hfin_eq] using integrable_weightedRellichSobolev_of_h2 hfin hb0.le hb4.le (u t)
  have hv_pow_lt : ‖v k t - u t‖ ^ p < (η₁ / 2) / D_den := by
    have hv_l := hv_ut.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))
    calc ‖v k t - u t‖ ^ p
        < (((η₁ / 2) / D_den) ^ (1 / p)) ^ p := Real.rpow_lt_rpow (norm_nonneg _) hv_l hp_pos
      _ = (η₁ / 2) / D_den := by
          rw [← Real.rpow_mul (div_nonneg (half_pos hη₁_pos).le hD_den_pos.le),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have h_diff_quad : |virialQuadPart N φ (v k t) - virialQuadPart N φ (u t)| < η₁ := by
    have hb := hLq (v k t) (u t) hv_M hu_M
    have hlt : ‖v k t - u t‖ < η₁ / Lq :=
      hv_ut.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
    exact hb.trans_lt
      ((mul_lt_mul_of_pos_left hlt hLq_pos).trans_eq (mul_div_cancel₀ _ hLq_pos.ne'))
  clear hLq
  have hδ_val : |virialNonlinRegPart N b (ε k) (δ k) φ (v k t) -
      virialNonlinEpsPart N b (ε k) φ (v k t)| < η₁ := by
    have hCw_ge : 2 * C * (((N : ℝ) - 4) / ((N : ℝ) - b) + 1) +
        2 * C * b * (((N : ℝ) - 4) / ((N : ℝ) - b)) ≤ Cw :=
      (le_add_of_nonneg_right (mul_nonneg hCnl_pos.le hC0)).trans
        (le_add_of_nonneg_right zero_le_one)
    have hle := abs_virialNonlinRegPart_sub_eps_le hN hb0 hb4 hN_b hΔ_cd4 hgrad_c hrad_meas hC0
      hΔ_b hΔ_out hrad_b hgrad_out hrad_int_ball hA₁0 hA₂0 hδ_bd (hε_pos k) (hδ_pos k)
      (hK_d1 k hk_d1) hCw_pos hCw_ge hrel_vk hint_vk
    exact hle.trans_lt ((add_lt_add (hK_dα k hk_dα) (hK_dβ k hk_dβ)).trans_eq (add_halves η₁))
  clear hδ_bd
  have hε_val : |virialNonlinEpsPart N b (ε k) φ (v k t) -
      virialNonlinLimPart N b φ (v k t)| < 3 * η₁ := by
    have hle := abs_virialNonlinEpsPart_sub_lim_le hN hb0 hb4 hN_b hΔ_cd4 hrad_meas hC0
      (hε_pos k) hr_pos hΔ_b hrad_b hrel_vk hint_vk hint_ut
    have hdiff_lt : Cnl * C * 2 ^ p *
        (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t - u t) x‖ ^ p) < η₁ := by
      have h_scale : Cnl * C * 2 ^ p * (Kopt * (4 * Real.pi ^ 2) ^ p) ≤ D_den := by
        dsimp only [D_den]
        have hC1 : Cnl * C * 2 ^ p ≤ Cnl * C * (2 ^ p + 1) + 1 := by
          have : Cnl * C * 2 ^ p ≤ Cnl * C * (2 ^ p + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
              (mul_nonneg hCnl_pos.le hC0)
          exact this.trans (le_add_of_nonneg_right zero_le_one)
        have hθ1 : Cnl * C * 2 ^ p ≤ (Cnl * C * (2 ^ p + 1) + 1) * (θ ^ (-p) + 1) := by
          calc Cnl * C * 2 ^ p = Cnl * C * 2 ^ p * 1 := (mul_one _).symm
            _ ≤ (Cnl * C * (2 ^ p + 1) + 1) * (θ ^ (-p) + 1) :=
              mul_le_mul hC1 (le_add_of_nonneg_left (Real.rpow_nonneg hθ_pos.le (-p)))
                zero_le_one (by positivity)
        exact mul_le_mul hθ1 (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)
      calc Cnl * C * 2 ^ p * (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t - u t) x‖ ^ p)
          ≤ Cnl * C * 2 ^ p * (Kopt * (4 * Real.pi ^ 2) ^ p * ‖v k t - u t‖ ^ p) :=
            mul_le_mul_of_nonneg_left hrel_diff (by positivity)
        _ = (Cnl * C * 2 ^ p * (Kopt * (4 * Real.pi ^ 2) ^ p)) * ‖v k t - u t‖ ^ p := by ring
        _ ≤ D_den * ‖v k t - u t‖ ^ p := mul_le_mul_of_nonneg_right h_scale (by positivity)
        _ < D_den * ((η₁ / 2) / D_den) := mul_lt_mul_of_pos_left hv_pow_lt hD_den_pos
        _ = η₁ / 2 := mul_div_cancel₀ _ hD_den_pos.ne'
        _ < η₁ := half_lt_self hη₁_pos
    have hball_lt : Cnl * C * 2 ^ p *
        (∫ x in Metric.ball 0 r, ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p) < η₁ := by
      have hs := hr_small t ht
      have h_nn : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
          ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p :=
        setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity
      calc Cnl * C * 2 ^ p *
              (∫ x in Metric.ball 0 r, ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p)
          ≤ (Cnl * C * 2 ^ p + 1) *
              (∫ x in Metric.ball 0 r, ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h_nn
        _ < (Cnl * C * 2 ^ p + 1) * η_tail := mul_lt_mul_of_pos_left hs (by positivity)
        _ = η₁ := mul_div_cancel₀ _ (by positivity)
    have hexp : ((|8 - 2 * b| / ((N : ℝ) - b)) + (2 * b * ((N : ℝ) - 4) / ((N : ℝ) - b))) *
        (C * ((2 ^ p * (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t - u t) x‖ ^ p) +
            2 ^ p * (∫ x in Metric.ball 0 r, ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p)) +
          (b / 2 + 1) * ((ε k) ^ 2 / r ^ 2) * Krel)) =
        Cnl * C * 2 ^ p * (∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (v k t - u t) x‖ ^ p) +
          Cnl * C * 2 ^ p *
            (∫ x in Metric.ball 0 r, ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p) +
          Cnl * C * (b / 2 + 1) * ((ε k) ^ 2 / r ^ 2) * Krel := by
      dsimp only [Cnl]; ring
    rw [hexp] at hle
    exact (hle.trans_lt (add_lt_add (add_lt_add hdiff_lt hball_lt) (hK_e k hk_e))).trans_eq
      (by ring)
  have hnl_diff : |virialNonlinLimPart N b φ (v k t) - virialNonlinLimPart N b φ (u t)| < η₁ := by
    have htri_nl := abs_virialNonlinLimPart_sub_le hN hb0 hb4 hN_b hΔ_cd4 hrad_meas hΔ_b hrad_b
      hθ_pos (v k t) (u t)
    have hsum_rel : Kopt * ‖sobolevH2Laplacian (v k t)‖ ^ p +
        Kopt * ‖sobolevH2Laplacian (u t)‖ ^ p ≤ 2 * Krel := by
      have h1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hvk_lap hp_pos.le) hKopt_pos.le
      have h2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hut_lap hp_pos.le) hKopt_pos.le
      exact (add_le_add h1 h2).trans_eq (two_mul Krel).symm
    have hterm_θ : Cnl * C * (p * θ * 2 ^ p *
        (Kopt * ‖sobolevH2Laplacian (v k t)‖ ^ p + Kopt * ‖sobolevH2Laplacian (u t)‖ ^ p)) ≤
        η₁ / 2 := by
      have hθ_le : θ ≤ (η₁ / 2) / ((Cnl + 1) * (C + 1) * (p * 2 ^ p * (2 * Krel + 1))) :=
        min_le_right _ _
      have hcc : Cnl * C ≤ (Cnl + 1) * (C + 1) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
          hC0 (by positivity)
      have hpp : p * θ * 2 ^ p *
          (Kopt * ‖sobolevH2Laplacian (v k t)‖ ^ p + Kopt * ‖sobolevH2Laplacian (u t)‖ ^ p) ≤
          p * θ * 2 ^ p * (2 * Krel + 1) :=
        mul_le_mul_of_nonneg_left (hsum_rel.trans (le_add_of_nonneg_right zero_le_one))
          (by positivity)
      calc Cnl * C * (p * θ * 2 ^ p *
              (Kopt * ‖sobolevH2Laplacian (v k t)‖ ^ p + Kopt * ‖sobolevH2Laplacian (u t)‖ ^ p))
          ≤ (Cnl + 1) * (C + 1) * (p * θ * 2 ^ p * (2 * Krel + 1)) :=
            mul_le_mul hcc hpp (by positivity) (by positivity)
        _ = θ * ((Cnl + 1) * (C + 1) * (p * 2 ^ p * (2 * Krel + 1))) := by ring
        _ ≤ ((η₁ / 2) / ((Cnl + 1) * (C + 1) * (p * 2 ^ p * (2 * Krel + 1)))) *
              ((Cnl + 1) * (C + 1) * (p * 2 ^ p * (2 * Krel + 1))) :=
            mul_le_mul_of_nonneg_right hθ_le (by positivity)
        _ = η₁ / 2 := div_mul_cancel₀ _ (by positivity)
    have hterm_v : Cnl * C * (θ ^ (-p) * (Kopt * ‖sobolevH2Laplacian (v k t - u t)‖ ^ p)) <
        η₁ / 2 := by
      have hlap_d := norm_sobolevH2Laplacian_le (v k t - u t)
      have h_scale2 : Cnl * C * θ ^ (-p) * Kopt * (4 * Real.pi ^ 2) ^ p ≤ D_den := by
        dsimp only [D_den]
        have h1 : Cnl * C ≤ Cnl * C * (2 ^ p + 1) + 1 := by
          have : Cnl * C ≤ Cnl * C * (2 ^ p + 1) := by
            calc Cnl * C = Cnl * C * 1 := (mul_one _).symm
              _ ≤ Cnl * C * (2 ^ p + 1) :=
                mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_left (Real.rpow_nonneg two_pos.le p))
                  (mul_nonneg hCnl_pos.le hC0)
          exact this.trans (le_add_of_nonneg_right zero_le_one)
        have h12 : (Cnl * C) * θ ^ (-p) ≤ (Cnl * C * (2 ^ p + 1) + 1) * (θ ^ (-p) + 1) :=
          mul_le_mul h1 (le_add_of_nonneg_right zero_le_one)
            (Real.rpow_nonneg hθ_pos.le _) (by positivity)
        calc Cnl * C * θ ^ (-p) * Kopt * (4 * Real.pi ^ 2) ^ p
            = ((Cnl * C) * θ ^ (-p)) * (Kopt * (4 * Real.pi ^ 2) ^ p) := by ring
          _ ≤ (Cnl * C * (2 ^ p + 1) + 1) * (θ ^ (-p) + 1) *
                (Kopt * (4 * Real.pi ^ 2) ^ p + 1) :=
            mul_le_mul h12 (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)
      have hpow_le : Kopt * ‖sobolevH2Laplacian (v k t - u t)‖ ^ p ≤
          Kopt * (4 * Real.pi ^ 2 * ‖v k t - u t‖) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hlap_d hp_pos.le) hKopt_pos.le
      calc Cnl * C * (θ ^ (-p) * (Kopt * ‖sobolevH2Laplacian (v k t - u t)‖ ^ p))
          ≤ Cnl * C * (θ ^ (-p) * (Kopt * (4 * Real.pi ^ 2 * ‖v k t - u t‖) ^ p)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hθ_pos.le _)) (by positivity)
        _ = (Cnl * C * θ ^ (-p) * Kopt * (4 * Real.pi ^ 2) ^ p) * ‖v k t - u t‖ ^ p := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _)]; ring
        _ ≤ D_den * ‖v k t - u t‖ ^ p := mul_le_mul_of_nonneg_right h_scale2 (by positivity)
        _ < D_den * ((η₁ / 2) / D_den) := mul_lt_mul_of_pos_left hv_pow_lt hD_den_pos
        _ = η₁ / 2 := mul_div_cancel₀ _ hD_den_pos.ne'
    have hB_lip_exp : ((|8 - 2 * b| / ((N : ℝ) - b)) + (2 * b * ((N : ℝ) - 4) / ((N : ℝ) - b))) *
        (C * (p * θ * 2 ^ p *
            (Kopt * ‖sobolevH2Laplacian (v k t)‖ ^ p + Kopt * ‖sobolevH2Laplacian (u t)‖ ^ p) +
          θ ^ (-p) * (Kopt * ‖sobolevH2Laplacian (v k t - u t)‖ ^ p))) =
        Cnl * C * (p * θ * 2 ^ p *
          (Kopt * ‖sobolevH2Laplacian (v k t)‖ ^ p + Kopt * ‖sobolevH2Laplacian (u t)‖ ^ p)) +
        Cnl * C * (θ ^ (-p) * (Kopt * ‖sobolevH2Laplacian (v k t - u t)‖ ^ p)) := by
      dsimp only [Cnl]; ring
    rw [hB_lip_exp] at htri_nl
    exact (htri_nl.trans_lt (add_lt_add_of_le_of_lt hterm_θ hterm_v)).trans_eq (add_halves η₁)
  have hrew : virialDerivRHSReg N b (ε k) (δ k) φ (v k t) - virialDerivRHS N b φ (u t) =
      (virialQuadPart N φ (v k t) - virialQuadPart N φ (u t)) +
        (virialNonlinRegPart N b (ε k) (δ k) φ (v k t) -
          virialNonlinEpsPart N b (ε k) φ (v k t)) +
        (virialNonlinEpsPart N b (ε k) φ (v k t) - virialNonlinLimPart N b φ (v k t)) +
        (virialNonlinLimPart N b φ (v k t) - virialNonlinLimPart N b φ (u t)) := by
    rw [virialDerivRHSReg_def, virialDerivRHS_def]
    dsimp only [virialQuadPart, virialNonlinRegPart, virialNonlinLimPart]; ring
  rw [hrew]
  set A_q := virialQuadPart N φ (v k t) - virialQuadPart N φ (u t)
  set A_δ := virialNonlinRegPart N b (ε k) (δ k) φ (v k t) -
    virialNonlinEpsPart N b (ε k) φ (v k t)
  set A_ε := virialNonlinEpsPart N b (ε k) φ (v k t) - virialNonlinLimPart N b φ (v k t)
  set A_nl := virialNonlinLimPart N b φ (v k t) - virialNonlinLimPart N b φ (u t)
  calc |A_q + A_δ + A_ε + A_nl|
      ≤ |A_q + A_δ + A_ε| + |A_nl| := abs_add_le _ _
    _ ≤ (|A_q + A_δ| + |A_ε|) + |A_nl| := add_le_add_left (abs_add_le _ _) _
    _ ≤ ((|A_q| + |A_δ|) + |A_ε|) + |A_nl| :=
        add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
    _ < ((η₁ + η₁) + 3 * η₁) + η₁ :=
        add_lt_add (add_lt_add (add_lt_add h_diff_quad hδ_val) hε_val) hnl_diff
    _ = η := by dsimp only [η₁]; ring

/-- Interval-integral form of the localized virial identity on `[0, T] ⊂ [0, Tmax)` for an
energy-critical `H^2` solution `u`. -/
theorem virial_intervalIntegral_of_solution {N : ℕ} (hN : 5 ≤ N) {b : ℝ}
    (hb0 : 0 < b) (hb_min : b < min 4 ((N : ℝ) / 2))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    (hgrad0 : ∇ φ 0 = 0)
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u)
    {T : ℝ} (hT0 : 0 ≤ T) (hTT : ENNReal.ofReal T < Tmax) :
    virialFunctional N φ (u T) - virialFunctional N φ u₀ =
      ∫ t in (0 : ℝ)..T, virialDerivRHS N b φ (u t) := by
  have hb4 : b < 4 := lt_of_lt_of_le hb_min (min_le_left _ _)
  have hbN : b < (N : ℝ) := by
    have hb2 : b < (N : ℝ) / 2 := lt_of_lt_of_le hb_min (min_le_right _ _)
    have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hu_Icc : ContinuousOn u (Set.Icc 0 T) :=
    hu.continuousOn.mono fun t ht ↦ ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hTT⟩
  obtain ⟨ε, δ, U, hε_pos, hδ_pos, hε_lim, hδ_lim, hU_sol, hU_approx⟩ :=
    hu.exists_smoothReg_approx hT0 hTT
  classical
  let v : ℕ → ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ) := fun k t ↦
    if ht : t ∈ Set.Icc 0 T then
      ofContDiffMemLpH2
        (((hU_sol k).contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
          ContDiff ℝ 2 (fun x ↦ U k (t, x)))
        ((hU_sol k).memLp t ht) ((hU_sol k).memLp_laplacian t ht)
    else 0
  have hv_eq : ∀ (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      v k t = ofContDiffMemLpH2
        (((hU_sol k).contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
          ContDiff ℝ 2 (fun x ↦ U k (t, x)))
        ((hU_sol k).memLp t ht) ((hU_sol k).memLp_laplacian t ht) := fun _ _ _ ↦ by
    dsimp only [v]; split_ifs; rfl
  have hv_lim : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Set.Icc 0 T, ‖v k t - u t‖ < η := by
    intro η hη; obtain ⟨K, hK⟩ := hU_approx η hη
    exact ⟨K, fun k hk t ht ↦ by rw [hv_eq k t ht]; exact hK k hk t ht (hU_sol k)⟩
  let g_reg : ℕ → ℝ → ℝ := fun k t ↦ virialDerivRHSReg N b (ε k) (δ k) φ (v k t)
  let g : ℝ → ℝ := fun t ↦ virialDerivRHS N b φ (u t)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (continuous_virialDerivRHS hN hb0.le hb4.le hφ hsupp hgrad0).comp_continuousOn hu_Icc
  have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT0
  have hg_reg_int : ∀ k : ℕ, IntervalIntegrable (g_reg k) volume 0 T := fun k ↦
    intervalIntegrable_virialDerivRHSReg_of_strong (hε_pos k) (hδ_pos k) hφ hsupp (hU_sol k)
      hT0 le_rfl (g_reg k) (fun t ht ↦ by dsimp [g_reg]; rw [hv_eq k t ht])
  have hstrong_eq : ∀ k : ℕ,
      virialFunctional N φ (v k T) - virialFunctional N φ (v k 0) =
        ∫ t in (0 : ℝ)..T, g_reg k t := fun k ↦ by
    rw [hv_eq k T ⟨hT0, le_rfl⟩, hv_eq k 0 ⟨le_rfl, hT0⟩]
    exact virial_intervalIntegral_of_strong hN hb4 (hε_pos k) (hδ_pos k) hφ hsupp (hU_sol k)
      hT0 le_rfl (g_reg k) (fun t ht ↦ by dsimp [g_reg]; rw [hv_eq k t ht])
  have hvT_tendsto : Tendsto (fun k ↦ v k T) atTop (𝓝 (u T)) := by
    rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨K, hK⟩ := hv_lim η hη
    exact ⟨K, fun k hk ↦ by rw [dist_eq_norm]; exact hK k hk T ⟨hT0, le_rfl⟩⟩
  have hv0_tendsto : Tendsto (fun k ↦ v k 0) atTop (𝓝 u₀) := by
    rw [← hu.init, Metric.tendsto_atTop]; intro η hη; obtain ⟨K, hK⟩ := hv_lim η hη
    exact ⟨K, fun k hk ↦ by rw [dist_eq_norm]; exact hK k hk 0 ⟨le_rfl, hT0⟩⟩
  have hlhs_tendsto : Tendsto (fun k ↦ virialFunctional N φ (v k T) - virialFunctional N φ (v k 0))
      atTop (𝓝 (virialFunctional N φ (u T) - virialFunctional N φ u₀)) :=
    ((continuous_virialFunctional (hφ.of_le (by norm_num)) hsupp).tendsto (u T) |>.comp
      hvT_tendsto).sub
      ((continuous_virialFunctional (hφ.of_le (by norm_num)) hsupp).tendsto u₀ |>.comp hv0_tendsto)
  have hrhs_tendsto : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, g_reg k t)
      atTop (𝓝 (∫ t in (0 : ℝ)..T, g t)) := by
    rw [Metric.tendsto_atTop]; intro η hη
    have hη' : 0 < η / (T + 1) := div_pos hη (by positivity)
    obtain ⟨K, hK⟩ := virialDerivRHSReg_sub_virialDerivRHS_tendsto_zero hN hb0 hb4 hbN hφ hsupp
      hgrad0 hT0 hu_Icc hε_pos hδ_pos hε_lim hδ_lim hv_lim (η / (T + 1)) hη'
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hg_reg_int k) hg_int]
    have hbd : ∀ t ∈ Set.uIoc 0 T, ‖g_reg k t - g t‖ ≤ η / (T + 1) := fun t ht ↦ by
      rw [Set.uIoc_of_le hT0] at ht; rw [Real.norm_eq_abs]; exact (hK k hk t ⟨ht.1.le, ht.2⟩).le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT0] at hint_le
    exact (hint_le.trans_lt (mul_lt_mul_of_pos_left (lt_add_one T) hη')).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  exact tendsto_nhds_unique (hlhs_tendsto.congr hstrong_eq) hrhs_tendsto

private lemma exists_gt_lt_tmax {t : ℝ} {Tmax : ENNReal} (_ht0 : 0 ≤ t)
    (htT : ENNReal.ofReal t < Tmax) : ∃ T₁ : ℝ, t < T₁ ∧ ENNReal.ofReal T₁ < Tmax := by
  rcases eq_or_ne Tmax ⊤ with rfl | hne_top
  · exact ⟨t + 1, lt_add_one t, ENNReal.ofReal_lt_top⟩
  · have hlt : t < Tmax.toReal := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity)
      (ENNReal.toReal_pos (pos_of_gt htT).ne' hne_top))).1 (by rwa [ENNReal.ofReal_toReal hne_top])
    exact ⟨(t + Tmax.toReal) / 2, by linarith,
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).trans_eq
        (ENNReal.ofReal_toReal hne_top)⟩

/-- Right-sided virial derivative identity on `[0, ∞)` at any `t ∈ [0, Tmax)` (including `t = 0`)
for an energy-critical `H^2` solution `u`. -/
theorem virial_hasDerivWithinAt_of_solution {N : ℕ} (hN : 5 ≤ N) {b : ℝ}
    (hb0 : 0 < b) (hb_min : b < min 4 ((N : ℝ) / 2))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    (hgrad0 : ∇ φ 0 = 0)
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < Tmax) :
    HasDerivWithinAt (fun τ ↦ virialFunctional N φ (u τ))
      (virialDerivRHS N b φ (u t)) (Set.Ici 0) t := by
  have hb4 : b < 4 := lt_of_lt_of_le hb_min (min_le_left _ _)
  obtain ⟨T₁, htT₁, hT₁T⟩ := exists_gt_lt_tmax ht0 htT
  let g : ℝ → ℝ := fun s ↦ virialDerivRHS N b φ (u s)
  have hu_Icc : ContinuousOn u (Set.Icc 0 T₁) :=
    hu.continuousOn.mono fun s hs ↦ ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hT₁T⟩
  have hg_Icc : ContinuousOn g (Set.Icc 0 T₁) :=
    (continuous_virialDerivRHS hN hb0.le hb4.le hφ hsupp hgrad0).comp_continuousOn hu_Icc
  have hd_prim : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) (Set.Icc 0 T₁) t := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousWithinAt_iff.1 (hg_Icc 0 ⟨le_rfl, htT₁.le⟩) (ε / 2) (half_pos hε)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos)]
        with τ hτ_mem hτ_ball
      rw [Real.dist_eq, sub_zero]
      rcases eq_or_lt_of_le hτ_mem.1 with rfl | hτ_pos
      · simp [hε]
      · have hint_τ : IntervalIntegrable g volume 0 τ :=
          (hg_Icc.mono (Set.Icc_subset_Icc_right hτ_mem.2)).intervalIntegrable_of_Icc hτ_pos.le
        have h_int_sub : (∫ s in (0 : ℝ)..τ, g s) - (∫ s in (0 : ℝ)..0, g s) - (τ - 0) • g 0 =
            ∫ s in (0 : ℝ)..τ, (g s - g 0) := by
          rw [intervalIntegral.integral_same, sub_zero, smul_eq_mul,
            intervalIntegral.integral_sub hint_τ intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hbd : ∀ s ∈ Set.uIoc 0 τ, ‖g s - g 0‖ ≤ ε / 2 := fun s hs ↦ by
          rw [Set.uIoc_of_le hτ_pos.le] at hs
          have hτ_dist : τ < δ := by
            rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hτ_ball
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hδ ⟨hs.1.le, hs.2.trans hτ_mem.2⟩
            (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_lt hτ_dist)).le
        have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [sub_zero, abs_of_pos hτ_pos] at hnorm_le
        rw [h_int_sub, sub_zero, Real.norm_of_nonneg hτ_pos.le,
          abs_of_nonneg (mul_nonneg (inv_nonneg.2 hτ_pos.le) (norm_nonneg _))]
        exact ((mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.2 hτ_pos.le)).trans_eq
          (by field_simp [hτ_pos.ne'])).trans_lt (half_lt_self hε)
    · have hint : IntervalIntegrable g volume 0 t :=
        (hg_Icc.mono (Set.Icc_subset_Icc_right htT₁.le)).intervalIntegrable_of_Icc ht0
      have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hg_Icc.mono Set.Ioo_subset_Icc_self) t ⟨ht_pos, htT₁⟩
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
        (hg_Icc.continuousAt (Icc_mem_nhds ht_pos htT₁))).hasDerivWithinAt
  have hd_Icc : HasDerivWithinAt (fun τ ↦ virialFunctional N φ u₀ + ∫ s in (0 : ℝ)..τ, g s)
      (g t) (Set.Icc 0 T₁) t := by
    have hd_add := (hasDerivWithinAt_const t (Set.Icc 0 T₁)
      (virialFunctional N φ u₀)).add hd_prim
    rw [zero_add] at hd_add; exact hd_add
  have hd_eq : HasDerivWithinAt (fun τ ↦ virialFunctional N φ (u τ)) (g t) (Set.Icc 0 T₁) t :=
    hd_Icc.congr
      (fun τ hτ ↦ by
        have h := virial_intervalIntegral_of_solution hN hb0 hb_min hφ hsupp hgrad0 hu hτ.1
          ((ENNReal.ofReal_le_ofReal hτ.2).trans_lt hT₁T)
        dsimp [g]; linarith)
      (by
        have h := virial_intervalIntegral_of_solution hN hb0 hb_min hφ hsupp hgrad0 hu ht0 htT
        dsimp [g]; linarith)
  refine hd_eq.mono_of_mem_nhdsWithin ?_
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · exact Icc_mem_nhdsGE htT₁
  · exact nhdsWithin_le_nhds (Icc_mem_nhds ht_pos htT₁)

/-- Two-sided localized virial identity `d/dt V_φ(u(t)) = D_φ(u(t))` for every interior time
`t ∈ (0, Tmax)` of an energy-critical `H^2` solution `u`. -/
theorem virial_identity_of_solution {N : ℕ} (hN : 5 ≤ N) {b : ℝ}
    (hb0 : 0 < b) (hb_min : b < min 4 ((N : ℝ) / 2))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    (hgrad0 : ∇ φ 0 = 0)
    {u₀ : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)} {Tmax : ENNReal}
    {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hu : IsEnergyCritIBNLSSolution N hN b u₀ Tmax u)
    {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < Tmax) :
    HasDerivAt (fun τ ↦ virialFunctional N φ (u τ))
      (virialDerivRHS N b φ (u t)) t :=
  (virial_hasDerivWithinAt_of_solution hN hb0 hb_min hφ hsupp hgrad0 hu ht0.le htT).hasDerivAt
    (Ici_mem_nhds ht0)

end VirialExtension

end BiharmonicSchrodinger
