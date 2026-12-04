module

public import PaperLib.Analysis.Complex.SemmesJump

/-!
# Semmes's Beltrami–Cauchy Jump Representation Theorem

This module assembles the final pure-proof under standard Lean axioms of Semmes's Beltrami–Cauchy
jump representation
theorem given Gehring higher integrability (`SatisfiesGehringReverseHolder`), TWB bi-Lipschitz
chord-arc regularity along `ℝ`, and Lavrentiev–Pommerenke positive-length Denjoy pullback
(`IsRealDenjoyCompact (ρ ⁻¹' E)`).

Combining:
- `exists_weakQuasisymmetric_of_qc` (`SemmesQuasisymm`),
- `exists_semmes_pompeiu_pullback` (`SemmesPompeiu`), and
- `hasBoundedCauchyDecomposition_of_pullback` (`SemmesJump`),

we produce the uniform constant `C_S ≥ 1`, jump density `φ_F`, and pullback holomorphic function
`g_tilde ∈ H^∞((ρ ⁻¹' E)ᶜ)` satisfying the bounded Cauchy decompositions across both `E` and
`ρ ⁻¹' E`, the uniform sup-norm bound, and the exact planar Cauchy–Pompeiu identity.

## Main declarations

- `Complex.semmes_beltrami_cauchyRepresentation_of_gehring_twb`: complete (Lean with standard
  axioms) assembly
  called directly by `Complex.semmes_beltrami_cauchyRepresentation` in `SemmesLocalization.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace Complex

open PaperLib.Complex

section SemmesCauchyRepresentation

/-- **Semmes's Beltrami–Cauchy jump representation theorem** given Gehring higher integrability,
TWB bi-Lipschitz/complex-differentiable regularity along `ℝ`, and positive-length Denjoy pullback
`IsRealDenjoyCompact (ρ ⁻¹' E)`. -/
theorem semmes_beltrami_cauchyRepresentation_of_gehring_twb
    {k p C_G L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hL : 1 ≤ L)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ) ∧ deriv (ρ : ℂ → ℂ) (t : ℂ) ≠ 0)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    (hdenjoy : IsRealDenjoyCompact (ρ ⁻¹' E)) :
    ∃ C_S : ℝ, 1 ≤ C_S ∧
      ∀ F : ℂ → ℂ, IsBoundedHolomorphicOn Eᶜ F →
        ∃ φ_F g_tilde : ℂ → ℂ,
          HasBoundedCauchyDecomposition E F φ_F (limitAtInfty F) ∧
          IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde ∧
          HasBoundedCauchyDecomposition (ρ ⁻¹' E) g_tilde
            (fun z : ℂ ↦ φ_F (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z))
            (limitAtInfty F) ∧
          BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ g_tilde ≤
            C_S * BoundedHolomorphicAlg.supNorm Eᶜ F ∧
          ∀ z₀ ∈ (ρ ⁻¹' E)ᶜ,
            Integrable
              (fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z / (z - z₀)) volume ∧
            (F ∘ ρ) z₀ - g_tilde z₀ =
              planarCauchyPompeiu (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) z₀ := by
  obtain ⟨H, hH, hqs⟩ := exists_weakQuasisymmetric_of_qc hρ.isQuasiconformalHomeomorphOn
  obtain ⟨C_res, hCres_nn, hpull⟩ :=
    exists_semmes_pompeiu_pullback hρ hTWB hG hH hL hqs hbilip hE_comp hE_sub
  refine ⟨1 + C_res, by linarith, fun F hF ↦ ?_⟩
  obtain ⟨_, hh_int, hg_hol, hg_norm, _, hg_inf, hh_ker⟩ := hpull F hF
  let h : ℂ → ℂ := fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z
  let g_tilde : ℂ → ℂ := fun z ↦ (F ∘ ρ) z - planarCauchyPompeiu h z
  obtain ⟨φ_F, hdec_F, hdec_g⟩ :=
    hasBoundedCauchyDecomposition_of_pullback hρ hTWB hG hH hL hqs hbilip hdiff hE_comp hE_sub
      hdenjoy hF hh_int (fun _ ↦ rfl) hg_hol hg_inf (fun z₀ hz₀ ↦ (hh_ker z₀ hz₀).1)
  refine ⟨φ_F, g_tilde, hdec_F, hg_hol, hdec_g, hg_norm, fun z₀ hz₀ ↦ ?_⟩
  exact ⟨(hh_ker z₀ hz₀).1, sub_sub_cancel ((F ∘ ρ) z₀) (planarCauchyPompeiu h z₀)⟩

end SemmesCauchyRepresentation

end Complex
