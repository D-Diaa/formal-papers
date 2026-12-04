/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.HausdorffContinuity.Sturmian
public import PaperLib.Meta.Megatheorem

/-!
# Damanik–Killip–Lenz Uniform `α`-Hausdorff Continuity for Sturmian Schrödinger Operators

This pillar leaf module declares the canonical published Damanik–Killip–Lenz theorem establishing
uniform pure `α`-Hausdorff spectral continuity (`α ∈ (0, 1)`) for whole-line Sturmian discrete
Schrödinger operators `H_{λ, θ, β}` with badly approximable rotation number `θ` and nonzero coupling
`λ ≠ 0`, together with `@[megatheorem_corollary]` consequences combining Damanik–Killip–Lenz with
the zero-coupling Fourier base case (`Sturmian.lean`) and Last's norm-closure theorem
(`Basic.lean`), plus in-module base-case and sharpness checks proved under standard Lean axioms.

All Diophantine, dynamical, Fourier-analytic, and rank-one point-defect sharpness results (proved
under standard Lean axioms) live in `PaperLib.Analysis.Spectral.HausdorffContinuity.Sturmian`.

## Main declarations

- Canonical `megatheorem` pillar (`PaperLib.JacobiOperator`):
  `damanikKillipLenz_sturmian_hausdorffContinuous`.
- `@[megatheorem_corollary]` consequences (`PaperLib.JacobiOperator`):
  `damanikKillipLenz_sturmian_hausdorffContinuous_real`,
  `exists_isPurelyHausdorffContinuous_sturmian`,
  `topologicalClosure_uniformHolderSubspace_sturmian_eq_top`,
  `uniformHolderSubspace_sturmian_ne_bot`,
  `continuousSubspace_sturmian_eq_top`,
  `purePointSubspace_sturmian_eq_bot`,
  `exists_sturmian_sqrt_two_isPurelyHausdorffContinuous`,
  `exists_sturmian_goldenRatio_isPurelyHausdorffContinuous`.
- Standard-Lean-axioms base-case and sharpness checks (`PaperLib.JacobiOperator`):
  `sturmianSchrodinger_zero_coupling_isPurelyHausdorffContinuous`,
  `not_isPurelyHausdorffContinuous_point_defect_obstruction`.

## References

- D. Damanik, R. Killip, and D. Lenz, *Uniform spectral properties of one-dimensional quasicrystals,
  III. α-continuity*, Commun. Math. Phys. 212 (2000), 191–204, `doi:10.1007/s002200000203`.
- Y. Last, *Quantum dynamics and decompositions of singular continuous spectra*, J. Funct. Anal.
  142 (1996), 406–445, `doi:10.1006/jfan.1996.0155`.
- D. Damanik and J. Fillman, *One-Dimensional Ergodic Schrödinger Operators*, Grad. Stud. Math.
  221, Amer. Math. Soc., 2022, `doi:10.1090/gsm/221`.
-/

public section

noncomputable section

open Set
open scoped ENNReal InnerProductSpace

namespace PaperLib.JacobiOperator

open _root_.JacobiOperator PaperLib.AddCircle PaperLib.ProjValMeasure PaperLib.MeasureTheory.Measure

/-! ### 1. Canonical Damanik–Killip–Lenz Megatheorem Pillar -/

/-- **Damanik–Killip–Lenz Pure `α`-Hausdorff Continuity Theorem** (Damanik, Killip, and Lenz 2000,
*Commun. Math. Phys.* 212, 191–204, Theorem 1, `doi:10.1007/s002200000203`). For every badly
approximable rotation number `θ : AddCircle (1 : ℝ)` and nonzero coupling constant `lam ≠ 0`,
there exists an exponent `α ∈ (0, 1)` depending only on `(lam, θ)` such that for every phase
`β : AddCircle (1 : ℝ)`, the Sturmian discrete Schrödinger operator `sturmianSchrodinger lam θ β` on
`ℓ²(ℤ; ℂ)` has purely `α`-Hausdorff continuous spectrum.

Justification: A complete Lean 4 proof requires > 5,000 LOC of absent Sturmian transfer-matrix
machinery combining hierarchical three-block palindromic Sturmian word combinatorics, the
Fricke–Vogt polynomial invariant of `SL₂(ℝ)` trace maps over continued-fraction convergents,
uniform two-sided power-law solution bounds across the Cantor spectrum, and Gilbert–Pearson /
Jitomirskaya–Last fractional subordinacy theory translating solution bounds into uniform `α`-Hölder
bounds on half-line Weyl–Titchmarsh spectral measures. -/
megatheorem damanikKillipLenz_sturmian_hausdorffContinuous
    {θ : AddCircle (1 : ℝ)} (hθ : IsBadlyApproximable θ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β : AddCircle (1 : ℝ),
      IsPurelyHausdorffContinuous (schrodingerSpectralPVM (sturmianPotential lam θ β)) α

/-! ### 2. `@[megatheorem_corollary]` Consequences -/

/-- Real-parameter lift of Damanik–Killip–Lenz: for every badly approximable real rotation number
`θ₀ : ℝ` (`TauCeti.BadlyApproximable θ₀`) and nonzero coupling `lam ≠ 0`, there exists `α ∈ (0, 1)`
such that `sturmianPotential lam (θ₀ : AddCircle 1) (β₀ : AddCircle 1)` has purely `α`-Hausdorff
continuous spectrum for every real phase `β₀ : ℝ`. -/
@[megatheorem_corollary]
theorem damanikKillipLenz_sturmian_hausdorffContinuous_real
    {θ₀ : ℝ} (hθ₀ : TauCeti.BadlyApproximable θ₀) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β₀ : ℝ,
      IsPurelyHausdorffContinuous
        (schrodingerSpectralPVM
          (sturmianPotential lam (θ₀ : AddCircle (1 : ℝ)) (β₀ : AddCircle (1 : ℝ)))) α := by
  obtain ⟨α, hα, hβ⟩ := damanikKillipLenz_sturmian_hausdorffContinuous
    ((isBadlyApproximable_coe_iff θ₀).2 hθ₀) hlam
  exact ⟨α, hα, fun β₀ ↦ hβ (β₀ : AddCircle (1 : ℝ))⟩

/-- Unconditional coupling synthesis: for every badly approximable `θ : AddCircle (1 : ℝ)` and
arbitrary real coupling `lam : ℝ` (including `lam = 0`), there exists `α ∈ (0, 1)` such that
`schrodingerSpectralPVM (sturmianPotential lam θ β)` is purely `α`-Hausdorff continuous for every
phase `β : AddCircle (1 : ℝ)`. -/
@[megatheorem_corollary]
theorem exists_isPurelyHausdorffContinuous_sturmian
    {θ : AddCircle (1 : ℝ)} (hθ : IsBadlyApproximable θ) (lam : ℝ) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β : AddCircle (1 : ℝ),
      IsPurelyHausdorffContinuous (schrodingerSpectralPVM (sturmianPotential lam θ β)) α := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun β ↦
      isPurelyHausdorffContinuous_sturmianPotential_zero_left (by norm_num) θ β⟩
  · exact damanikKillipLenz_sturmian_hausdorffContinuous hθ hlam

/-- Norm-density of uniformly `α`-Hölder vectors for Sturmian Schrödinger operators (combining
Damanik–Killip–Lenz and the zero-coupling base case with Last's closure theorem): for every badly
approximable `θ : AddCircle (1 : ℝ)` and `lam : ℝ`, there exists `α ∈ (0, 1)` such that the
uniformly `α`-Hölder spectral subspace is norm-dense (`topologicalClosure = ⊤`) in `ℓ²(ℤ; ℂ)` for
every phase `β : AddCircle (1 : ℝ)`. -/
@[megatheorem_corollary]
theorem topologicalClosure_uniformHolderSubspace_sturmian_eq_top
    {θ : AddCircle (1 : ℝ)} (hθ : IsBadlyApproximable θ) (lam : ℝ) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β : AddCircle (1 : ℝ),
      (uniformHolderSubspace
        (schrodingerSpectralPVM (sturmianPotential lam θ β)) α).topologicalClosure = ⊤ := by
  obtain ⟨α, hα, hβ⟩ := exists_isPurelyHausdorffContinuous_sturmian hθ lam
  refine ⟨α, hα, fun β ↦ ?_⟩
  let P := schrodingerSpectralPVM (sturmianPotential lam θ β)
  rw [topologicalClosure_uniformHolderSubspace_eq P (Ioo_subset_Icc_self hα),
    ← isPurelyHausdorffContinuous_iff_subspace_eq_top P]
  exact hβ β

/-- For every badly approximable `θ : AddCircle (1 : ℝ)` and `lam : ℝ`, there exists `α ∈ (0, 1)`
such that `uniformHolderSubspace (schrodingerSpectralPVM (sturmianPotential lam θ β)) α` is
nontrivial (`≠ ⊥`) for every phase `β : AddCircle (1 : ℝ)`. -/
@[megatheorem_corollary]
theorem uniformHolderSubspace_sturmian_ne_bot
    {θ : AddCircle (1 : ℝ)} (hθ : IsBadlyApproximable θ) (lam : ℝ) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β : AddCircle (1 : ℝ),
      uniformHolderSubspace (schrodingerSpectralPVM (sturmianPotential lam θ β)) α ≠ ⊥ := by
  obtain ⟨α, hα, hcl⟩ := topologicalClosure_uniformHolderSubspace_sturmian_eq_top hθ lam
  refine ⟨α, hα, fun β hbot ↦ ?_⟩
  have htop := hcl β
  have hclosed_bot :
      IsClosed (((⊥ : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) : Set (lp (fun _ : ℤ ↦ ℂ) 2))) := by
    rw [Submodule.bot_coe]; exact isClosed_singleton
  have hbot_cl : (⊥ : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).topologicalClosure = ⊥ :=
    le_bot_iff.1 (Submodule.topologicalClosure_minimal _ le_rfl hclosed_bot)
  rw [hbot, hbot_cl] at htop
  have hmem : (lp.single 2 (0 : ℤ) (1 : ℂ) : lp (fun _ : ℤ ↦ ℂ) 2) ∈
      (⊥ : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) := by
    rw [htop]; exact Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  have h0 : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) 0 = 0 := congr($hmem 0)
  simp at h0

/-- For every badly approximable `θ : AddCircle (1 : ℝ)`, `lam : ℝ`, and `β : AddCircle (1 : ℝ)`,
the continuous spectral subspace of `sturmianPotential lam θ β` is the entire Hilbert space
`ℓ²(ℤ; ℂ)`. -/
@[megatheorem_corollary]
theorem continuousSubspace_sturmian_eq_top
    {θ : AddCircle (1 : ℝ)} (hθ : IsBadlyApproximable θ) (lam : ℝ)
    (β : AddCircle (1 : ℝ)) :
    (schrodingerSpectralPVM (sturmianPotential lam θ β)).continuousSubspace = ⊤ := by
  obtain ⟨α, hα, hβ⟩ := exists_isPurelyHausdorffContinuous_sturmian hθ lam
  let P := schrodingerSpectralPVM (sturmianPotential lam θ β)
  rw [eq_top_iff]
  have htop : hausdorffContinuousSubspace P α = ⊤ :=
    (isPurelyHausdorffContinuous_iff_subspace_eq_top P α).1 (hβ β)
  exact htop.symm.le.trans (hausdorffContinuousSubspace_le_continuousSubspace P hα.1)

/-- Absence of point spectrum across all phases: for every badly approximable
`θ : AddCircle (1 : ℝ)`, `lam : ℝ`, and `β : AddCircle (1 : ℝ)`, the pure-point spectral subspace of
`sturmianPotential lam θ β` is `⊥`. -/
@[megatheorem_corollary]
theorem purePointSubspace_sturmian_eq_bot
    {θ : AddCircle (1 : ℝ)} (hθ : IsBadlyApproximable θ) (lam : ℝ)
    (β : AddCircle (1 : ℝ)) :
    (schrodingerSpectralPVM (sturmianPotential lam θ β)).purePointSubspace = ⊥ := by
  let P := schrodingerSpectralPVM (sturmianPotential lam θ β)
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  have hcont : ψ ∈ P.continuousSubspace := by
    rw [continuousSubspace_sturmian_eq_top hθ lam β]; exact Submodule.mem_top
  have hsing : ∀ x : ℝ, P.diag ψ {x} = 0 := (P.mem_continuousSubspace_iff ψ).1 hcont
  have hemp : _root_.MeasureTheory.Measure.positiveSingletons (P.diag ψ) = ∅ := by
    ext x; simp [_root_.MeasureTheory.Measure.mem_positiveSingletons_iff, hsing x]
  have huniv : P.diag ψ Set.univ = 0 := by
    have h0 := (P.mem_purePointSubspace_iff ψ).1 hψ
    rwa [hemp, compl_empty] at h0
  rw [P.diag_univ ψ] at huniv
  simpa using huniv

/-- Concrete Pell / `√2` Sturmian quasicrystal corollary: for every nonzero coupling `lam ≠ 0`,
there exists `α ∈ (0, 1)` such that `sturmianPotential lam ((√2 : ℝ) : AddCircle 1) β` has purely
`α`-Hausdorff continuous spectrum for all phases `β : AddCircle (1 : ℝ)`. -/
@[megatheorem_corollary]
theorem exists_sturmian_sqrt_two_isPurelyHausdorffContinuous {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β : AddCircle (1 : ℝ),
      IsPurelyHausdorffContinuous
        (schrodingerSpectralPVM
          (sturmianPotential lam ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) β)) α :=
  damanikKillipLenz_sturmian_hausdorffContinuous isBadlyApproximable_coe_sqrt_two hlam

/-- Concrete Fibonacci / golden-ratio Sturmian quasicrystal corollary: for every nonzero coupling
`lam ≠ 0`, there exists `α ∈ (0, 1)` such that
`sturmianPotential lam ((Real.goldenRatio : ℝ) : AddCircle 1) β` has purely `α`-Hausdorff
continuous spectrum for all phases `β : AddCircle (1 : ℝ)`. -/
@[megatheorem_corollary]
theorem exists_sturmian_goldenRatio_isPurelyHausdorffContinuous {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β : AddCircle (1 : ℝ),
      IsPurelyHausdorffContinuous
        (schrodingerSpectralPVM
          (sturmianPotential lam ((Real.goldenRatio : ℝ) : AddCircle (1 : ℝ)) β)) α :=
  damanikKillipLenz_sturmian_hausdorffContinuous isBadlyApproximable_coe_goldenRatio hlam

/-! ### 3. Base-Case and Sharpness Checks (Standard Lean Axioms) -/

/-- Zero-coupling base case under standard Lean axioms: when `lam = 0`, the Sturmian Schrödinger
operator reduces to the free discrete Laplacian and is purely `α`-Hausdorff continuous for every
`α ∈ (0, 1)` and arbitrary rotation/phase `(θ, β)` (in particular for `θ = √2 mod 1`). -/
theorem sturmianSchrodinger_zero_coupling_isPurelyHausdorffContinuous
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (θ β : AddCircle (1 : ℝ)) :
    IsPurelyHausdorffContinuous (schrodingerSpectralPVM (sturmianPotential 0 θ β)) α :=
  isPurelyHausdorffContinuous_sturmianPotential_zero_left hα.2.le θ β

/-- Sharpness obstruction under standard Lean axioms: replacing a bounded-type Sturmian potential by
a non-ergodic rank-one point-defect potential `V · δ_{n, 0}` (`V ≠ 0`) destroys pure
`α`-Hausdorff spectral continuity for every `α > 0`. -/
theorem not_isPurelyHausdorffContinuous_point_defect_obstruction
    {V : ℝ} (hV : V ≠ 0) {α : ℝ} (hα : 0 < α) :
    ¬ IsPurelyHausdorffContinuous (schrodingerSpectralPVM (pointDefectPotential V)) α :=
  not_isPurelyHausdorffContinuous_pointDefectPotential hV hα

end PaperLib.JacobiOperator

