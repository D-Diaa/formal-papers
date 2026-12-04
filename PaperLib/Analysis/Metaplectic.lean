module

public import PaperLib.Analysis.Metaplectic.Irreducibility
public import PaperLib.Analysis.Metaplectic.Operator
public import PaperLib.Analysis.Metaplectic.QuadraticChirp
public import PaperLib.Analysis.Metaplectic.SchwartzKernel
public import PaperLib.Analysis.Metaplectic.TimeFrequencyShift

/-!
# Multidimensional Time-Frequency Shifts, Tempered Kernels, and Metaplectic Operators

Umbrella module re-exporting the reusable Layer 3 metaplectic harmonic analysis infrastructure:

- `PaperLib.Analysis.Metaplectic.TimeFrequencyShift`: phase-space geometry on
  `EuclideanSpace ℝ (ι ⊕ ι)`, standard symplectic form, symmetric time-frequency shifts on
  `𝓢`, `Lᵖ`, and `𝓢'`, projective representation laws, orbit continuity, faithfulness, and
  tensor-product factorization.
- `PaperLib.Analysis.Metaplectic.SchwartzKernel`: sum-indexed Schwartz and `L²` tensor
  products, completed projective tensor isomorphism, multi-space tensor density, sequential vs
  topological weak* continuity, linear and bilinear tempered Schwartz kernel theorems, and
  characterization of translation- and modulation-invariant tempered distributions.
- `PaperLib.Analysis.Metaplectic.QuadraticChirp`: multidimensional symmetric quadratic chirp
  automorphisms and Fourier-conjugated upper-shear generators on `𝓢`, `L²`, and `𝓢'`.
- `PaperLib.Analysis.Metaplectic.Operator`: generator intertwining and explicit five-shear
  construction of compatible metaplectic automorphisms on `𝓢`, `L²`, and `𝓢'` for every
  symplectic matrix `A ∈ Sp(ι, ℝ)`.
- `PaperLib.Analysis.Metaplectic.Irreducibility`: topological cyclicity of nonzero Schwartz
  vectors under symmetric time-frequency shifts, nonexistence of nonzero `Lᵖ` eigendistributions
  (`1 ≤ p < ∞`), the distributional Schur lemma, and projective uniqueness of unitary metaplectic
  intertwiners.

## Main declarations

- `Metaplectic.existsUnique_eq_smul_metaplecticLp_of_intertwine`: projective uniqueness of any
  unitary metaplectic intertwiner `U : L² ≃ₗᵢ[ℂ] L²` for `A : Matrix.symplecticGroup ι ℝ` up to
  a unimodular scalar `c : ℂ` (`‖c‖ = 1`), and its Schwartz-space restriction
  `Metaplectic.metaplecticSchwartz A`.
-/

public section

open MeasureTheory
open scoped SchwartzMap

namespace Metaplectic

/-- **Projective uniqueness of unitary metaplectic intertwiners**: any `ℂ`-linear isometric
automorphism `U : L²(ℝ^ι, ℂ) ≃ₗᵢ[ℂ] L²(ℝ^ι, ℂ)` intertwining symmetric time-frequency shifts via
`A : Matrix.symplecticGroup ι ℝ` equals `c • metaplecticLp A` for a unique unimodular scalar
`c : ℂ` (`‖c‖ = 1`), and in particular restricts on Schwartz functions to
`c • metaplecticSchwartz A`. -/
theorem existsUnique_eq_smul_metaplecticLp_of_intertwine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.symplecticGroup ι ℝ)
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)))
    (hU : ∀ (z : EuclideanSpace ℝ (ι ⊕ ι))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))),
      U (tfShiftLp 2 z (U.symm f)) = tfShiftLp 2 (Matrix.toEuclideanLin A.1 z) f) :
    ∃! c : ℂ, ‖c‖ = 1 ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)), U f = c • metaplecticLp A f) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), U (f.toLp 2) = (c • metaplecticSchwartz A f).toLp 2) := by
  have hinter : ∀ (z : EuclideanSpace ℝ (ι ⊕ ι))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))),
      U (tfShiftLp 2 z (U.symm f)) =
        metaplecticLp A (tfShiftLp 2 z ((metaplecticLp A).symm f)) := by
    intro z f
    rw [hU z f, metaplecticLp_tfShiftLp_conj A z f]
  obtain ⟨c, ⟨hc_norm, hc_eq⟩, hc_uniq⟩ :=
    existsUnique_eq_smul_of_intertwine_tfShiftLp U (metaplecticLp A) hinter
  refine ⟨c, ⟨hc_norm, hc_eq, fun f ↦ ?_⟩, fun c' ⟨hc'_norm, hc'_eq, _⟩ ↦
    hc_uniq c' ⟨hc'_norm, hc'_eq⟩⟩
  calc U (f.toLp 2)
      = c • metaplecticLp A (f.toLp 2) := hc_eq (f.toLp 2)
    _ = c • (metaplecticSchwartz A f).toLp 2 := by rw [toLp_metaplecticSchwartz]
    _ = (c • metaplecticSchwartz A f).toLp 2 :=
      ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul c (metaplecticSchwartz A f)).symm

end Metaplectic
