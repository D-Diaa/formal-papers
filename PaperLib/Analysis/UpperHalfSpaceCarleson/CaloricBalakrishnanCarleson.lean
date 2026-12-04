module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricBalakrishnanConverse
public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricBalakrishnanForward

/-!
# Two-Sided Parabolic Balakrishnan Carleson Equivalence (`α ∈ (-1, 1)`)

This module combines the forward bound from `CaloricBalakrishnanForward` with the converse bound
from `CaloricBalakrishnanConverse` to obtain the full two-sided membership and seminorm equivalence
`‖u‖_{𝒯^{α, 2}} ∼ ‖(-Δ)^{-α/2} u‖_{T^{α, 2}}` (`‖u‖_{α, 2, †}`) on `CB(E × (0, ∞))` for every
`α ∈ (-1, 1)` (`\label{thm:uhc-caloric-trace}`(ii)).

## Main declarations

* `MeasureTheory.caloricBalakrishnanSeminorm_le_scaledCaloricCarlesonSeminorm` (re-exported via
  `CaloricBalakrishnanForward`).
* `MeasureTheory.scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le`,
  `MeasureTheory.scaledCaloricCarlesonSeminorm_le_caloricBalakrishnanSeminorm` (re-exported via
  `CaloricBalakrishnanConverse`).
* `MeasureTheory.memScaledCaloricCarleson_iff_memCaloricCarleson_caloricBalakrishnanOp`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Membership equivalence `𝒯^{α, 2} ↔ (-Δ)^{-α/2} u ∈ T^{α, 2}` on `CB(E × (0, ∞))`**
(`\label{thm:uhc-caloric-trace}`(ii)): for `α ∈ (-1, 1)` and `u ∈ CB(E × (0, ∞))`,
`MemScaledCaloricCarleson α u ↔ MemCaloricCarleson α (caloricBalakrishnanOp α u)`. -/
theorem memScaledCaloricCarleson_iff_memCaloricCarleson_caloricBalakrishnanOp [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {u : E → ℝ → ℝ} (hu : MemCaloricBloch u) :
    MemScaledCaloricCarleson α u ↔ MemCaloricCarleson α (caloricBalakrishnanOp α u) := by
  obtain ⟨C₁, _, hfwd⟩ :=
    caloricBalakrishnanSeminorm_le_scaledCaloricCarlesonSeminorm (E := E) hα_gt hα_lt
  obtain ⟨C₂, _, hconv⟩ :=
    scaledCaloricCarlesonSeminorm_le_caloricBalakrishnanSeminorm (E := E) hα_gt hα_lt
  constructor
  · intro h
    refine ⟨isCaloricOnUpperHalfSpace_caloricBalakrishnanOp_of_memCaloricBloch hα_gt hα_lt hu, ?_⟩
    exact (hfwd hu.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)
  · intro h
    refine ⟨hu.1, (hconv hu).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩

end MeasureTheory
