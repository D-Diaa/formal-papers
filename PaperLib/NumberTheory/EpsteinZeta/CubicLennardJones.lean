module

public import PaperLib.NumberTheory.EpsteinZeta.PlanarExtremals

/-!
# Three-Dimensional Lennard–Jones Ground-State Conjecture

This module formulates Bétermin's three-dimensional Lennard–Jones ground-state conjecture (2019)
for the face-centered cubic lattice `ZLattice.fccUnitLattice` (`D₃`) as a `Prop` predicate under
standard Lean axioms, proves its equivalence to unit-covolume minimization of
`ZLattice.epsteinLJRatio`, and derives strict separation against `ZLattice.stdUnitLattice 3` (`ℤ³`)
and `ZLattice.bccUnitLattice` (`D₃*`).

## Main declarations

* `ZLattice.BeterminThreeDimLennardJonesConjecture`,
  `ZLattice.beterminThreeDimLennardJonesConjecture_def`.
* `ZLattice.beterminThreeDimLennardJonesConjecture_iff_epsteinLJRatio`,
  `ZLattice.BeterminThreeDimLennardJonesConjecture.epsteinLJRatio_ge`.
* `ZLattice.BeterminThreeDimLennardJonesConjecture.lt_stdUnitLattice`,
  `ZLattice.BeterminThreeDimLennardJonesConjecture.lt_bccUnitLattice`.
-/

public section

open MeasureTheory Module Submodule
open scoped Pointwise

namespace ZLattice

open PaperLib.ZLattice

/-- **Bétermin Three-Dimensional Lennard–Jones Conjecture** (L. Bétermin, *Anal. Math. Phys.* 9(1),
2019, 403–426, Conjecture 1.7): for all exponents `3 < β < α` and amplitudes `0 < a, 0 < b`, the
optimally scaled face-centered cubic lattice
`(planarLJOptScale a b α β fccUnitLattice) • fccUnitLattice` uniquely minimizes the generalized
Lennard–Jones energy `latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))` up to `IsIsometric`
among all full discrete lattices in `EuclideanSpace ℝ (Fin 3)`. -/
def BeterminThreeDimLennardJonesConjecture : Prop :=
  ∀ {a b α β : ℝ}, 0 < a → 0 < b → 3 < β → β < α →
    ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology M] [IsZLattice ℝ M],
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
          ((planarLJOptScale a b α β fccUnitLattice) • fccUnitLattice) ≤
        latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ∧
      (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ≤
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
            ((planarLJOptScale a b α β fccUnitLattice) • fccUnitLattice) →
        IsIsometric M ((planarLJOptScale a b α β fccUnitLattice) • fccUnitLattice))

/-- Definitional expansion of `ZLattice.BeterminThreeDimLennardJonesConjecture`. -/
@[simp, grind =]
theorem beterminThreeDimLennardJonesConjecture_def :
    BeterminThreeDimLennardJonesConjecture ↔
      ∀ {a b α β : ℝ}, 0 < a → 0 < b → 3 < β → β < α →
        ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology M] [IsZLattice ℝ M],
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
              ((planarLJOptScale a b α β fccUnitLattice) • fccUnitLattice) ≤
            latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ∧
          (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ≤
              latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
                ((planarLJOptScale a b α β fccUnitLattice) • fccUnitLattice) →
            IsIsometric M ((planarLJOptScale a b α β fccUnitLattice) • fccUnitLattice)) :=
  Iff.rfl

private lemma threeDim_opt_energy_le_iff {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 3 < β) (hα : β < α) {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) ((planarLJOptScale a b α β L₁) • L₁) ≤
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) ((planarLJOptScale a b α β L₂) • L₂) ↔
      epsteinLJRatio α β L₁ ≤ epsteinLJRatio α β L₂ := by
  have hdim : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by rw [finrank_euclideanSpace_fin]; omega
  have hβ' : (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < β := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hβ
  have hβ_pos : 0 < β := by linarith
  have hα_pos : 0 < α := hβ_pos.trans hα
  have hsub : 0 < α - β := sub_pos.mpr hα
  set C : ℝ := ((α - β) / α) * (β / α) ^ (β / (α - β)) * (b ^ α / a ^ β) ^ (1 / (α - β))
  have hC_pos : 0 < C :=
    mul_pos (mul_pos (div_pos hsub hα_pos) (Real.rpow_pos_of_pos (div_pos hβ_pos hα_pos) _))
      (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos ha _)) _)
  have he₁ : 0 < epsteinLJRatio α β L₁ := epsteinLJRatio_pos hdim (hβ'.trans hα) hβ'
  have he₂ : 0 < epsteinLJRatio α β L₂ := epsteinLJRatio_pos hdim (hβ'.trans hα) hβ'
  have hv₁ := (latticeEnergy_lennardJones_smul_ge (L := L₁) hdim ha hb hβ' hα).2
  have hv₂ := (latticeEnergy_lennardJones_smul_ge (L := L₂) hdim ha hb hβ' hα).2
  rw [show -((α - β) / α) * (β / α) ^ (β / (α - β)) * (b ^ α / a ^ β) ^ (1 / (α - β)) = -C by
    dsimp [C]; ring] at hv₁ hv₂
  rw [hv₁, hv₂, mul_le_mul_left_of_neg (neg_neg_of_pos hC_pos), neg_div,
    Real.rpow_neg he₂.le, Real.rpow_neg he₁.le,
    inv_le_inv₀ (Real.rpow_pos_of_pos he₂ _) (Real.rpow_pos_of_pos he₁ _),
    Real.rpow_le_rpow_iff he₁.le he₂.le (one_div_pos.mpr hsub)]

private lemma smul_iso_unit_three {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    (hL₁ : IsUnitCovolume L₁) (hL₂ : IsUnitCovolume L₂)
    (hiso : IsIsometric (l₁ • L₁) (l₂ • L₂)) : IsIsometric L₁ L₂ := by
  have : DiscreteTopology L₁ := hL₁.discreteTopology
  have : IsZLattice ℝ L₁ := hL₁.isZLattice
  have : DiscreteTopology L₂ := hL₂.discreteTopology
  have : IsZLattice ℝ L₂ := hL₂.isZLattice
  have : NeZero l₁ := ⟨hl₁.ne'⟩
  have : NeZero l₂ := ⟨hl₂.ne'⟩
  have hcov : covolume (l₁ • L₁) = covolume (l₂ • L₂) := hiso.covolume_eq
  rw [covolume_smul L₁ volume, covolume_smul L₂ volume, hL₁.covolume_eq_one,
    hL₂.covolume_eq_one, mul_one, mul_one, finrank_euclideanSpace_fin,
    abs_of_pos hl₁, abs_of_pos hl₂] at hcov
  have hl_eq : l₁ = l₂ := (pow_left_inj₀ hl₁.le hl₂.le (by decide)).mp hcov
  subst hl_eq
  exact (isIsometric_smul_iff hl₁.ne').mp hiso

/-- **Equivalence with unit-covolume `epsteinLJRatio` minimization**:
`BeterminThreeDimLennardJonesConjecture` holds if and only if for all `3 < β < α` and every
unit-covolume lattice `L` in `EuclideanSpace ℝ (Fin 3)`, `fccUnitLattice` minimizes
`epsteinLJRatio α β` up to `IsIsometric`. -/
theorem beterminThreeDimLennardJonesConjecture_iff_epsteinLJRatio :
    BeterminThreeDimLennardJonesConjecture ↔
      ∀ {α β : ℝ}, 3 < β → β < α →
        ∀ {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}, IsUnitCovolume L →
          epsteinLJRatio α β fccUnitLattice ≤ epsteinLJRatio α β L ∧
            (epsteinLJRatio α β L = epsteinLJRatio α β fccUnitLattice →
              IsIsometric L fccUnitLattice) := by
  have hdim : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by rw [finrank_euclideanSpace_fin]; omega
  rw [beterminThreeDimLennardJonesConjecture_def]
  refine ⟨fun hconj {α β} hβ hα {L} hL ↦ ?_, fun hrat {a b α β} ha hb hβ hα M _ _ ↦ ?_⟩
  · have : DiscreteTopology L := hL.discreteTopology
    have : IsZLattice ℝ L := hL.isZLattice
    have hβ' : (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < β := by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast hβ
    have hlL : 0 < planarLJOptScale 1 1 α β L :=
      planarLJOptScale_pos hdim zero_lt_one zero_lt_one (hβ'.trans hα) hβ'
    have hlD : 0 < planarLJOptScale 1 1 α β fccUnitLattice :=
      planarLJOptScale_pos hdim zero_lt_one zero_lt_one (hβ'.trans hα) hβ'
    have : NeZero (planarLJOptScale 1 1 α β L) := ⟨hlL.ne'⟩
    obtain ⟨hle, huniq⟩ := hconj zero_lt_one zero_lt_one hβ hα ((planarLJOptScale 1 1 α β L) • L)
    refine ⟨(threeDim_opt_energy_le_iff zero_lt_one zero_lt_one hβ hα).mp hle, fun heq ↦ ?_⟩
    have he_le := (threeDim_opt_energy_le_iff zero_lt_one zero_lt_one hβ hα).mpr heq.le
    exact smul_iso_unit_three hlL hlD hL isUnitCovolume_fccUnitLattice (huniq he_le)
  · have hβ' : (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < β := by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast hβ
    have hcov_pos : 0 < covolume M := covolume_pos M volume
    set c : ℝ := covolume M ^ ((1 : ℝ) / (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hcov_pos _
    have hcinv : c⁻¹ = covolume M ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)⁻¹) := by
      dsimp [c]; rw [← Real.rpow_neg hcov_pos.le, one_div]
    set L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) := c⁻¹ • M
    have hL : IsUnitCovolume L := by
      dsimp [L]; rw [hcinv]; exact isUnitCovolume_covolume_inv_pow_smul M hdim
    have : DiscreteTopology L := hL.discreteTopology
    have : IsZLattice ℝ L := hL.isZLattice
    have hcL : c • L = M := by
      ext x; simp only [L, mem_smul_pointwise_iff_exists]; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [smul_smul, mul_inv_cancel₀ hc_pos.ne'] using hz
      · intro hx; exact ⟨c⁻¹ • x, ⟨x, hx, rfl⟩, smul_inv_smul₀ hc_pos.ne' x⟩
    obtain ⟨h1d, _⟩ := latticeEnergy_lennardJones_smul_ge (L := L) hdim ha hb hβ' hα
    obtain ⟨he_le, he_uniq⟩ := hrat hβ hα hL
    have hopt_le : latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
          ((planarLJOptScale a b α β fccUnitLattice) • fccUnitLattice) ≤
        latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
          ((planarLJOptScale a b α β L) • L) :=
      (threeDim_opt_energy_le_iff ha hb hβ hα).mpr he_le
    have hL_le_M := (h1d hc_pos).1
    rw [hcL] at hL_le_M
    refine ⟨hopt_le.trans hL_le_M, fun hM_le ↦ ?_⟩
    have hLLd : IsIsometric L fccUnitLattice := he_uniq (le_antisymm
      ((threeDim_opt_energy_le_iff ha hb hβ hα).mp (hL_le_M.trans hM_le)) he_le)
    have hc_eq : c = planarLJOptScale a b α β L :=
      (h1d hc_pos).2.mp (le_antisymm (hcL ▸ hM_le.trans hopt_le) (hcL ▸ hL_le_M))
    rw [← hcL, hc_eq, ZLattice.IsIsometric.planarLJOptScale_eq hLLd a b α β]
    exact hLLd.smul (planarLJOptScale a b α β fccUnitLattice)

/-- Extract unit-covolume `epsteinLJRatio` minimization from
`BeterminThreeDimLennardJonesConjecture`. -/
theorem BeterminThreeDimLennardJonesConjecture.epsteinLJRatio_ge
    (hconj : BeterminThreeDimLennardJonesConjecture) {α β : ℝ} (hβ : 3 < β) (hα : β < α)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} (hL : IsUnitCovolume L) :
    epsteinLJRatio α β fccUnitLattice ≤ epsteinLJRatio α β L ∧
      (epsteinLJRatio α β L = epsteinLJRatio α β fccUnitLattice →
        IsIsometric L fccUnitLattice) :=
  beterminThreeDimLennardJonesConjecture_iff_epsteinLJRatio.mp hconj hβ hα hL

/-- Conditionally on `BeterminThreeDimLennardJonesConjecture`, `fccUnitLattice` has strictly
smaller `epsteinLJRatio α β` than `stdUnitLattice 3` (`ℤ³`) for all `3 < β < α`. -/
theorem BeterminThreeDimLennardJonesConjecture.lt_stdUnitLattice
    (hconj : BeterminThreeDimLennardJonesConjecture) {α β : ℝ} (hβ : 3 < β) (hα : β < α) :
    epsteinLJRatio α β fccUnitLattice < epsteinLJRatio α β (stdUnitLattice 3) := by
  obtain ⟨hle, heq⟩ := hconj.epsteinLJRatio_ge hβ hα (isUnitCovolume_stdUnitLattice 3)
  exact lt_of_le_of_ne hle fun h ↦ not_isIsometric_fccUnitLattice_stdUnitLattice (heq h.symm).symm

/-- Conditionally on `BeterminThreeDimLennardJonesConjecture`, `fccUnitLattice` has strictly
smaller `epsteinLJRatio α β` than `bccUnitLattice` (`D₃*`) for all `3 < β < α`. -/
theorem BeterminThreeDimLennardJonesConjecture.lt_bccUnitLattice
    (hconj : BeterminThreeDimLennardJonesConjecture) {α β : ℝ} (hβ : 3 < β) (hα : β < α) :
    epsteinLJRatio α β fccUnitLattice < epsteinLJRatio α β bccUnitLattice := by
  obtain ⟨hle, heq⟩ := hconj.epsteinLJRatio_ge hβ hα isUnitCovolume_bccUnitLattice
  exact lt_of_le_of_ne hle fun h ↦ not_isIsometric_fccUnitLattice_bccUnitLattice (heq h.symm).symm

end ZLattice

end
