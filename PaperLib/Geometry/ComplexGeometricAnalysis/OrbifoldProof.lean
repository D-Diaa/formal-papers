/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldReduction

import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldCoker
import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSlope
import Mathlib.Tactic.Linarith

/-!
# Proof of Langer's Orbifold Discrepancy Nonnegativity over `ℂ`

Combines the combinatorial reduction and `GL(3, ℂ)` general-position theorem
(`OrbifoldReduction`) with the balanced quadratic multiplicity bound
`balanced_sum_sq_ge` (`OrbifoldSlope`) to prove nonnegativity of Langer's orbifold
discrepancy for every complex projective line arrangement and admissible weight `α`.
-/

@[expose] public section

namespace Projectivization

/-- Over `ℂ`, Langer's orbifold discrepancy
`-α² |𝒜| + ∑_{p ∈ S} w_Langer(m(p), α)` is nonnegative for every projective line
arrangement `𝒜` and admissible rational weight `α ∈ [0, 1]` satisfying `3 ≤ α |𝒜|` and
`1 ≤ α (|𝒜| - m(p))` for all `p`. -/
theorem langer_discrepancy_nonneg_complex
    {𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ))}
    (h𝒜 : ∀ L ∈ 𝒜, Module.finrank ℂ L.submodule = 2)
    {S : Finset (Projectivization ℂ (Fin 3 → ℂ))}
    (m : Projectivization ℂ (Fin 3 → ℂ) → ℕ)
    (hm : ∀ p [DecidablePred fun L : Subspace ℂ (Fin 3 → ℂ) ↦ p ∈ L],
      m p = (𝒜.filter fun L ↦ p ∈ L).card)
    (hS : ∀ p, p ∈ S ↔ 2 ≤ m p)
    {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (h3 : 3 ≤ α * (𝒜.card : ℚ))
    (hgap : ∀ p : Projectivization ℂ (Fin 3 → ℂ), 1 ≤ α * ((𝒜.card : ℚ) - (m p : ℚ))) :
    0 ≤ -α ^ 2 * (𝒜.card : ℚ) +
      ∑ p ∈ S,
        if (m p : ℚ) * α ≤ 2 then (α ^ 2 / 4) * (4 * (m p : ℚ) - (m p : ℚ) ^ 2)
        else 1 - α * (m p : ℚ) + α ^ 2 * (m p : ℚ) := by
  classical
  have hd : 3 ≤ 𝒜.card := by
    have hq : (3 : ℚ) ≤ (𝒜.card : ℚ) := by nlinarith
    exact_mod_cast hq
  refine langer_discrepancy_nonneg_of_balanced_bound h𝒜 m hm hS hα0 hα1 hgap fun hbal ↦ ?_
  obtain ⟨ℓ, pts, hne, hnotZ, hind, hmem, hpts_nz, hcorr, hsum_sq⟩ :=
    exists_generalPosition_forms h𝒜 m hm hS
  let A : LineArrangementForms 𝒜.card :=
    { hd := hd,
      forms := ℓ,
      ne_zero := hne,
      not_Z := hnotZ,
      pairwise_indep := hind,
      pts := pts,
      mem_pts_iff := hmem,
      pts_nonzero := hpts_nz }
  have hbalA : ∀ p ∈ A.pts, 3 * A.mult p ≤ 2 * 𝒜.card := fun p _ ↦ by
    obtain ⟨q, hq⟩ := hcorr p
    rw [LineArrangementForms.mult_def]
    change 3 * (Finset.univ.filter fun i ↦ p.rep ⬝ᵥ ℓ i = 0).card ≤ 2 * 𝒜.card
    rw [hq]
    exact hbal q
  have hbound_z : 4 * (𝒜.card : ℤ) ^ 2 ≤ 3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2 :=
    balanced_sum_sq_ge A hbalA
  have hbound_q : 4 * (𝒜.card : ℚ) ^ 2 ≤ 3 * ∑ p ∈ A.pts, (A.mult p : ℚ) ^ 2 := by
    exact_mod_cast hbound_z
  have hsum_eq : ∑ p ∈ A.pts, (A.mult p : ℚ) ^ 2 = ∑ p ∈ S, (m p : ℚ) ^ 2 := by
    rw [← hsum_sq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [LineArrangementForms.mult_def]
  linarith

end Projectivization

end
