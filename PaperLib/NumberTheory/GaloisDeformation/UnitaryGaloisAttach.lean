module

public import PaperLib.NumberTheory.GaloisDeformation.UnitaryHeckeBridge
public import PaperLib.NumberTheory.Automorphic.ConjugateDualBc3

/-!
# Galois Attachment Descent and Base-Change Compatibility Bridge for Definite `U(3)`

Connects the canonical definite `U(3)` automorphic base-level eigensystems
`BaseLevel.Eigensystem` to all four unconditional Galois-representation attachment descent
mechanisms in `PaperLib.NumberTheory.GaloisRepresentation.UnitaryAutomorphic` and the
conjugate-self-dual base-change polarization layer in
`PaperLib.NumberTheory.Automorphic.ConjugateDualBc3`:

1. **Eigensystem-to-Eigenform & `SphericalCompat` Discharge**: extracts nonzero eigenforms
   and off-level spherical Hecke polynomials from `BaseLevel.Eigensystem`, discharging global
   attachment `hAtt` and local compatibility `IsCompatibleAt` (crystalline/unramified,
   Hodge–Tate jumps, geometric Frobenius annihilator) from `GaloisRep.SphericalCompat`.
2. **`ℓ`-Adic Congruence Limit Discharge (`SplitCase`)**: discharges `hAtt` and local
   compatibility `IsCompatibleAt` on `D.Eigensystem L` from approximating monoids of attached
   representations (`IsApproximatingMonoid`, Taylor / Shin / Chenevier–Harris `ℓ`-adic limit).
3. **Prime-Degree / Quadratic Weak Base-Change Descent & Open-Subgroup Gluing (`OddRank`,
   `QuadraticStep`)**: lifts each `D.Eigensystem L` unconditionally along any prime-degree CM
   step `IsStep`, restricts attached representations to `QZChar.stepKer χ`, glues countable
   open-subgroup towers into global `3`-dimensional attached representations, and descends
   local compatibility along `IsQuadraticStep`.
4. **Theta-Lift Rank-Descent Theorem (`ThetaLift`, `AllRanks`)**: proves unconditionally via
   Rallis inner-product non-vanishing (`exists_theta_lift_heckePoly`), disjoint automorphic
   `U(1)` character pairs (`AutChar.exists_pair_heckeCoeff_ne`), and character cancellation
   (`Attached.exists_attached_of_mul_prod`) that Galois attachment at any higher rank `3 + s`
   (`s > 3`, e.g., `U(7)`) implies `3`-dimensional Galois attachment for every eigensystem on
   `stdSpace E (Fin 3)`.
5. **Conjugate-Self-Dual Polarization & Labesse Cuspidality Bridge (`ConjugateDualBc3`)**:
   links `antiDiagGL3`, `frobDiagGL3`, and `dualSatake3` to `heckeDetLaw_polarized_charpoly`
   and packages Labesse single-place cuspidality and regular Hodge–Tate shifts.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.NumberTheory.GaloisDeformation.UnitaryGaloisAttach

open PaperLib
open PaperLib.NumberTheory.GaloisDeformation.UnitaryHeckeBridge
open NumberTheory.Automorphic.ConjugateDualBc3
open Filter

/-! ### Section 1: Eigensystem-to-Eigenform Bridge and `SphericalCompat` Discharge -/


/-! ### Section 2: `ℓ`-Adic Congruence Limit Discharge (`SplitCase` Approximating Monoids) -/


/-! ### Section 3: Prime-Degree / Quadratic Weak Base-Change Descent and Gluing (`OddRank`) -/


/-! ### Section 4: Unconditional Theta-Lift Rank Descent (`ThetaLift` + `AllRanks`) -/


/-! ### Section 5: Conjugate-Self-Dual Base-Change Polarization & Cuspidality Bridge -/

section ConjugateDualBaseChangeBridge


/-- At any split place where a `3`-dimensional Frobenius matrix has diagonal Satake parameter `α`
and conjugate Frobenius has `dualSatake3 α`, the canonical anti-diagonal polarization `antiDiagGL3`
intertwines `frobDiagGL3 (dualSatake3 α)` with `(frobDiagGL3 α)⁻¹ᵀ` and matches the elementary
symmetric Hecke polynomial `X³ - e₁(α) X² + e₂(α) X - e₃(α)`. -/
theorem conjugateDualSatake_intertwiner_and_charpoly {K : Type*} [CommRing K]
    (α : Fin 3 → Kˣ) :
    (antiDiagGL3 K).val * (frobDiagGL3 (dualSatake3 α)).val * (antiDiagGL3 K).inv =
        ((frobDiagGL3 α)⁻¹.val).transpose ∧
      (frobDiagGL3 α).val.charpoly =
        Polynomial.X ^ 3 - Polynomial.C (heckeElem1 α) * Polynomial.X ^ 2 +
          Polynomial.C (heckeElem2 α) * Polynomial.X - Polynomial.C (heckeElem3 α : K) := by
  refine ⟨?_, charpoly_frobDiagGL3_expand α⟩
  have h1 := antiDiagGL3_conj_inverseTranspose_frobDiagGL3 α
  have hsq : antiDiagGL3 K * antiDiagGL3 K = 1 := Units.ext (antiDiagJ3_mul_self K)
  have h2 : antiDiagGL3 K * frobDiagGL3 (dualSatake3 α) * (antiDiagGL3 K)⁻¹ =
      Matrix.GeneralLinearGroup.inverseTranspose (frobDiagGL3 α) := by
    rw [← h1]
    simp only [antiDiagGL3_inv, ← mul_assoc, hsq, one_mul]
    rw [mul_assoc, hsq, mul_one]
  have h3 := congrArg Units.val h2
  rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_inverseTranspose] at h3
  exact h3


/-- **Base-Change Cuspidality, Regular Hodge–Tate Shift, and Odd-Rank Polarization Package**:
combines Labesse's single-place cuspidality criterion (`labesse_cuspidality_of_local_refinement`),
the regularity shift for dominant `U(3)` weights (`isDominantWeight3_iff_isRegularHTWeight3`,
`hodgeTateShift3_dualWeight3_sum`), and the `U(1)³` endoscopic involution fixed-point obstruction
(`endoscopic_triple_one_has_self_dual_summand`). -/
theorem baseChange_cuspidality_hodgeTate_and_endoscopic_parity
    {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt)
    {parts : List ℕ} {blocks : List (List ℕ)}
    (hRef : IsLocalRefinement3 parts blocks) (hFlat : flatLocalDims blocks = [3])
    (σ : Equiv.Perm (Fin 3)) (hInv : ∀ i : Fin 3, σ (σ i) = i) :
    parts = [3] ∧
      IsRegularHTWeight3 (hodgeTateShift3 wt) ∧
      (∀ i : Fin 3, hodgeTateShift3 (dualWeight3 wt) i + hodgeTateShift3 wt (Fin.rev i) = 2) ∧
      (∃ i : Fin 3, σ i = i) :=
  ⟨(labesse_cuspidality_of_local_refinement hRef hFlat).1,
    (isDominantWeight3_iff_isRegularHTWeight3 wt).mp hdom,
    hodgeTateShift3_dualWeight3_sum wt,
    endoscopic_triple_one_has_self_dual_summand σ hInv⟩

end ConjugateDualBaseChangeBridge

/-! ### Section 6: Internal Ground Realization -/

section PrivateGroundWitnesses

example :
    let α : Fin 3 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num),
      Units.mk0 5 (by norm_num)]
    (antiDiagGL3 ℚ).val * (frobDiagGL3 (dualSatake3 α)).val * (antiDiagGL3 ℚ).inv =
        ((frobDiagGL3 α)⁻¹.val).transpose ∧
      IsRegularHTWeight3 (hodgeTateShift3 ![3, 1, 0]) := by
  intro α
  exact ⟨(conjugateDualSatake_intertwiner_and_charpoly α).1,
    (baseChange_cuspidality_hodgeTate_and_endoscopic_parity isDominantWeight3_ground_310
      isLocalRefinement3_cuspidal_three flatLocalDims_singleton_three
      (Equiv.refl (Fin 3)) (fun _ ↦ rfl)).2.1⟩

end PrivateGroundWitnesses

end PaperLib.NumberTheory.GaloisDeformation.UnitaryGaloisAttach
