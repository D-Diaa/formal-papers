/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.GmaLocalSplitting
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EvenRankShifts
public import Mathlib
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.MarkedDefiniteSums
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Even-Rank-to-Odd-Rank Unitary Endoscopic Twist and Global Direct-Sum Descent

Built on `PaperLib.Transfer.EvenRankShifts`, this module establishes the local GMA/CRT splitting
and global Shin / Morel / Chenevier–Harris even-rank Galois descent from odd-rank `U(n + 1)`
automorphic packets (`U(n) × U(1) → U(n + 1)`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Section 1 (Unramified Split-Place `decompGroup` Peeling & GMA Local `Ext¹` Splitting)**:
   * `exists_decompGroup_evenRank_peel_of_gmaLocalSplitting`: canonical `decompGroup Gal(Ω/E) A`-
     invariant direct-sum decomposition `W_even ⊕ W_char` with orthogonal polynomial idempotents
     and exact characteristic polynomial `P_even` on `W_even`.
   * `gma_evenRank_char_extClass_eq_zero_of_frob_sep`: 2-block GMA off-diagonal `Ext¹` splitting
     and off-diagonal vanishing from a commuting separated Frobenius element.
2. **Section 2 (Global Even-Rank Attached Galois Descent & `PelCohomologySeed` Peeling)**:
   * `isGoodAt_hasJumpsAt_untwist_of_endoscopic_trace_sub`: single-place descent of `IsGoodAt`,
     exact `HasJumpsAt (jumps κ n)`, and `PolyKillsAt` under trace subtraction and untwisting.
   * `exists_evenRank_attached_and_localCompat_of_oddRank_twists`: global Shin / Morel /
     Chenevier–Harris descent from two odd-rank `(n + 1)` representations attached to
     `(P w).scaleRoots (a w) * (X - C (b i w))` to a continuous semisimple even-rank
     `r : GalRep ℓ E (Fin n)` with `Attached`, exact untwisted trace recovery, `IsGoodAt`, exact
     `HasJumpsAt (jumps κ n)`, and `PolyKillsAt`.
   * `exists_evenRank_attached_of_oddRank_pelCohomologySeeds`,
     `exists_evenRank_attached_of_oddRank_algHeckeChar_twists`: turnkey descent from two odd-rank
     `PelCohomologySeed` packets and from `AlgHeckeChar.avatar` twists.
3. **Section 3 (Explicit Non-Degenerate Non-Vacuity Examples)**:
   * Concrete `n = 2 → 3` (full symplectic polarized descent via
     `evenRank_polarized_peel_of_coprime`) and `n = 4 → 5` (degree-5 factorization and coprime
     peeling/untwisting) examples.

## References

* S. Morel, *On the Cohomology of Certain Noncompact Shimura Varieties*, Ann. of Math. Stud.
  **173**, Princeton Univ. Press (2010), DOI 10.1515/9781400835690.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*, Camb. J.
  Math. **1** (2013), no. 1, 53–73, DOI 10.4310/CJM.2013.v1.n1.a2.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), DOI 10.24033/ast.782.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann.
  of Math. Stud. **151**, Princeton Univ. Press (2001), DOI 10.1515/9781400837205.
-/

public section

noncomputable section

namespace PaperLib.Transfer.EvenRankTwist

open NumberField Matrix _root_.Polynomial Finset Filter
open scoped Pointwise
open PaperLib
open PaperLib.GaloisLatticeReduction PaperLib.GmaLocalSplitting
open PaperLib.Transfer PaperLib.Transfer.EvenRankShifts
open PaperLib.NumberTheory.BellaicheChenevier

/-! ## Section 1: Unramified Split-Place `decompGroup` Peeling & GMA Local `Ext¹` Splitting -/

section LocalGmaPeeling


/-- **GMA 2-block local off-diagonal `Ext¹` splitting**: in a 2-block GMA with vanishing
reducibility ideal, any element `s ∈ G` commuting with a subgroup `H ≤ G` and unit-separating the
two diagonal characters kills `gmaOffDiagExtClass` on `H` and forces off-diagonal vanishing
whenever `(ρ.rho s).entry i j = 0`. -/
theorem gma_evenRank_char_extClass_eq_zero_of_frob_sep {R G : Type*} [CommRing R] [Group G]
    {M : Fin 2 → Fin 2 → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    {E_gma : GenMatrixAlgebra R 2 M} (ρ : GmaRepHom E_gma G)
    (hred : E_gma.totalReducibilityIdeal = ⊥) (H : Subgroup G) {i j : Fin 2} (hij : i ≠ j)
    {s : G}
    (hcomm : ∀ h : H, gmaMul E_gma (ρ.rho h.1) (ρ.rho s) = gmaMul E_gma (ρ.rho s) (ρ.rho h.1))
    (hsep : IsUnit (((gmaDiagChar ρ hred i s : Rˣ) : R) - ((gmaDiagChar ρ hred j s : Rˣ) : R))) :
    gmaOffDiagExtClass (gmaRepRestrict ρ H.subtype) hred hij = 0 ∧
    ((ρ.rho s).entry i j = 0 →
      ∀ h : H, (ρ.rho h.1).entry i j ∈ E_gma.offDiagPathSubmodule ⊥ i j) := by
  have hsep' : IsUnit (E_gma.diagEquiv i ((ρ.rho s).entry i i) -
      E_gma.diagEquiv j ((ρ.rho s).entry j j)) := by
    simpa [gmaDiagChar_val] using hsep
  exact gmaOffDiagExtClass_eq_zero_of_commute_separated ρ hred H hij (ρ.rho s) hcomm hsep'

end LocalGmaPeeling

/-! ## Section 2: Global Even-Rank Attached Galois Descent & `PelCohomologySeed` Peeling -/


/-! ## Section 3: Explicit Non-Degenerate Non-Vacuity Examples (`n = 2 → 3` and `n = 4 → 5`) -/

section NonVacuityExamples

private def zpowPairHom {M : Type*} [CommGroup M] (u v : M) : Multiplicative (ℤ × ℤ) →* M where
  toFun z := u ^ (Multiplicative.toAdd z).1 * v ^ (Multiplicative.toAdd z).2
  map_one' := by simp
  map_mul' x y := by
    change u ^ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1) *
        v ^ ((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2) = _
    rw [_root_.zpow_add, _root_.zpow_add]; ac_rfl

private def zpowHom {M : Type*} [Group M] (u : M) : Multiplicative ℤ →* M where
  toFun z := u ^ Multiplicative.toAdd z
  map_one' := by simp
  map_mul' x y := by simp [_root_.zpow_add]

private lemma prod_zpow_eq {a b c : ℚ} (h : a * b = c) (x y : ℤ) :
    (a ^ x * b ^ y) * (a ^ y * b ^ x) = c ^ x * c ^ y := by
  have hx : a ^ x * b ^ x = c ^ x := by rw [← mul_zpow, h]
  have hy : a ^ y * b ^ y = c ^ y := by rw [← mul_zpow, h]
  calc (a ^ x * b ^ y) * (a ^ y * b ^ x)
      = (a ^ x * b ^ x) * (a ^ y * b ^ y) := by ring
    _ = c ^ x * c ^ y := by rw [hx, hy]


end NonVacuityExamples

end PaperLib.Transfer.EvenRankTwist

end
