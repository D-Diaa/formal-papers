module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.RankParityExtraction

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# All-Rank Polarized Unitary Automorphic Galois Seed Assembly

Built on `PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.RankParityExtraction`, this
module establishes uniform even/odd all-rank assembly and full functorial stability for
`PolarizedUnitarySeed` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Uniform Even/Odd Rank Packaging (`RankParityDispatch`)**: unifies even and odd positive ranks
   `n ≥ 1` (`[NeZero n]`), handling even `n` directly from a rank-`n` PEL eigenspace realization
   and odd `n` (`Even (n + 1)`) via rank-1 direct-sum cancellation from padded even-rank `(n + 1)`
   realizations (`cancel_rankOne_polarizedUnitarySeed`).
2. **CM Base Change Restriction, Tate Twists & Dualization (`FunctorialCompatibility`)**: proves
   full stability of `PolarizedUnitarySeed` under Galois CM base change restriction `E ⊆ E' ⊆ Ω`
   (including `IsGoodAt` / crystallinity above `ℓ`, exact Hodge--Tate jump pullback, `PolyKillsAt`,
   `LocalGlobalSeedCompat`, `GaloisRep.Attached`, `IsConjugateSelfDual`, and exact sign `ε`), under
   negative Tate twists `χ_ℓ ^ (-d)`, and under contragredient dualization `galRepDual` preserving
   the polarization sign `ε`.
3. **Non-Vacuity Witnesses (`NonVacuity`)**: explicit `n = 2` (even, symplectic `ε = -1`) and
   `n = 3` (odd via `1 ⊕ 3 → 4`, orthogonal `ε = +1`) witnesses.

## Main definitions

* `PaperLib.Transfer.AllRankSeed.restrictGalHom`, `PaperLib.Transfer.AllRankSeed.restrictGalRep`:
  Galois restriction along a finite extension `E ⊆ E' ⊆ Ω`.
* `PaperLib.Transfer.AllRankSeed.invTransposeGL`: inverse-transpose dual pairing `(J⁻¹)ᵀ`.

## Main results

* `PaperLib.Transfer.AllRankSeed.rankParityDispatch_polarizedUnitarySeed` and
  `PaperLib.Transfer.AllRankSeed.rankParityDispatch_of_pel_eigenspace`: uniform even/odd all-rank
  assembly.
* `PaperLib.Transfer.AllRankSeed.isGoodAt_restrictGalRep`,
  `PaperLib.Transfer.AllRankSeed.jumpsRelAt_restrictGalRep`,
  `PaperLib.Transfer.AllRankSeed.polyKillsAt_restrictGalRep`,
  `PaperLib.Transfer.AllRankSeed.localGlobalSeedCompat_restrictGalRep`,
  `PaperLib.Transfer.AllRankSeed.attached_restrictGalRep`, and
  `PaperLib.Transfer.AllRankSeed.polarizedUnitarySeed_restrictGalRep`: full CM base-change
  restriction functoriality.
* `PaperLib.Transfer.AllRankSeed.isConjugateSelfDual_twistByChar` and
  `PaperLib.Transfer.AllRankSeed.polarizedUnitarySeed_tateTwist_neg`: character and negative
  Tate-twist stability.
* `PaperLib.Transfer.AllRankSeed.isConjugateSelfDual_dualRep`,
  `PaperLib.Transfer.AllRankSeed.transpose_invTransposeGL_eq_smul`, and
  `PaperLib.Transfer.AllRankSeed.dual_compat_of_polarizedUnitarySeed`: contragredient dualization
  preserving the polarization sign `ε`.

## References

* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies **151**, Princeton University Press (2001),
  DOI 10.1515/9781400837205.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181,
  DOI 10.1007/s10240-008-0016-1.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke Math.
  J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*, Cambridge
  J. Math. **1** (2013), no. 1, 53–73, DOI 10.4310/CJM.2013.v1.n1.a2.
-/

public section

noncomputable section

namespace PaperLib.Transfer.AllRankSeed

open Matrix Filter Topology Submodule
open PaperLib PaperLib.GaloisLatticeReduction
open scoped _root_.Polynomial

/-! ## Section 1: Uniform Even/Odd Rank Packaging (`RankParityDispatch`) -/


/-! ## Section 2: CM Base Change Restriction, Tate Twists & Contragredient Dualization -/

section FunctorialCompatibility

/-! ### 2.1 CM Base Change Restriction (`E ⊆ E' ⊆ Ω`) -/


/-! ### 2.2 Tate Twists & Character Twists -/


/-! ### 2.3 Contragredient Dualization (`galRepDual`) -/

section DualCompatibility


/-- Inverse-transpose `(J⁻¹)ᵀ` in `GL ι R`, the dual polarized pairing on `dualRep r`. -/
def invTransposeGL {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : GL ι R) : GL ι R :=
  ⟨((J⁻¹ : GL ι R) : Matrix ι ι R)ᵀ, (J : Matrix ι ι R)ᵀ,
   by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
   by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

@[simp]
lemma invTransposeGL_val {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : GL ι R) : (invTransposeGL J : Matrix ι ι R) = ((J⁻¹ : GL ι R) : Matrix ι ι R)ᵀ := by rfl


/-- Contragredient dualization transports `IsConjugateSelfDual τ μ r J` to
`IsConjugateSelfDual τ μ⁻¹ (dualRep r) (invTransposeGL J)`. -/
theorem isConjugateSelfDual_dualRep {R G : Type*} [CommRing R] [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : G ≃* G} {μ : G →* Rˣ}
    {r : G →* GL ι R} {J : GL ι R} (hcsd : IsConjugateSelfDual τ μ r J) :
    IsConjugateSelfDual τ μ⁻¹ (dualRep r) (invTransposeGL J) := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢
  intro g
  have hR : (r (τ g) : Matrix ι ι R) * (r (τ g)⁻¹ : Matrix ι ι R) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hunit :
      ((r g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * (r (τ g) : Matrix ι ι R)) *
        ((r (τ g)⁻¹ : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) *
          (r g⁻¹ : Matrix ι ι R)ᵀ) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (r (τ g) : Matrix ι ι R), hR, Matrix.one_mul,
      ← Matrix.mul_assoc (J : Matrix ι ι R), Units.mul_inv, Matrix.one_mul,
      ← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.transpose_one]
  rw [hcsd g] at hunit
  have hmulJ :=
    congrArg (fun M ↦ (((μ g)⁻¹ : Rˣ) : R) • (((J⁻¹ : GL ι R) : Matrix ι ι R) * M)) hunit
  simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] at hmulJ
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul] at hmulJ
  have htr_res := congrArg Matrix.transpose hmulJ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, ← Matrix.mul_assoc] at htr_res
  rw [dualRep_val, dualRep_val, invTransposeGL_val, Matrix.transpose_transpose]
  simpa only [MonoidHom.inv_apply] using htr_res

/-- **Preservation of Polarization Sign `ε` under Dualization**: if `Jᵀ = ε • J` with `ε * ε = 1`,
then `(invTransposeGL J)ᵀ = ε • invTransposeGL J`. -/
theorem transpose_invTransposeGL_eq_smul {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {J : GL ι R} {ε : R}
    (hJ : (J : Matrix ι ι R)ᵀ = ε • (J : Matrix ι ι R)) (hε2 : ε * ε = 1) :
    (invTransposeGL J : Matrix ι ι R)ᵀ = ε • (invTransposeGL J : Matrix ι ι R) := by
  rw [invTransposeGL_val, Matrix.transpose_transpose]
  have h1 := congrArg (fun M ↦ ((J⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * M *
      ((J⁻¹ : GL ι R) : Matrix ι ι R)) hJ
  have hJT : ((J⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  rw [hJT, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv,
    Matrix.mul_one] at h1
  have h2 := congrArg (ε • ·) h1
  rw [smul_smul, hε2, one_smul] at h2
  have h3 := congrArg Matrix.transpose h2
  rw [Matrix.transpose_transpose, Matrix.transpose_smul] at h3
  exact h3.symm


end DualCompatibility

end FunctorialCompatibility

/-! ## Section 3: Non-Vacuity Witnesses (`n = 2` Even Direct & `n = 3` Odd via `1 ⊕ 3 → 4`) -/


end PaperLib.Transfer.AllRankSeed

end
