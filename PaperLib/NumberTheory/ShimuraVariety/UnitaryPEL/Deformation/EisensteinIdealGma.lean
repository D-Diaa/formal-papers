module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.ReduciblePseudodeform
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.ExtensionCohomologyParity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.LatticeExtensionSpan
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.RibetCongruenceDescent
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.RibetPlusSelmer

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FinCases

/-!
# Eisenstein-Ideal GMA Reducibility Bounds and Non-Split Lattice-Extension Cohomology

Canonical textbook Bellaïche--Chenevier and Skinner--Urban theory of the generalized matrix algebra
(GMA) reducibility-ideal upper bound `I_red ⊆ I`, mod-`I` off-diagonal `Ext¹` cohomology injection
into `H¹(G, N(χ₁ χ₂⁻¹))` (bridged directly to Mathlib's `groupCohomology.H1`), polarity and
conjugate-self-duality compatibility on Eisenstein extensions, and non-split lattice-extension
extraction controlled by an Eisenstein congruence modulus `ℓ^m` (Ribet 1976, Bellaïche--Chenevier
2009 Ch. 1--2 & 7--8, Skinner--Urban 2014), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **GMA Reducibility-Ideal Upper Bound `I_red ⊆ I` (Bellaïche--Chenevier Prop. 1.5.1)**:
   * `totalReducibilityIdeal_le_of_peirceGma_eisenstein`: for the Peirce GMA attached to a
     `2`-dimensional Cayley--Hamilton pseudorepresentation that is Eisenstein-reducible modulo `I`
     with lifted separated eigenvalues `μ₁, μ₂ ∈ R`, proves `mk I (T̄(e₀ x)) = χ₀(x)` and
     **`E.totalReducibilityIdeal ≤ I`**.
   * `exists_henselian_peirceGma_totalReducibilityIdeal_le`: over a Henselian local ring `(R, 𝔪)`
     of odd residue characteristic, builds the canonical Peirce GMA `E` and `ρ : GmaRepHom E G`
     with `E.totalReducibilityIdeal ≤ I`, `gmaTrace E (ρ.rho g) = T(g)`, and a separating element
     `g₀` whose off-diagonal entries vanish identically.
   * `gmaDiagCharMod` & `gmaTrace_mod_eq_sum_gmaDiagCharMod`: conversely, in ANY rank-`r` GMA `E`
     with `E.totalReducibilityIdeal ≤ I`, diagonal entries modulo `I` define `r` characters
     `G →* (R ⧸ I)ˣ` summing to `gmaTrace` modulo `I`.
2. **Mod-`I` Off-Diagonal 1-Cocycles, `Ext¹` Injectivity & `groupCohomology.H1` Bridge
   (Bellaïche--Chenevier Thm. 1.5.5)**:
   * `GmaOffDiagQuotient`, `gmaOffDiagCocycleMod`, `gmaOffDiagExtClassMod`, `pushforwardTwistedH1`,
     `gmaExtHomMap`: canonical `(R ⧸ I)`-module structure on `M_{ij} / J_{ij}(E, I)`, mod-`I`
     off-diagonal 1-cocycle and `TwistedH1` class, and the Bellaïche--Chenevier map
     `Hom_{R/I}(M_{ij} / J_{ij}(E, I), N) →ₗ[R/I] H¹(G, N(χ_i χ_j⁻¹))`.
   * `gmaExtHomMap_injective_of_separated_vanishing`: proves injectivity of `gmaExtHomMap` whenever
     a separating element `g₀` (`IsUnit (χ_i g₀ - χ_j g₀)`) has `(ρ g₀)_{ij} ∈ J_{ij}(E, I)` and
     `{(ρ g)_{ij}}` spans `M_{ij} / J_{ij}(E, I)`.
   * `twistedCharRep` & `twistedH1EquivGroupCohomologyH1`: canonical `S`-linear isomorphism
     `TwistedH1 S G N χ ≃ₗ[S] groupCohomology.H1 (Rep.of (twistedCharRep S G N χ))`.
   * `exists_nonzero_groupCohomologyH1_of_henselian_eisenstein_gma`: end-to-end extraction of a
     **nonzero** `Ext¹` class in Mathlib's `groupCohomology.H1` controlled by the Eisenstein
     congruence ideal `I` (in particular, annihilated by `ℓ^m` when `I = (ℓ^m)`).
3. **Polarity Compatibility & Non-Split Lattice-Extension Extraction**:
   * `ratioChar_comp_involution_of_polarized_swap`: proves both the conjugate-self-dual swap
     invariance `(ratioChar χ₀ χ₁).comp τ = ratioChar χ₀ χ₁` and the self-dual inversion law
     `ratioChar χ₀ χ₁ (τ g) = (ratioChar χ₀ χ₁ g)⁻¹`.
   * `eisenstein_polarized_gma_and_ribet_lattice_extraction`: combines complete-DVR Ribet
     non-split lattice extraction (`ExtensionCohomologyParity`) with polarized conjugate-self-dual
     pseudorepresentation compatibility.
   * `eisenstein_congruence_modulus_ribet_descent`: couples maximal-depth mod-`ϖ^m` off-diagonal
     and polarized congruence descent (`RibetCongruenceDescent`) to produce nonzero classes in
     `H¹(G, Hom(ρ̄₂, ρ̄₁))` and `H¹(G, ad⁺(ρ̄₀))`.

## Main definitions

* `gmaDiagCharMod`, `GmaOffDiagQuotient`, `gmaOffDiagCocycleMod`, `gmaOffDiagExtClassMod`,
  `pushforwardTwistedH1`, `gmaExtHomMap`, `twistedCharRep`, `twistedH1EquivGroupCohomologyH1`

## Main results

* `totalReducibilityIdeal_le_of_peirceGma_eisenstein`,
  `exists_henselian_peirceGma_totalReducibilityIdeal_le`,
  `gmaTrace_mod_eq_sum_gmaDiagCharMod`,
  `gmaExtHomMap_injective_of_separated_vanishing`,
  `exists_nonzero_groupCohomologyH1_of_henselian_eisenstein_gma`,
  `ratioChar_comp_involution_of_polarized_swap`,
  `eisenstein_polarized_gma_and_ribet_lattice_extraction`,
  `eisenstein_congruence_modulus_ribet_descent`

## References

* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/BF01403065, MR0419403.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), no. 1, 1--277, doi:10.1007/s00222-013-0448-1, MR3148103.
-/

public section

noncomputable section

namespace PaperLib.EisensteinIdealGma

universe u

open CategoryTheory IsLocalRing Matrix Module Submodule
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
open PaperLib.RibetLatticeExtension PaperLib.RibetCongruenceDescent
open PaperLib.NumberTheory.BellaicheChenevier PaperLib.ReduciblePseudodeform
open scoped BigOperators

/-! ### Section 1: GMA Reducibility-Ideal Upper Bound `I_red ⊆ I` & Diagonal Characters Mod `I` -/

section ReducibilityIdealBound

private lemma peirce_proj_trace_mod_eq_char {R G : Type*} [CommRing R] [Monoid G]
    {T : Pseudorep R (MonoidAlgebra R G)} {I : Ideal R}
    {χ : Fin 2 → (G →* (R ⧸ I)ˣ)} (hred : IsEisensteinReducibleMod T I χ)
    {g₀ : G} {μ₁ μ₂ : R} (u : Rˣ) (hu : (u : R) = μ₁ - μ₂)
    (hμ₁ : Ideal.Quotient.mk I μ₁ = ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I))
    (hμ₂ : Ideal.Quotient.mk I μ₂ = ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I))
    (x : MonoidAlgebra R G) :
    Ideal.Quotient.mk I
        (T.quotientPseudorep.trace
          (cayleyHamiltonProjLeft T (MonoidAlgebra.single g₀ 1) μ₂ u * T.kerQuotientMk x)) =
      unitCharAlgHom (χ 0) (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) x) := by
  have hbase : ∀ y : MonoidAlgebra R G,
      Ideal.Quotient.mk I (T.trace y) =
        unitCharAlgHom (χ 0) (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) y) +
        unitCharAlgHom (χ 1) (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) y) := fun y ↦ by
    have h1 := congrArg (fun P : Pseudorep (R ⧸ I) (MonoidAlgebra (R ⧸ I) G) ↦
      P.trace (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) y)) hred
    rw [T.baseChange_trace_mapRingHom] at h1
    change Ideal.Quotient.mk I (T.trace y) =
      (∑ i : Fin 2, (unitCharAlgHom (χ i)).toLinearMap)
        (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) y) at h1
    simpa [LinearMap.sum_apply, Fin.sum_univ_two] using h1
  change Ideal.Quotient.mk I
      (T.quotientPseudorep.trace
        ((((u⁻¹ : Rˣ) : R) • (T.kerQuotientMk (MonoidAlgebra.single g₀ 1) -
          algebraMap R T.KerQuotient μ₂)) * T.kerQuotientMk x)) = _
  rw [smul_mul_assoc, sub_mul, map_smul, map_sub, smul_eq_mul, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_smul, smul_eq_mul, ← map_mul T.kerQuotientMk,
    T.quotientPseudorep_trace_mk, T.quotientPseudorep_trace_mk,
    map_mul (Ideal.Quotient.mk I), map_sub (Ideal.Quotient.mk I), map_mul (Ideal.Quotient.mk I),
    hbase (MonoidAlgebra.single g₀ 1 * x), hbase x, map_mul (MonoidAlgebra.mapRingHom G _),
    map_mul (unitCharAlgHom (χ 0)), map_mul (unitCharAlgHom (χ 1))]
  have hs0 : MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) (MonoidAlgebra.single g₀ 1) =
      MonoidAlgebra.single g₀ (1 : R ⧸ I) := by
    rw [MonoidAlgebra.mapRingHom_single, map_one]
  rw [hs0, unitCharAlgHom_single_one, unitCharAlgHom_single_one, hμ₂]
  have huI : Ideal.Quotient.mk I ((u⁻¹ : Rˣ) : R) *
      (((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I) - ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I)) = 1 := by
    rw [← hμ₁, ← hμ₂, ← map_sub, ← hu, ← map_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, map_one]
  set a0 := ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I)
  set a1 := ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I)
  set c0 := unitCharAlgHom (χ 0) (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) x)
  set c1 := unitCharAlgHom (χ 1) (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) x)
  calc Ideal.Quotient.mk I ((u⁻¹ : Rˣ) : R) * (a0 * c0 + a1 * c1 - a1 * (c0 + c1))
      = (Ideal.Quotient.mk I ((u⁻¹ : Rˣ) : R) * (a0 - a1)) * c0 := by ring
    _ = 1 * c0 := by rw [huI]
    _ = c0 := one_mul c0

/-- **Bellaïche--Chenevier Reducibility-Ideal Upper Bound (`I_red ⊆ I`)** (Astérisque 324,
Prop. 1.5.1): if `(T, detMap)` is a `2`-dimensional Cayley--Hamilton pseudorepresentation on
`MonoidAlgebra R G` which is Eisenstein-reducible modulo `I` with characters `χ`, and `g₀ ∈ G`
admits lifted eigenvalues `μ₁, μ₂ ∈ R` (`u = μ₁ - μ₂ ∈ Rˣ`, `mk I μ₁ = χ 0 g₀`,
`mk I μ₂ = χ 1 g₀`), then the canonical Peirce GMA `E = peirceGma` on `T.KerQuotient` satisfies
**`E.totalReducibilityIdeal ≤ I`**. -/
theorem totalReducibilityIdeal_le_of_peirceGma_eisenstein {R G : Type*} [CommRing R] [Monoid G]
    {T : Pseudorep R (MonoidAlgebra R G)} {detMap : MonoidAlgebra R G → R}
    (hCH : IsDimTwoCayleyHamilton T detMap) {I : Ideal R}
    {χ : Fin 2 → (G →* (R ⧸ I)ˣ)} (hred : IsEisensteinReducibleMod T I χ)
    {g₀ : G} {μ₁ μ₂ : R} (u : Rˣ) (hu : (u : R) = μ₁ - μ₂)
    (htr_g₀ : T.trace (MonoidAlgebra.single g₀ 1) = μ₁ + μ₂)
    (hdet_g₀ : detMap (MonoidAlgebra.single g₀ 1) = μ₁ * μ₂)
    (hμ₁ : Ideal.Quotient.mk I μ₁ = ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I))
    (hμ₂ : Ideal.Quotient.mk I μ₂ = ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I)) :
    let e : Fin 2 → T.KerQuotient :=
      ![cayleyHamiltonProjLeft T (MonoidAlgebra.single g₀ 1) μ₂ u,
        cayleyHamiltonProjRight T (MonoidAlgebra.single g₀ 1) μ₁ u]
    have hidem : ∀ i : Fin 2, IsIdempotentElem (e i) := fun i ↦ by
      have h := hCH.complete_orthogonal_idempotents (MonoidAlgebra.single g₀ 1) htr_g₀ hdet_g₀ u hu
      fin_cases i
      · exact h.1
      · exact h.2.1
    have htr : ∀ i : Fin 2, T.quotientPseudorep.trace (e i) = 1 := fun i ↦ by
      have h := hCH.complete_orthogonal_idempotents (MonoidAlgebra.single g₀ 1) htr_g₀ hdet_g₀ u hu
      fin_cases i
      · exact h.2.2.2.2.2.1
      · exact h.2.2.2.2.2.2
    (peirceGma hCH e hidem htr).totalReducibilityIdeal ≤ I := by
  intro e hidem htr
  have hcomp := hCH.complete_orthogonal_idempotents (MonoidAlgebra.single g₀ 1) htr_g₀ hdet_g₀ u hu
  dsimp only at hcomp
  rcases hcomp with ⟨_, _, hsum, _, _, _, _⟩
  let E := peirceGma hCH e hidem htr
  have hpair01 : E.pairIdeal 0 1 ≤ I := by
    change Ideal.span (Set.range fun p : peirceCorner T e 0 1 × peirceCorner T e 1 0 ↦
        E.diagEquiv 0 (E.mulMap 0 1 0 p.1 p.2)) ≤ I
    rw [Ideal.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change E.diagEquiv 0 (E.mulMap 0 1 0 a b) ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk I (T.quotientPseudorep.trace (a.1 * b.1)) = 0
    obtain ⟨x, hx⟩ := T.kerQuotientMk_surjective a.1
    obtain ⟨y, hy⟩ := T.kerQuotientMk_surjective b.1
    have ha_eq : a.1 = e 0 * T.kerQuotientMk x * e 1 := by
      have h2 := a.2
      change e 0 * a.1 * e 1 = a.1 at h2
      rw [← h2, hx]
    have hb_eq : b.1 = e 1 * T.kerQuotientMk y * e 0 := by
      have h2 := b.2
      change e 1 * b.1 * e 0 = b.1 at h2
      rw [← h2, hy]
    have h1sub : e 1 = 1 - e 0 := eq_sub_of_add_eq' hsum
    have hprod : a.1 * b.1 =
        (e 0 * T.kerQuotientMk (x * y) * e 0) -
          (e 0 * T.kerQuotientMk x * e 0) * (e 0 * T.kerQuotientMk y * e 0) := by
      have he1_idem : e 1 * e 1 = e 1 := (hidem 1).eq
      rw [ha_eq, hb_eq, map_mul T.kerQuotientMk]
      calc (e 0 * T.kerQuotientMk x * e 1) * (e 1 * T.kerQuotientMk y * e 0)
          = e 0 * T.kerQuotientMk x * (e 1 * e 1) * T.kerQuotientMk y * e 0 := by
            simp only [mul_assoc]
        _ = e 0 * T.kerQuotientMk x * (1 - e 0) * T.kerQuotientMk y * e 0 := by
            rw [he1_idem, h1sub]
        _ = e 0 * T.kerQuotientMk x * T.kerQuotientMk y * e 0 -
              e 0 * T.kerQuotientMk x * e 0 * T.kerQuotientMk y * e 0 := by
            rw [mul_sub, mul_one, sub_mul, sub_mul]
        _ = (e 0 * (T.kerQuotientMk x * T.kerQuotientMk y) * e 0) -
              (e 0 * T.kerQuotientMk x * e 0) * (e 0 * T.kerQuotientMk y * e 0) := by
            have hmid : (e 0 * T.kerQuotientMk x * e 0) * (e 0 * T.kerQuotientMk y * e 0) =
                e 0 * T.kerQuotientMk x * e 0 * T.kerQuotientMk y * e 0 := by
              calc _ = e 0 * T.kerQuotientMk x * (e 0 * e 0) * T.kerQuotientMk y * e 0 := by
                    simp only [mul_assoc]
                _ = _ := by rw [(hidem 0).eq]
            rw [hmid]; simp only [mul_assoc]
    have hcyc : ∀ z : MonoidAlgebra R G,
        T.quotientPseudorep.trace (e 0 * T.kerQuotientMk z * e 0) =
          T.quotientPseudorep.trace (e 0 * T.kerQuotientMk z) := fun z ↦ by
      calc T.quotientPseudorep.trace (e 0 * T.kerQuotientMk z * e 0)
          = T.quotientPseudorep.trace (e 0 * (e 0 * T.kerQuotientMk z)) :=
            T.quotientPseudorep.trace_mul_comm _ _
        _ = T.quotientPseudorep.trace ((e 0 * e 0) * T.kerQuotientMk z) := by rw [mul_assoc]
        _ = T.quotientPseudorep.trace (e 0 * T.kerQuotientMk z) := by rw [(hidem 0).eq]
    have hdiag_mul : T.quotientPseudorep.trace
          ((e 0 * T.kerQuotientMk x * e 0) * (e 0 * T.kerQuotientMk y * e 0)) =
        T.quotientPseudorep.trace (e 0 * T.kerQuotientMk x * e 0) *
          T.quotientPseudorep.trace (e 0 * T.kerQuotientMk y * e 0) := by
      let ax : peirceCorner T e 0 0 := ⟨e 0 * T.kerQuotientMk x * e 0, by
        change e 0 * (e 0 * T.kerQuotientMk x * e 0) * e 0 = _
        calc _ = (e 0 * e 0) * T.kerQuotientMk x * (e 0 * e 0) := by simp only [mul_assoc]
          _ = _ := by rw [(hidem 0).eq]⟩
      let ay : peirceCorner T e 0 0 := ⟨e 0 * T.kerQuotientMk y * e 0, by
        change e 0 * (e 0 * T.kerQuotientMk y * e 0) * e 0 = _
        calc _ = (e 0 * e 0) * T.kerQuotientMk y * (e 0 * e 0) := by simp only [mul_assoc]
          _ = _ := by rw [(hidem 0).eq]⟩
      exact E.diagEquiv_mul 0 ax ay
    rw [hprod, map_sub, hdiag_mul, hcyc (x * y), hcyc x, hcyc y,
      map_sub (Ideal.Quotient.mk I), map_mul (Ideal.Quotient.mk I)]
    have hx0 : Ideal.Quotient.mk I (T.quotientPseudorep.trace (e 0 * T.kerQuotientMk x)) =
        unitCharAlgHom (χ 0) (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) x) :=
      peirce_proj_trace_mod_eq_char hred u hu hμ₁ hμ₂ x
    have hy0 : Ideal.Quotient.mk I (T.quotientPseudorep.trace (e 0 * T.kerQuotientMk y)) =
        unitCharAlgHom (χ 0) (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) y) :=
      peirce_proj_trace_mod_eq_char hred u hu hμ₁ hμ₂ y
    have hxy0 : Ideal.Quotient.mk I (T.quotientPseudorep.trace (e 0 * T.kerQuotientMk (x * y))) =
        unitCharAlgHom (χ 0) (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) (x * y)) :=
      peirce_proj_trace_mod_eq_char hred u hu hμ₁ hμ₂ (x * y)
    rw [hxy0, hx0, hy0, map_mul (MonoidAlgebra.mapRingHom G _), map_mul (unitCharAlgHom (χ 0)),
      sub_self]
  change (⨆ (i : Fin 2) (j : Fin 2) (_ : i ≠ j), E.pairIdeal i j) ≤ I
  refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact (hij rfl).elim
  · exact hpair01
  · rw [E.pairIdeal_symm]
    exact hpair01
  · exact (hij rfl).elim

/-- **Henselian Existence of Canonical Peirce GMA with `I_red ⊆ I` and Separating Element**:
over a Henselian local ring `(R, 𝔪)` of odd residue characteristic, every `2`-dimensional
Cayley--Hamilton pseudodeformation `(T, detMap)` that is Eisenstein-reducible modulo `I ≤ 𝔪` with
residually multiplicity-free characters admits complete orthogonal trace-`1` idempotents
`e : Fin 2 → T.KerQuotient` such that the canonical Peirce GMA `E = peirceGma` and representation
`ρ = peirceGmaRep` satisfy:
* **`E.totalReducibilityIdeal ≤ I`**,
* `gmaTrace E (ρ.rho g) = T.trace (MonoidAlgebra.single g 1)` for all `g : G`, and
* there exists a separating element `g₀ : G` with `IsUnit ((χ 0 g₀ : R ⧸ I) - (χ 1 g₀ : R ⧸ I))`
  and vanishing off-diagonal entries `(ρ.rho g₀).entry 0 1 = 0` and `(ρ.rho g₀).entry 1 0 = 0`. -/
theorem exists_henselian_peirceGma_totalReducibilityIdeal_le {R G : Type*}
    [CommRing R] [HenselianLocalRing R] [Group G]
    {T : Pseudorep R (MonoidAlgebra R G)} {detMap : MonoidAlgebra R G → R}
    (hCH : IsDimTwoCayleyHamilton T detMap)
    {I : Ideal R} (hI : I ≤ maximalIdeal R) (h2 : IsUnit (residue R 2))
    {χ : Fin 2 → (G →* (R ⧸ I)ˣ)} (hred : IsEisensteinReducibleMod T I χ)
    (hMF : IsResiduallyMultiplicityFree
      (fun i ↦ (Units.map (Ideal.Quotient.factor hI).toMonoidHom).comp (χ i))) :
    ∃ (e : Fin 2 → T.KerQuotient)
      (hidem : ∀ i : Fin 2, IsIdempotentElem (e i))
      (hsum : e 0 + e 1 = 1)
      (horth : ∀ i j : Fin 2, i ≠ j → e i * e j = 0)
      (htr : ∀ i : Fin 2, T.quotientPseudorep.trace (e i) = 1)
      (g₀ : G),
      (peirceGma hCH e hidem htr).totalReducibilityIdeal ≤ I ∧
      (∀ g : G,
        gmaTrace (peirceGma hCH e hidem htr)
          ((peirceGmaRep hCH e hidem hsum horth htr).rho g) =
          T.trace (MonoidAlgebra.single g 1)) ∧
      IsUnit (((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I) - ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I)) ∧
      ((peirceGmaRep hCH e hidem hsum horth htr).rho g₀).entry 0 1 = 0 ∧
      ((peirceGmaRep hCH e hidem hsum horth htr).rho g₀).entry 1 0 = 0 ∧
      Ideal.Quotient.mk I ((peirceGma hCH e hidem htr).diagEquiv 0
        (((peirceGmaRep hCH e hidem hsum horth htr).rho g₀).entry 0 0)) =
        ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I) ∧
      Ideal.Quotient.mk I ((peirceGma hCH e hidem htr).diagEquiv 1
        (((peirceGmaRep hCH e hidem hsum horth htr).rho g₀).entry 1 1)) =
        ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I) := by
  obtain ⟨g₀, μ₁, μ₂, u, hu, htr_g₀, hdet_g₀, hμ₁, hμ₂,
    he0, he1, hsum, hm01, hm10, htr0, htr1, _, _⟩ :=
    exists_henselian_orthogonal_idempotents_of_eisenstein_dimTwo hCH hI h2 hred hMF
  let e : Fin 2 → T.KerQuotient :=
    ![cayleyHamiltonProjLeft T (MonoidAlgebra.single g₀ 1) μ₂ u,
      cayleyHamiltonProjRight T (MonoidAlgebra.single g₀ 1) μ₁ u]
  have hidem : ∀ i : Fin 2, IsIdempotentElem (e i) := fun i ↦ by
    fin_cases i
    · exact he0
    · exact he1
  have horth : ∀ i j : Fin 2, i ≠ j → e i * e j = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hm01
    · exact hm10
    · exact (hij rfl).elim
  have htr : ∀ i : Fin 2, T.quotientPseudorep.trace (e i) = 1 := fun i ↦ by
    fin_cases i
    · exact htr0
    · exact htr1
  have hred_le := totalReducibilityIdeal_le_of_peirceGma_eisenstein
    hCH hred u hu htr_g₀ hdet_g₀ hμ₁ hμ₂
  have hcomm0 : e 0 * T.kerQuotientMk (MonoidAlgebra.single g₀ 1) =
      T.kerQuotientMk (MonoidAlgebra.single g₀ 1) * e 0 := by
    change (((u⁻¹ : Rˣ) : R) • (T.kerQuotientMk (MonoidAlgebra.single g₀ 1) -
          algebraMap R T.KerQuotient μ₂)) * T.kerQuotientMk (MonoidAlgebra.single g₀ 1) =
        T.kerQuotientMk (MonoidAlgebra.single g₀ 1) *
          (((u⁻¹ : Rˣ) : R) • (T.kerQuotientMk (MonoidAlgebra.single g₀ 1) -
            algebraMap R T.KerQuotient μ₂))
    rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, Algebra.commutes]
  have hcomm1 : e 1 * T.kerQuotientMk (MonoidAlgebra.single g₀ 1) =
      T.kerQuotientMk (MonoidAlgebra.single g₀ 1) * e 1 := by
    have h1sub : e 1 = 1 - e 0 := eq_sub_of_add_eq' hsum
    rw [h1sub, sub_mul, mul_sub, one_mul, mul_one, hcomm0]
  have hunit_I : IsUnit (((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I) - ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I)) := by
    rw [← hμ₁, ← hμ₂, ← map_sub, ← hu]
    exact u.isUnit.map (Ideal.Quotient.mk I)
  have hdiag0 : Ideal.Quotient.mk I ((peirceGma hCH e hidem htr).diagEquiv 0
      (((peirceGmaRep hCH e hidem hsum horth htr).rho g₀).entry 0 0)) =
      ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I) := by
    change Ideal.Quotient.mk I
        (T.quotientPseudorep.trace (e 0 * T.kerQuotientMk (MonoidAlgebra.single g₀ 1) * e 0)) = _
    have hcyc : T.quotientPseudorep.trace
          (e 0 * T.kerQuotientMk (MonoidAlgebra.single g₀ 1) * e 0) =
        T.quotientPseudorep.trace (e 0 * T.kerQuotientMk (MonoidAlgebra.single g₀ 1)) := by
      rw [hcomm0, mul_assoc, (hidem 0).eq, ← hcomm0]
    rw [hcyc]
    have hp := peirce_proj_trace_mod_eq_char hred u hu hμ₁ hμ₂ (MonoidAlgebra.single g₀ 1)
    rw [MonoidAlgebra.mapRingHom_single, map_one, unitCharAlgHom_single_one] at hp
    exact hp
  have hdiag1 : Ideal.Quotient.mk I ((peirceGma hCH e hidem htr).diagEquiv 1
      (((peirceGmaRep hCH e hidem hsum horth htr).rho g₀).entry 1 1)) =
      ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I) := by
    have htot := gmaTrace_peirceGmaRep hCH e hidem hsum horth htr g₀
    change (∑ i : Fin 2, (peirceGma hCH e hidem htr).diagEquiv i
        (((peirceGmaRep hCH e hidem hsum horth htr).rho g₀).entry i i)) = _ at htot
    rw [Fin.sum_univ_two] at htot
    have hmap := congrArg (Ideal.Quotient.mk I) htot
    rw [map_add, hdiag0, htr_g₀, map_add, hμ₁, hμ₂] at hmap
    exact add_left_cancel hmap
  refine ⟨e, hidem, hsum, horth, htr, g₀, hred_le,
    fun g ↦ gmaTrace_peirceGmaRep hCH e hidem hsum horth htr g,
    hunit_I, ?_, ?_, hdiag0, hdiag1⟩
  · apply Subtype.ext
    change e 0 * T.kerQuotientMk (MonoidAlgebra.single g₀ 1) * e 1 = 0
    rw [hcomm0, mul_assoc, horth 0 1 (by decide), mul_zero]
  · apply Subtype.ext
    change e 1 * T.kerQuotientMk (MonoidAlgebra.single g₀ 1) * e 0 = 0
    rw [hcomm1, mul_assoc, horth 1 0 (by decide), mul_zero]

private lemma diagEquiv_mul_mod_eq_of_red_le {R G : Type*} [CommRing R] [Group G] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) {I : Ideal R}
    (hI : E.totalReducibilityIdeal ≤ I) (i : Fin r) (g h : G) :
    Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho (g * h)).entry i i)) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)) *
        Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho h).entry i i)) := by
  rw [ρ.rho_mul]
  change Ideal.Quotient.mk I (E.diagEquiv i
      (∑ k : Fin r, E.mulMap i k i ((ρ.rho g).entry i k) ((ρ.rho h).entry k i))) = _
  rw [map_sum, map_sum, Finset.sum_eq_single i]
  · rw [E.diagEquiv_mul, map_mul]
  · intro k _ hki
    rw [Ideal.Quotient.eq_zero_iff_mem]
    apply hI
    have hpair : E.pairIdeal i k ≤ E.totalReducibilityIdeal :=
      le_iSup_of_le i (le_iSup_of_le k (le_iSup_of_le hki.symm le_rfl))
    exact hpair (E.mul_mem_pairIdeal i k _ _)
  · intro hmem
    exact (hmem (Finset.mem_univ i)).elim

/-- **Diagonal Characters Modulo an Ideal `I ≥ I_red`**: in ANY rank-`r` GMA `E` with
`E.totalReducibilityIdeal ≤ I`, the `i`-th diagonal entry modulo `I` of `ρ : GmaRepHom E G`
defines a multiplicative character `G →* (R ⧸ I)ˣ`. -/
@[expose]
def gmaDiagCharMod {R G : Type*} [CommRing R] [Group G] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) {I : Ideal R}
    (hI : E.totalReducibilityIdeal ≤ I) (i : Fin r) : G →* (R ⧸ I)ˣ where
  toFun g :=
    { val := Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i))
      inv := Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g⁻¹).entry i i))
      val_inv := by
        rw [← diagEquiv_mul_mod_eq_of_red_le ρ hI i g g⁻¹, mul_inv_cancel, ρ.rho_one]
        have h1 : (gmaOne E).entry i i = E.diagUnit i := by
          change (if h : i = i then h ▸ E.diagUnit i else 0) = E.diagUnit i
          simp
        rw [h1, E.diagEquiv_diagUnit i, map_one]
      inv_val := by
        rw [← diagEquiv_mul_mod_eq_of_red_le ρ hI i g⁻¹ g, inv_mul_cancel, ρ.rho_one]
        have h1 : (gmaOne E).entry i i = E.diagUnit i := by
          change (if h : i = i then h ▸ E.diagUnit i else 0) = E.diagUnit i
          simp
        rw [h1, E.diagEquiv_diagUnit i, map_one] }
  map_one' := by
    apply Units.ext
    change Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho 1).entry i i)) = 1
    rw [ρ.rho_one]
    have h1 : (gmaOne E).entry i i = E.diagUnit i := by
      change (if h : i = i then h ▸ E.diagUnit i else 0) = E.diagUnit i
      simp
    rw [h1, E.diagEquiv_diagUnit i, map_one]
  map_mul' g h := by
    apply Units.ext
    exact diagEquiv_mul_mod_eq_of_red_le ρ hI i g h

/-- **Converse to `I_red ≤ I` (Rank-`r` Trace Reducibility Modulo `I`)**: whenever
`E.totalReducibilityIdeal ≤ I`, the GMA trace modulo `I` equals the sum of the `r` diagonal
characters `gmaDiagCharMod ρ hI i`. -/
theorem gmaTrace_mod_eq_sum_gmaDiagCharMod {R G : Type*} [CommRing R] [Group G] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) {I : Ideal R}
    (hI : E.totalReducibilityIdeal ≤ I) (g : G) :
    Ideal.Quotient.mk I (gmaTrace E (ρ.rho g)) =
      ∑ i : Fin r, ((gmaDiagCharMod ρ hI i g : (R ⧸ I)ˣ) : R ⧸ I) := by
  change Ideal.Quotient.mk I (∑ i : Fin r, E.diagEquiv i ((ρ.rho g).entry i i)) = _
  rw [map_sum]
  rfl

end ReducibilityIdealBound

/-! ### Section 2: Mod-`I` Off-Diagonal 1-Cocycles, `Ext¹` Injectivity & `groupCohomology.H1` -/

section OffDiagExtInjection

/-- Wrapper around the quotient `M i j ⧸ E.offDiagPathSubmodule I i j` carrying its canonical
`(R ⧸ I)`-module structure without introducing orphan global instances on `Submodule.Quotient`. -/
@[ext]
structure GmaOffDiagQuotient {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r) where
  /-- Underlying element of `M i j ⧸ E.offDiagPathSubmodule I i j`. -/
  toQuot : M i j ⧸ E.offDiagPathSubmodule I i j

section GmaOffDiagQuotientInstances

variable {R : Type*} [CommRing R] {r : ℕ}
variable {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
variable (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r)

instance : AddCommGroup (GmaOffDiagQuotient E I i j) where
  add x y := ⟨x.toQuot + y.toQuot⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toQuot⟩
  sub x y := ⟨x.toQuot - y.toQuot⟩
  nsmul n x := ⟨n • x.toQuot⟩
  zsmul n x := ⟨n • x.toQuot⟩
  add_assoc x y z := GmaOffDiagQuotient.ext (add_assoc x.toQuot y.toQuot z.toQuot)
  zero_add x := GmaOffDiagQuotient.ext (zero_add x.toQuot)
  add_zero x := GmaOffDiagQuotient.ext (add_zero x.toQuot)
  nsmul_zero x := GmaOffDiagQuotient.ext (zero_nsmul x.toQuot)
  nsmul_succ n x := GmaOffDiagQuotient.ext (succ_nsmul x.toQuot n)
  zsmul_zero' x := GmaOffDiagQuotient.ext (zero_zsmul x.toQuot)
  zsmul_succ' n x := GmaOffDiagQuotient.ext (by
    change ((n.succ : ℕ) : ℤ) • x.toQuot = ((n : ℕ) : ℤ) • x.toQuot + x.toQuot
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := GmaOffDiagQuotient.ext (by
    change Int.negSucc n • x.toQuot = -(((n + 1 : ℕ) : ℤ) • x.toQuot)
    rw [negSucc_zsmul, natCast_zsmul])
  sub_eq_add_neg x y := GmaOffDiagQuotient.ext (sub_eq_add_neg x.toQuot y.toQuot)
  neg_add_cancel x := GmaOffDiagQuotient.ext (neg_add_cancel x.toQuot)
  add_comm x y := GmaOffDiagQuotient.ext (add_comm x.toQuot y.toQuot)

private lemma ideal_smul_eq_zero_offDiagQuot (a : R) (ha : a ∈ I)
    (q : M i j ⧸ E.offDiagPathSubmodule I i j) : a • q = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_left (Submodule.smul_mem_smul ha Submodule.mem_top)

instance : Module (R ⧸ I) (GmaOffDiagQuotient E I i j) where
  smul c x :=
    ⟨Quotient.liftOn' c (fun r ↦ r • x.toQuot) fun r₁ r₂ h ↦ by
      have hmem : r₁ - r₂ ∈ I := Ideal.Quotient.eq.mp (Quotient.sound h)
      have hsub : (r₁ - r₂) • x.toQuot = 0 :=
        ideal_smul_eq_zero_offDiagQuot E I i j _ hmem x.toQuot
      rw [sub_smul, sub_eq_zero] at hsub
      exact hsub⟩
  one_smul x := GmaOffDiagQuotient.ext (one_smul R x.toQuot)
  mul_smul c₁ c₂ x := by
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
    exact GmaOffDiagQuotient.ext (mul_smul r₁ r₂ x.toQuot)
  smul_zero c := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact GmaOffDiagQuotient.ext (smul_zero r)
  smul_add c x y := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact GmaOffDiagQuotient.ext (smul_add r x.toQuot y.toQuot)
  add_smul c₁ c₂ x := by
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
    exact GmaOffDiagQuotient.ext (add_smul r₁ r₂ x.toQuot)
  zero_smul x := GmaOffDiagQuotient.ext (zero_smul R x.toQuot)

end GmaOffDiagQuotientInstances

private lemma gmaOffDiagQuot_smul_mk {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r) (c : R) (m : M i j) :
    Ideal.Quotient.mk I c •
        (⟨(E.offDiagPathSubmodule I i j).mkQ m⟩ : GmaOffDiagQuotient E I i j) =
      ⟨(E.offDiagPathSubmodule I i j).mkQ (c • m)⟩ := by
  apply GmaOffDiagQuotient.ext
  change c • (E.offDiagPathSubmodule I i j).mkQ m = (E.offDiagPathSubmodule I i j).mkQ (c • m)
  exact (map_smul _ c m).symm

private lemma mem_offDiagPathSubmodule_of_mulMap {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (I : Ideal R) {i j k : Fin r} (hki : k ≠ i) (hkj : k ≠ j)
    (a : M i k) (b : M k j) :
    E.mulMap i k j a b ∈ E.offDiagPathSubmodule I i j := by
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hki
    (Submodule.mem_iSup_of_mem hkj ?_))
  exact Submodule.subset_span ⟨(a, b), rfl⟩

private lemma gmaMul_entry_offDiag_mod {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (I : Ideal R) {i j : Fin r} (hij : i ≠ j)
    (x y : GmaElem E) :
    (⟨(E.offDiagPathSubmodule I i j).mkQ ((gmaMul E x y).entry i j)⟩ :
        GmaOffDiagQuotient E I i j) =
      Ideal.Quotient.mk I (E.diagEquiv i (x.entry i i)) •
          ⟨(E.offDiagPathSubmodule I i j).mkQ (y.entry i j)⟩ +
        Ideal.Quotient.mk I (E.diagEquiv j (y.entry j j)) •
          ⟨(E.offDiagPathSubmodule I i j).mkQ (x.entry i j)⟩ := by
  rw [gmaOffDiagQuot_smul_mk, gmaOffDiagQuot_smul_mk]
  apply GmaOffDiagQuotient.ext
  change (E.offDiagPathSubmodule I i j).mkQ
      (∑ k : Fin r, E.mulMap i k j (x.entry i k) (y.entry k j)) =
    (E.offDiagPathSubmodule I i j).mkQ (E.diagEquiv i (x.entry i i) • y.entry i j) +
      (E.offDiagPathSubmodule I i j).mkQ (E.diagEquiv j (y.entry j j) • x.entry i j)
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      (E.offDiagPathSubmodule I i j).mkQ (E.mulMap i k j (x.entry i k) (y.entry k j)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      (mem_offDiagPathSubmodule_of_mulMap E I
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk) _ _)
  rw [hrest, add_zero]
  have hi_term : E.mulMap i i j (x.entry i i) (y.entry i j) =
      E.diagEquiv i (x.entry i i) • y.entry i j := by
    have h1 := E.mul_diag_left i j (E.diagEquiv i (x.entry i i)) (y.entry i j)
    rwa [LinearEquiv.symm_apply_apply] at h1
  have hj_term : E.mulMap i j j (x.entry i j) (y.entry j j) =
      E.diagEquiv j (y.entry j j) • x.entry i j := by
    have h2 := E.mul_diag_right i j (x.entry i j) (E.diagEquiv j (y.entry j j))
    rwa [LinearEquiv.symm_apply_apply] at h2
  rw [hi_term, hj_term]

/-- **Bellaïche--Chenevier Mod-`I` Off-Diagonal 1-Cocycle** (Astérisque 324, Thm. 1.5.5): for any
rank-`r` GMA `E` and ideal `I ≥ E.totalReducibilityIdeal`, the normalized `(i, j)`-entry
`g ↦ (χ_j g)⁻¹ • mkQ ((ρ g)_{ij})` defines an inhomogeneous 1-cocycle in
`TwistedCocycle (R ⧸ I) G (GmaOffDiagQuotient E I i j) (ratioChar χ_i χ_j)`. -/
@[expose]
def gmaOffDiagCocycleMod {R G : Type*} [CommRing R] [Group G] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) {I : Ideal R}
    (hI : E.totalReducibilityIdeal ≤ I) {i j : Fin r} (hij : i ≠ j) :
    TwistedCocycle (R ⧸ I) G (GmaOffDiagQuotient E I i j)
      (ratioChar (gmaDiagCharMod ρ hI i) (gmaDiagCharMod ρ hI j)) :=
  ⟨fun g ↦ (((gmaDiagCharMod ρ hI j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) •
      ⟨(E.offDiagPathSubmodule I i j).mkQ ((ρ.rho g).entry i j)⟩, fun g h ↦ by
    dsimp only
    rw [ρ.rho_mul, gmaMul_entry_offDiag_mod E I hij, smul_add, map_mul, mul_inv, Units.val_mul]
    congr 1
    · rw [smul_smul, smul_smul, ratioChar_apply, Units.val_mul]
      congr 1
      change (((gmaDiagCharMod ρ hI j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) *
          (((gmaDiagCharMod ρ hI j h)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) *
          ((gmaDiagCharMod ρ hI i g : (R ⧸ I)ˣ) : R ⧸ I) =
        ((gmaDiagCharMod ρ hI i g : (R ⧸ I)ˣ) : R ⧸ I) *
          (((gmaDiagCharMod ρ hI j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) *
          (((gmaDiagCharMod ρ hI j h)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I)
      ring
    · rw [smul_smul, mul_assoc]
      have hinv : (((gmaDiagCharMod ρ hI j h)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) *
          Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho h).entry j j)) = 1 := by
        change (((gmaDiagCharMod ρ hI j h)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) *
          ((gmaDiagCharMod ρ hI j h : (R ⧸ I)ˣ) : R ⧸ I) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hinv, mul_one]⟩

/-- Canonical mod-`I` off-diagonal cohomology class in `TwistedH1`. -/
@[expose]
def gmaOffDiagExtClassMod {R G : Type*} [CommRing R] [Group G] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) {I : Ideal R}
    (hI : E.totalReducibilityIdeal ≤ I) {i j : Fin r} (hij : i ≠ j) :
    TwistedH1 (R ⧸ I) G (GmaOffDiagQuotient E I i j)
      (ratioChar (gmaDiagCharMod ρ hI i) (gmaDiagCharMod ρ hI j)) :=
  mkTwistedH1 (S := R ⧸ I) (N := GmaOffDiagQuotient E I i j)
    (ratioChar (gmaDiagCharMod ρ hI i) (gmaDiagCharMod ρ hI j))
    (gmaOffDiagCocycleMod ρ hI hij)

/-- Functorial pushforward on `TwistedH1` along an `S`-linear map `f : N₁ →ₗ[S] N₂`. -/
@[expose]
def pushforwardTwistedH1 {S G N₁ N₂ : Type*} [CommRing S] [Group G]
    [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂]
    (χ : G →* Sˣ) (f : N₁ →ₗ[S] N₂) :
    TwistedH1 S G N₁ χ →ₗ[S] TwistedH1 S G N₂ χ :=
  Submodule.mapQ (TwistedCoboundary S G N₁ χ) (TwistedCoboundary S G N₂ χ)
    { toFun := fun c ↦
        ⟨fun g ↦ f (c.1 g), fun g h ↦ by
          dsimp only
          rw [c.2 g h, map_add, map_smul]⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun g ↦ map_add f _ _)
      map_smul' := fun s _ ↦ Subtype.ext (funext fun g ↦ map_smul f s _) }
    (by
      rintro _ ⟨n, rfl⟩
      refine ⟨f n, Subtype.ext (funext fun g ↦ ?_)⟩
      change (((χ g : Sˣ) : S) - 1) • f n = f ((((χ g : Sˣ) : S) - 1) • n)
      exact (map_smul f _ n).symm)

/-- **Bellaïche--Chenevier Extension Homomorphism** (Astérisque 324, Thm. 1.5.5): maps every
`(R ⧸ I)`-linear functional `f : GmaOffDiagQuotient E I i j →ₗ[R ⧸ I] N` to the pushforward
cohomology class `f_* (gmaOffDiagExtClassMod ρ hI hij) ∈ TwistedH1 (R ⧸ I) G N (χ_i χ_j⁻¹)`. -/
@[expose]
def gmaExtHomMap {R G N : Type*} [CommRing R] [Group G] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) {I : Ideal R}
    (hI : E.totalReducibilityIdeal ≤ I) {i j : Fin r} (hij : i ≠ j)
    [AddCommGroup N] [Module (R ⧸ I) N] :
    (GmaOffDiagQuotient E I i j →ₗ[R ⧸ I] N) →ₗ[R ⧸ I]
      TwistedH1 (R ⧸ I) G N (ratioChar (gmaDiagCharMod ρ hI i) (gmaDiagCharMod ρ hI j)) where
  toFun f := pushforwardTwistedH1 _ f (gmaOffDiagExtClassMod ρ hI hij)
  map_add' f₁ f₂ := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    congr 1
  map_smul' s f := by
    change Submodule.Quotient.mk _ = s • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    congr 1

/-- **Injectivity of `gmaExtHomMap`** (Bellaïche--Chenevier Thm. 1.5.5(ii)): if a separating
element `g₀ ∈ G` satisfies `IsUnit ((χ_i g₀ : R ⧸ I) - (χ_j g₀ : R ⧸ I))` and
`(ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j`, and the images of `(ρ.rho g).entry i j`
generate `GmaOffDiagQuotient E I i j` (specifically, any functional vanishing on all
`(ρ.rho g).entry i j` is `0`), then `gmaExtHomMap ρ hI hij` is **injective**. -/
theorem gmaExtHomMap_injective_of_separated_vanishing {R G N : Type*} [CommRing R] [Group G]
    {r : ℕ} {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) {I : Ideal R}
    (hI : E.totalReducibilityIdeal ≤ I) {i j : Fin r} (hij : i ≠ j)
    [AddCommGroup N] [Module (R ⧸ I) N]
    (g₀ : G)
    (hsep : IsUnit (((gmaDiagCharMod ρ hI i g₀ : (R ⧸ I)ˣ) : R ⧸ I) -
      ((gmaDiagCharMod ρ hI j g₀ : (R ⧸ I)ˣ) : R ⧸ I)))
    (hvan : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (hgen : ∀ f : GmaOffDiagQuotient E I i j →ₗ[R ⧸ I] N,
      (∀ g : G, f ⟨(E.offDiagPathSubmodule I i j).mkQ ((ρ.rho g).entry i j)⟩ = 0) → f = 0) :
    Function.Injective (gmaExtHomMap (N := N) ρ hI hij) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  change (Submodule.Quotient.mk _ :
    TwistedH1 (R ⧸ I) G N (ratioChar (gmaDiagCharMod ρ hI i) (gmaDiagCharMod ρ hI j))) = 0 at hf
  rw [Submodule.Quotient.mk_eq_zero] at hf
  obtain ⟨n, hn⟩ := hf
  have hfn : ∀ g : G,
      (((ratioChar (gmaDiagCharMod ρ hI i) (gmaDiagCharMod ρ hI j) g : (R ⧸ I)ˣ) : R ⧸ I) - 1) •
          n =
        (((gmaDiagCharMod ρ hI j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) •
          f ⟨(E.offDiagPathSubmodule I i j).mkQ ((ρ.rho g).entry i j)⟩ := fun g ↦ by
    have hg := congrArg (fun c : TwistedCocycle (R ⧸ I) G N _ ↦ c.1 g) hn
    change
      (((ratioChar (gmaDiagCharMod ρ hI i) (gmaDiagCharMod ρ hI j) g : (R ⧸ I)ˣ) : R ⧸ I) - 1) •
          n =
        f ((((gmaDiagCharMod ρ hI j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) •
          ⟨(E.offDiagPathSubmodule I i j).mkQ ((ρ.rho g).entry i j)⟩) at hg
    rwa [map_smul] at hg
  have hn0 : n = 0 := by
    have hg₀ := hfn g₀
    have hq0 : (E.offDiagPathSubmodule I i j).mkQ ((ρ.rho g₀).entry i j) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hvan
    have hf0 : f ⟨(E.offDiagPathSubmodule I i j).mkQ ((ρ.rho g₀).entry i j)⟩ = 0 := by
      rw [hq0]
      exact map_zero f
    rw [hf0, smul_zero] at hg₀
    have hmul := congrArg
      (fun x : N ↦ ((gmaDiagCharMod ρ hI j g₀ : (R ⧸ I)ˣ) : R ⧸ I) • x) hg₀
    rw [smul_zero, smul_smul, ratioChar_apply, Units.val_mul] at hmul
    have hcoeff : ((gmaDiagCharMod ρ hI j g₀ : (R ⧸ I)ˣ) : R ⧸ I) *
        (((gmaDiagCharMod ρ hI i g₀ : (R ⧸ I)ˣ) : R ⧸ I) *
          (((gmaDiagCharMod ρ hI j g₀)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) - 1) =
        ((gmaDiagCharMod ρ hI i g₀ : (R ⧸ I)ˣ) : R ⧸ I) -
          ((gmaDiagCharMod ρ hI j g₀ : (R ⧸ I)ˣ) : R ⧸ I) := by
      have hjj : ((gmaDiagCharMod ρ hI j g₀ : (R ⧸ I)ˣ) : R ⧸ I) *
          (((gmaDiagCharMod ρ hI j g₀)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc _ = ((gmaDiagCharMod ρ hI i g₀ : (R ⧸ I)ˣ) : R ⧸ I) *
            (((gmaDiagCharMod ρ hI j g₀ : (R ⧸ I)ˣ) : R ⧸ I) *
              (((gmaDiagCharMod ρ hI j g₀)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I)) -
            ((gmaDiagCharMod ρ hI j g₀ : (R ⧸ I)ˣ) : R ⧸ I) := by ring
        _ = _ := by rw [hjj, mul_one]
    rw [hcoeff] at hmul
    obtain ⟨w, hw⟩ := hsep
    rw [← hw] at hmul
    have hfin := congrArg (fun x : N ↦ ((w⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) • x) hmul
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, smul_zero] at hfin
    exact hfin
  apply hgen f
  intro g
  have hg := hfn g
  rw [hn0, smul_zero] at hg
  have hmul := congrArg
    (fun x : N ↦ ((gmaDiagCharMod ρ hI j g : (R ⧸ I)ˣ) : R ⧸ I) • x) hg.symm
  rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, smul_zero] at hmul
  exact hmul

/-- Scalar representation `N(χ)` of `G` on an `S`-module `N` acting via `(χ g : S) • n`. -/
@[expose]
def twistedCharRep (S G N : Type*) [CommRing S] [Group G] [AddCommGroup N] [Module S N]
    (χ : G →* Sˣ) : Representation S G N where
  toFun g := ((χ g : Sˣ) : S) • (LinearMap.id : N →ₗ[S] N)
  map_one' := by ext n; simp
  map_mul' g h := by
    ext n
    rw [mul_apply_eq_comp]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_mul, Units.val_mul, mul_smul]

/-- **Canonical `TwistedH1` ↔ Mathlib `groupCohomology.H1` Equivalence**: identifies
Bellaïche--Chenevier's `TwistedH1 S G N χ` `S`-linearly with Mathlib's
`groupCohomology.H1 (Rep.of (twistedCharRep S G N χ))`. -/
def twistedH1EquivGroupCohomologyH1 {S G N : Type u} [CommRing S] [Group G]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) :
    TwistedH1 S G N χ ≃ₗ[S] groupCohomology.H1 (Rep.of (twistedCharRep S G N χ)) := by
  let A : Rep.{u} S G := Rep.of (twistedCharRep S G N χ)
  let eCoc : TwistedCocycle S G N χ ≃ₗ[S] groupCohomology.cocycles₁ A :=
    { toFun := fun c ↦
        ⟨c.1, (groupCohomology.mem_cocycles₁_iff (A := A) c.1).mpr fun g h ↦ c.2 g h⟩
      invFun := fun c ↦
        ⟨c.1, fun g h ↦ (groupCohomology.mem_cocycles₁_iff (A := A) c.1).mp c.2 g h⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ : TwistedCocycle S G N χ →ₗ[S] groupCohomology.H1 A :=
    (groupCohomology.H1π A).hom.comp eCoc.toLinearMap
  have hker : LinearMap.ker φ = TwistedCoboundary S G N χ := by
    ext c
    rw [LinearMap.mem_ker]
    change groupCohomology.H1π A (eCoc c) = 0 ↔
      c ∈ LinearMap.range (NumberTheory.BellaicheChenevier.coboundaryMap S G N χ)
    rw [groupCohomology.H1π_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, Subtype.ext (funext fun g ↦ ?_)⟩
      have hg := congrFun hn g
      change (((χ g : Sˣ) : S) - 1) • n = c.1 g
      rw [sub_smul, one_smul]
      exact hg
    · rintro ⟨n, hn⟩
      refine ⟨n, funext fun g ↦ ?_⟩
      have hg := congrArg (fun z : TwistedCocycle S G N χ ↦ z.1 g) hn
      change (((χ g : Sˣ) : S) - 1) • n = c.1 g at hg
      rw [sub_smul, one_smul] at hg
      exact hg
  have hsurj : Function.Surjective φ := fun y ↦ by
    induction y using groupCohomology.H1_induction_on with
    | h c => exact ⟨eCoc.symm c, by simp [φ]⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- **End-to-End Henselian Eisenstein GMA → Nonzero `groupCohomology.H1` Extraction Controlled by
Modulus `I`**: over a Henselian local ring `(R, 𝔪)` of odd residue characteristic, given a
`2`-dimensional Cayley--Hamilton pseudodeformation `(T, detMap)` Eisenstein-reducible modulo
`I ≤ 𝔪` with residually distinct characters `χ : Fin 2 → (G →* (R ⧸ I)ˣ)`, constructs the canonical
Peirce GMA `E` with `E.totalReducibilityIdeal ≤ I`, proves injectivity of `gmaExtHomMap`, and
extracts from EVERY nonzero `(R ⧸ I)`-linear functional `f : GmaOffDiagQuotient E I 0 1 →ₗ[R ⧸ I] N`
an explicit **nonzero** cohomology class in Mathlib's
`groupCohomology.H1 (Rep.of (twistedCharRep (R ⧸ I) G N (ratioChar χ₀ χ₁)))` (which is
automatically an `(R ⧸ I)`-module, hence annihilated by `I`, e.g. by `ℓ^m` when `I = (ℓ^m)`). -/
theorem exists_nonzero_groupCohomologyH1_of_henselian_eisenstein_gma
    {R G : Type u} [CommRing R] [HenselianLocalRing R] [Group G]
    {T : Pseudorep R (MonoidAlgebra R G)} {detMap : MonoidAlgebra R G → R}
    (hCH : IsDimTwoCayleyHamilton T detMap)
    {I : Ideal R} (hI : I ≤ maximalIdeal R) (h2 : IsUnit (residue R 2))
    {χ : Fin 2 → (G →* (R ⧸ I)ˣ)} (hred : IsEisensteinReducibleMod T I χ)
    (hMF : IsResiduallyMultiplicityFree
      (fun i ↦ (Units.map (Ideal.Quotient.factor hI).toMonoidHom).comp (χ i))) :
    ∃ (e : Fin 2 → T.KerQuotient)
      (hidem : ∀ i : Fin 2, IsIdempotentElem (e i))
      (hsum : e 0 + e 1 = 1)
      (horth : ∀ i j : Fin 2, i ≠ j → e i * e j = 0)
      (htr : ∀ i : Fin 2, T.quotientPseudorep.trace (e i) = 1)
      (hredLe : (peirceGma hCH e hidem htr).totalReducibilityIdeal ≤ I),
      ∀ {N : Type u} [AddCommGroup N] [Module (R ⧸ I) N]
        (f : GmaOffDiagQuotient (peirceGma hCH e hidem htr) I 0 1 →ₗ[R ⧸ I] N),
        f ≠ 0 →
        (∀ f' : GmaOffDiagQuotient (peirceGma hCH e hidem htr) I 0 1 →ₗ[R ⧸ I] N,
          (∀ g : G,
            f' ⟨((peirceGma hCH e hidem htr).offDiagPathSubmodule I 0 1).mkQ
              (((peirceGmaRep hCH e hidem hsum horth htr).rho g).entry 0 1)⟩ = 0) →
          f' = 0) →
        ∃ c : groupCohomology.H1 (Rep.of (twistedCharRep (R ⧸ I) G N
          (ratioChar (gmaDiagCharMod (peirceGmaRep hCH e hidem hsum horth htr) hredLe 0)
            (gmaDiagCharMod (peirceGmaRep hCH e hidem hsum horth htr) hredLe 1)))),
          c ≠ 0 ∧ ∀ r : R, r ∈ I → Ideal.Quotient.mk I r • c = 0 := by
  obtain ⟨e, hidem, hsum, horth, htr, g₀, hredLe, _, hunit_I, hv01, _, hd0, hd1⟩ :=
    exists_henselian_peirceGma_totalReducibilityIdeal_le hCH hI h2 hred hMF
  refine ⟨e, hidem, hsum, horth, htr, hredLe, ?_⟩
  intro N _ _ f hf hgen
  let E := peirceGma hCH e hidem htr
  let ρ := peirceGmaRep hCH e hidem hsum horth htr
  have hsep : IsUnit (((gmaDiagCharMod ρ hredLe 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I) -
      ((gmaDiagCharMod ρ hredLe 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I)) := by
    change IsUnit (Ideal.Quotient.mk I (E.diagEquiv 0 ((ρ.rho g₀).entry 0 0)) -
      Ideal.Quotient.mk I (E.diagEquiv 1 ((ρ.rho g₀).entry 1 1)))
    rw [hd0, hd1]
    exact hunit_I
  have hvan : (ρ.rho g₀).entry 0 1 ∈ E.offDiagPathSubmodule I 0 1 := by
    rw [hv01]
    exact zero_mem _
  have hinj := gmaExtHomMap_injective_of_separated_vanishing (N := N) ρ hredLe
    (by decide : (0 : Fin 2) ≠ 1) g₀ hsep hvan hgen
  let xTw := gmaExtHomMap (N := N) ρ hredLe (by decide : (0 : Fin 2) ≠ 1) f
  have hxTw_ne : xTw ≠ 0 := fun hx0 ↦ hf (hinj (hx0.trans (map_zero _).symm))
  let eqv := twistedH1EquivGroupCohomologyH1 (S := R ⧸ I) (G := G) (N := N)
    (ratioChar (gmaDiagCharMod ρ hredLe 0) (gmaDiagCharMod ρ hredLe 1))
  refine ⟨eqv xTw, fun h0 ↦ hxTw_ne (eqv.injective (h0.trans (map_zero eqv).symm)), fun r hr ↦ ?_⟩
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]

end OffDiagExtInjection

/-! ### Section 3: Polarity Compatibility & Non-Split Lattice-Extension Extraction -/

section PolarityAndLatticeExtraction

/-- **Polarity / Conjugate-Self-Duality Compatibility on Eisenstein Ratio Characters**:
1. (*Conjugate-self-dual swap*): if `χ₀ (τ g) = μ g * (χ₁ g)⁻¹` and `χ₁ (τ g) = μ g * (χ₀ g)⁻¹`
   for all `g : G`, then `ratioChar χ₀ χ₁` is `τ`-invariant:
   `(ratioChar χ₀ χ₁).comp τ = ratioChar χ₀ χ₁`.
2. (*Self-dual diagonal*): if `χ₀ (τ g) = μ g * (χ₀ g)⁻¹` and `χ₁ (τ g) = μ g * (χ₁ g)⁻¹`
   for all `g : G`, then `ratioChar χ₀ χ₁ (τ g) = (ratioChar χ₀ χ₁ g)⁻¹` for all `g : G`. -/
theorem ratioChar_comp_involution_of_polarized_swap {S G : Type*} [CommRing S] [Group G]
    (τ : G ≃* G) (μ χ₀ χ₁ : G →* Sˣ) :
    ((∀ g : G, χ₀ (τ g) = μ g * (χ₁ g)⁻¹ ∧ χ₁ (τ g) = μ g * (χ₀ g)⁻¹) →
      (ratioChar χ₀ χ₁).comp τ.toMonoidHom = ratioChar χ₀ χ₁) ∧
    ((∀ g : G, χ₀ (τ g) = μ g * (χ₀ g)⁻¹ ∧ χ₁ (τ g) = μ g * (χ₁ g)⁻¹) →
      ∀ g : G, ratioChar χ₀ χ₁ (τ g) = (ratioChar χ₀ χ₁ g)⁻¹) := by
  constructor
  · intro h
    ext g
    have hg := h g
    change ((χ₀ (τ g) * (χ₁ (τ g))⁻¹ : Sˣ) : S) = ((χ₀ g * (χ₁ g)⁻¹ : Sˣ) : S)
    rw [hg.1, hg.2, mul_inv, inv_inv]
    congr 1
    calc μ g * (χ₁ g)⁻¹ * ((μ g)⁻¹ * χ₀ g)
        = (μ g * (μ g)⁻¹) * (χ₀ g * (χ₁ g)⁻¹) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = χ₀ g * (χ₁ g)⁻¹ := by rw [mul_inv_cancel, one_mul]
  · intro h g
    have hg := h g
    rw [ratioChar_apply, ratioChar_apply, hg.1, hg.2, mul_inv, inv_inv, mul_inv, inv_inv]
    calc μ g * (χ₀ g)⁻¹ * ((μ g)⁻¹ * χ₁ g)
        = (μ g * (μ g)⁻¹) * ((χ₀ g)⁻¹ * χ₁ g) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = (χ₀ g)⁻¹ * χ₁ g := by rw [mul_inv_cancel, one_mul]


/-- **Eisenstein Congruence-Modulus `ϖ^m` Ribet Descent**: unifies maximal-depth off-diagonal
Eisenstein congruence descent into `H¹(G, Hom(ρ̄₂, ρ̄₁))` with polarized congruence descent into
`H¹(G, ad⁺(ρ̄₀))` (`RibetCongruenceDescent`), controlled explicitly by the modulus exponent `m ≥ 1`
(e.g. `ϖ = ℓ`, congruence modulus `ℓ^m`). -/
theorem eisenstein_congruence_modulus_ribet_descent
    {𝒪 K G ι₁ ι₂ : Type u} [CommRing 𝒪] [IsDomain 𝒪] [Field K]
    [Group G] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ϖ : 𝒪} (hϖ : ϖ ≠ 0) {π : 𝒪 →+* K}
    (hπ_surj : Function.Surjective π) (hπ_ker : ∀ x : 𝒪, π x = 0 ↔ ϖ ∣ x)
    (ρ₀ : G →* GL (ι₁ ⊕ ι₂) 𝒪)
    (ρb₁ : G →* GL ι₁ K) (ρb₂ : G →* GL ι₂ K)
    (h11 : ∀ g : G, ((ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₁).map π = ρb₁ g)
    (h22 : ∀ g : G, ((ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₂).map π = ρb₂ g)
    {m : ℕ} (hm : 1 ≤ m) (B : G → Matrix ι₁ ι₂ 𝒪)
    (h12 : ∀ g : G, (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂ = ϖ ^ m • B g)
    (hmax : ∀ X0 : Matrix ι₁ ι₂ 𝒪, ∃ (g : G) (i : ι₁) (j : ι₂),
      ¬ ϖ ^ (m + 1) ∣
        ((conjGLRep (unipotentBlockUnit (ϖ ^ m • X0)) ρ₀ g :
          Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂) i j)
    [Module.Finite K (groupCohomology.H1 (Rep.of (homMatrixRep ρb₁ ρb₂)))] :
    groupCohomology.H1π (Rep.of (homMatrixRep ρb₁ ρb₂))
        (ribetCocycleOfCongruenceDepth hϖ π ρ₀ ρb₁ ρb₂ h11 h22 m B h12) ≠ 0 ∧
      1 ≤ Module.finrank K (groupCohomology.H1 (Rep.of (homMatrixRep ρb₁ ρb₂))) := by
  have hne := ribet_nonzero_H1_of_maximal_congruence_depth
    hϖ hπ_surj hπ_ker ρ₀ ρb₁ ρb₂ h11 h22 hm B h12 hmax
  exact ⟨hne, Module.finrank_pos_iff.mpr ⟨⟨_, 0, hne⟩⟩⟩

end PolarityAndLatticeExtraction

/-! ### Section 4: Explicit Non-Degenerate Witness -/

section NonDegenerateWitness

private abbrev witnessCornerMod9 : Fin 2 → Fin 2 → Type
  | 0, 0 => ZMod 9
  | 0, 1 => ZMod 9
  | 1, 0 => Ideal.span {(3 : ZMod 9)}
  | 1, 1 => ZMod 9

private instance witnessCornerAddCommGroup :
    ∀ i j : Fin 2, AddCommGroup (witnessCornerMod9 i j)
  | 0, 0 => inferInstance
  | 0, 1 => inferInstance
  | 1, 0 => inferInstance
  | 1, 1 => inferInstance

private instance witnessCornerModule :
    ∀ i j : Fin 2, Module (ZMod 9) (witnessCornerMod9 i j)
  | 0, 0 => inferInstance
  | 0, 1 => inferInstance
  | 1, 0 => inferInstance
  | 1, 1 => inferInstance

private def witnessMulMap :
    ∀ i j k : Fin 2,
      witnessCornerMod9 i j →ₗ[ZMod 9] witnessCornerMod9 j k →ₗ[ZMod 9] witnessCornerMod9 i k
  | 0, 0, 0 => LinearMap.mul (ZMod 9) (ZMod 9)
  | 0, 0, 1 => LinearMap.mul (ZMod 9) (ZMod 9)
  | 0, 1, 0 => (LinearMap.mul (ZMod 9) (ZMod 9)).compl₂ (Ideal.span {(3 : ZMod 9)}).subtype
  | 0, 1, 1 => LinearMap.mul (ZMod 9) (ZMod 9)
  | 1, 0, 0 =>
      { toFun := fun a ↦
          { toFun := fun b ↦ ⟨a.1 * b, Ideal.mul_mem_right b _ a.2⟩
            map_add' := fun b₁ b₂ ↦ Subtype.ext (mul_add a.1 b₁ b₂)
            map_smul' := fun c b ↦ Subtype.ext (mul_smul_comm c a.1 b) }
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ Subtype.ext (add_mul a₁.1 a₂.1 b)
        map_smul' := fun c a ↦ LinearMap.ext fun b ↦ Subtype.ext (smul_mul_assoc c a.1 b) }
  | 1, 0, 1 => (LinearMap.mul (ZMod 9) (ZMod 9)).comp (Ideal.span {(3 : ZMod 9)}).subtype
  | 1, 1, 0 =>
      { toFun := fun a ↦
          { toFun := fun b ↦ ⟨a * b.1, Ideal.mul_mem_left _ a b.2⟩
            map_add' := fun b₁ b₂ ↦ Subtype.ext (mul_add a b₁.1 b₂.1)
            map_smul' := fun c b ↦ Subtype.ext (mul_smul_comm c a b.1) }
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ Subtype.ext (add_mul a₁ a₂ b.1)
        map_smul' := fun c a ↦ LinearMap.ext fun b ↦ Subtype.ext (smul_mul_assoc c a b.1) }
  | 1, 1, 1 => LinearMap.mul (ZMod 9) (ZMod 9)

private def witnessDiagEquiv : ∀ i : Fin 2, witnessCornerMod9 i i ≃ₗ[ZMod 9] ZMod 9
  | 0 => LinearEquiv.refl (ZMod 9) (ZMod 9)
  | 1 => LinearEquiv.refl (ZMod 9) (ZMod 9)

private def witnessGmaMod9 : GenMatrixAlgebra (ZMod 9) 2 witnessCornerMod9 where
  mulMap := witnessMulMap
  diagEquiv := witnessDiagEquiv
  mul_diag_left i j c x := by
    fin_cases i <;> fin_cases j <;>
      dsimp [witnessCornerMod9, witnessMulMap, witnessDiagEquiv] at x ⊢
    exact Subtype.ext rfl
  mul_diag_right i j x c := by
    fin_cases i <;> fin_cases j <;>
      dsimp [witnessCornerMod9, witnessMulMap, witnessDiagEquiv] at x ⊢
    · exact mul_comm x c
    · exact mul_comm x c
    · exact Subtype.ext (mul_comm x.1 c)
    · exact mul_comm x c
  diagEquiv_mul i a b := by
    fin_cases i <;> dsimp [witnessCornerMod9, witnessMulMap, witnessDiagEquiv] at a b ⊢
  mulMap_assoc i j k l a b c := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      dsimp [witnessCornerMod9, witnessMulMap] at a b c ⊢
    all_goals first | exact mul_assoc _ _ _ | exact Subtype.ext (mul_assoc _ _ _)
  trace_symm i j a b := by
    fin_cases i <;> fin_cases j <;>
      dsimp [witnessCornerMod9, witnessMulMap, witnessDiagEquiv] at a b ⊢
    all_goals exact mul_comm _ _

private def witnessElem (a b d : ZMod 9) : GmaElem witnessGmaMod9 where
  entry
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => (0 : Ideal.span {(3 : ZMod 9)})
    | 1, 1 => d

private lemma gmaMul_witnessElem (a₁ b₁ d₁ a₂ b₂ d₂ : ZMod 9) :
    gmaMul witnessGmaMod9 (witnessElem a₁ b₁ d₁) (witnessElem a₂ b₂ d₂) =
      witnessElem (a₁ * a₂) (a₁ * b₂ + b₁ * d₂) (d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (∑ k : Fin 2, witnessMulMap 0 k 0
        ((witnessElem a₁ b₁ d₁).entry 0 k) ((witnessElem a₂ b₂ d₂).entry k 0)) = a₁ * a₂
    rw [Fin.sum_univ_two]
    change a₁ * a₂ + b₁ * (0 : ZMod 9) = a₁ * a₂
    ring
  · change (∑ k : Fin 2, witnessMulMap 0 k 1
        ((witnessElem a₁ b₁ d₁).entry 0 k) ((witnessElem a₂ b₂ d₂).entry k 1)) = a₁ * b₂ + b₁ * d₂
    rw [Fin.sum_univ_two]
    rfl
  · apply Subtype.ext
    change (∑ k : Fin 2, witnessMulMap 1 k 0
        ((witnessElem a₁ b₁ d₁).entry 1 k) ((witnessElem a₂ b₂ d₂).entry k 0)).1 = (0 : ZMod 9)
    rw [Fin.sum_univ_two]
    change (0 : ZMod 9) * a₂ + d₁ * 0 = 0
    ring
  · change (∑ k : Fin 2, witnessMulMap 1 k 1
        ((witnessElem a₁ b₁ d₁).entry 1 k) ((witnessElem a₂ b₂ d₂).entry k 1)) = d₁ * d₂
    rw [Fin.sum_univ_two]
    change (0 : ZMod 9) * b₂ + d₁ * d₂ = d₁ * d₂
    ring

private def witnessDihedralRepMod9 : GmaRepHom witnessGmaMod9 (DihedralGroup 9) where
  rho
    | DihedralGroup.r k => witnessElem 1 k 1
    | DihedralGroup.sr k => witnessElem 1 k (-1)
  rho_one := by
    rw [DihedralGroup.one_def]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rho_mul g h := by
    cases g with
    | r a =>
      cases h with
      | r b =>
        rw [DihedralGroup.r_mul_r]
        change witnessElem 1 (a + b) 1 =
          gmaMul witnessGmaMod9 (witnessElem 1 a 1) (witnessElem 1 b 1)
        rw [gmaMul_witnessElem]
        congr 1; ring
      | sr b =>
        rw [DihedralGroup.r_mul_sr]
        change witnessElem 1 (b - a) (-1) =
          gmaMul witnessGmaMod9 (witnessElem 1 a 1) (witnessElem 1 b (-1))
        rw [gmaMul_witnessElem]
        congr 1; ring
    | sr a =>
      cases h with
      | r b =>
        rw [DihedralGroup.sr_mul_r]
        change witnessElem 1 (a + b) (-1) =
          gmaMul witnessGmaMod9 (witnessElem 1 a (-1)) (witnessElem 1 b 1)
        rw [gmaMul_witnessElem]
        congr 1; ring
      | sr b =>
        rw [DihedralGroup.sr_mul_sr]
        change witnessElem 1 (b - a) 1 =
          gmaMul witnessGmaMod9 (witnessElem 1 a (-1)) (witnessElem 1 b (-1))
        rw [gmaMul_witnessElem]
        congr 1; ring

/-- **Concrete Non-Vacuity Witness (Non-Upper-Triangular Eisenstein GMA over `ZMod 9`)**:
for `E = witnessGmaMod9` (`M 0 1 = ZMod 9`, `M 1 0 = (3)`) and `ρ = witnessDihedralRepMod9` on
`DihedralGroup 9` modulo the Eisenstein ideal `I = Ideal.span {(3 : ZMod 9)}`:
* `E.totalReducibilityIdeal = I ≠ ⊥` (genuinely non-reducible over `ZMod 9`, reducible mod `3`),
* `gmaExtHomMap` is injective and produces an explicit **nonzero** `Ext¹` class in Mathlib's
  `groupCohomology.H1` over `ZMod 9 ⧸ (3)` (annihilated by `3`). -/
private example :
    let I : Ideal (ZMod 9) := Ideal.span {(3 : ZMod 9)}
    witnessGmaMod9.totalReducibilityIdeal = I ∧
      witnessGmaMod9.totalReducibilityIdeal ≠ ⊥ ∧
      ∃ (hI : witnessGmaMod9.totalReducibilityIdeal ≤ I),
        ∃ c : groupCohomology.H1 (Rep.of (twistedCharRep (ZMod 9 ⧸ I) (DihedralGroup 9)
          (GmaOffDiagQuotient witnessGmaMod9 I 0 1)
          (ratioChar (gmaDiagCharMod witnessDihedralRepMod9 hI 0)
            (gmaDiagCharMod witnessDihedralRepMod9 hI 1)))),
          c ≠ 0 := by
  intro I
  have hpair01 : witnessGmaMod9.pairIdeal 0 1 = I := by
    apply le_antisymm
    · change Ideal.span (Set.range fun p : witnessCornerMod9 0 1 × witnessCornerMod9 1 0 ↦
          witnessGmaMod9.diagEquiv 0 (witnessGmaMod9.mulMap 0 1 0 p.1 p.2)) ≤ I
      rw [Ideal.span_le]
      rintro _ ⟨⟨a, b⟩, rfl⟩
      exact Ideal.mul_mem_left I a b.2
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmem := witnessGmaMod9.mul_mem_pairIdeal 0 1 (1 : ZMod 9)
        ⟨(3 : ZMod 9), Ideal.subset_span rfl⟩
      simpa [witnessGmaMod9, witnessMulMap, witnessDiagEquiv] using hmem
  have hred_eq : witnessGmaMod9.totalReducibilityIdeal = I := by
    apply le_antisymm
    · change (⨆ (i : Fin 2) (j : Fin 2) (_ : i ≠ j), witnessGmaMod9.pairIdeal i j) ≤ I
      refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
      fin_cases i <;> fin_cases j <;> dsimp only
      · exact (hij rfl).elim
      · exact hpair01.le
      · rw [witnessGmaMod9.pairIdeal_symm]; exact hpair01.le
      · exact (hij rfl).elim
    · rw [← hpair01]
      exact le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le (by decide : (0 : Fin 2) ≠ 1) le_rfl))
  have hne_bot : witnessGmaMod9.totalReducibilityIdeal ≠ ⊥ := by
    rw [hred_eq]
    intro hbot
    have h3 : (3 : ZMod 9) ∈ (⊥ : Ideal (ZMod 9)) := hbot ▸ Ideal.subset_span rfl
    exact (by decide : (3 : ZMod 9) ≠ 0) ((Submodule.mem_bot _).mp h3)
  have hI : witnessGmaMod9.totalReducibilityIdeal ≤ I := hred_eq.le
  refine ⟨hred_eq, hne_bot, hI, ?_⟩
  let Q := GmaOffDiagQuotient witnessGmaMod9 I 0 1
  have hsep : IsUnit (((gmaDiagCharMod witnessDihedralRepMod9 hI 0 (DihedralGroup.sr 0) :
        (ZMod 9 ⧸ I)ˣ) : ZMod 9 ⧸ I) -
      ((gmaDiagCharMod witnessDihedralRepMod9 hI 1 (DihedralGroup.sr 0) :
        (ZMod 9 ⧸ I)ˣ) : ZMod 9 ⧸ I)) := by
    change IsUnit (Ideal.Quotient.mk I (1 : ZMod 9) - Ideal.Quotient.mk I (-1 : ZMod 9))
    rw [← map_sub]
    have hu : IsUnit ((1 : ZMod 9) - (-1 : ZMod 9)) := by
      refine ⟨⟨(1 : ZMod 9) - (-1), 5, by decide, by decide⟩, rfl⟩
    exact hu.map (Ideal.Quotient.mk I)
  have hvan : (witnessDihedralRepMod9.rho (DihedralGroup.sr 0)).entry 0 1 ∈
      witnessGmaMod9.offDiagPathSubmodule I 0 1 := by
    change (0 : witnessCornerMod9 0 1) ∈ witnessGmaMod9.offDiagPathSubmodule I 0 1
    exact zero_mem _
  have hgen : ∀ f : Q →ₗ[ZMod 9 ⧸ I] Q,
      (∀ g : DihedralGroup 9,
        f ⟨(witnessGmaMod9.offDiagPathSubmodule I 0 1).mkQ
          ((witnessDihedralRepMod9.rho g).entry 0 1)⟩ = 0) → f = 0 := by
    intro f hf
    apply LinearMap.ext
    intro x
    obtain ⟨q⟩ := x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact hf (DihedralGroup.r m)
  have hinj := gmaExtHomMap_injective_of_separated_vanishing (N := Q) witnessDihedralRepMod9 hI
    (by decide : (0 : Fin 2) ≠ 1) (DihedralGroup.sr 0) hsep hvan hgen
  have hid_ne : (LinearMap.id : Q →ₗ[ZMod 9 ⧸ I] Q) ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0
      ⟨(witnessGmaMod9.offDiagPathSubmodule I 0 1).mkQ (1 : ZMod 9)⟩
    have hmem : (1 : witnessCornerMod9 0 1) ∈ witnessGmaMod9.offDiagPathSubmodule I 0 1 :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg GmaOffDiagQuotient.toQuot h1)
    have hpath : witnessGmaMod9.offDiagPathSubmodule I 0 1 =
        (I : Submodule (ZMod 9) (witnessCornerMod9 0 1)) := by
      change (I • (⊤ : Submodule (ZMod 9) (ZMod 9))) ⊔
        ⨆ (k : Fin 2) (_ : k ≠ 0) (_ : k ≠ 1), _ = I
      have hsup0 : (⨆ (k : Fin 2) (_ : k ≠ 0) (_ : k ≠ 1),
          Submodule.span (ZMod 9) (Set.range fun p :
            witnessCornerMod9 0 k × witnessCornerMod9 k 1 ↦
            witnessGmaMod9.mulMap 0 k 1 p.1 p.2)) = ⊥ :=
        iSup_eq_bot.mpr fun k ↦ iSup_eq_bot.mpr fun hk0 ↦ iSup_eq_bot.mpr fun hk1 ↦ by
          exfalso; omega
      rw [hsup0, sup_bot_eq, Ideal.smul_top_eq_map]
      simp
    rw [hpath] at hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have h3 : (3 : ZMod 9) * (1 : ZMod 9) = 0 := by
      rw [hc, ← mul_assoc]
      have h33 : (3 : ZMod 9) * 3 = 0 := by decide
      rw [h33, zero_mul]
    exact (by decide : (3 : ZMod 9) * 1 ≠ 0) h3
  let xTw := gmaExtHomMap (N := Q) witnessDihedralRepMod9 hI (by decide : (0 : Fin 2) ≠ 1)
    LinearMap.id
  have hx_ne : xTw ≠ 0 := fun hx0 ↦ hid_ne (hinj (hx0.trans (map_zero _).symm))
  let eqv := twistedH1EquivGroupCohomologyH1 (S := ZMod 9 ⧸ I) (G := DihedralGroup 9) (N := Q)
    (ratioChar (gmaDiagCharMod witnessDihedralRepMod9 hI 0)
      (gmaDiagCharMod witnessDihedralRepMod9 hI 1))
  exact ⟨eqv xTw, fun h0 ↦ hx_ne (eqv.injective (h0.trans (map_zero eqv).symm))⟩

end NonDegenerateWitness

end PaperLib.EisensteinIdealGma
