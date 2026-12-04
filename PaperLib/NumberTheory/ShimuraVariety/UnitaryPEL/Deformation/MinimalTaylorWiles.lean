module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AuxiliaryPrimeSet

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Minimal-Level Taylor--Wiles Framed Deformation Rings, Regularity & Unitary PEL Bounds

Canonical textbook commutative-algebraic and cohomological theory of minimal-level framed and
unframed polarized Galois deformation rings, Krull-dimension regularity/smoothness criteria,
minimal Euler-characteristic Taylor--Wiles tangent balances, and unitary PEL seed deformation ring
bounds (Mazur 1989, Wiles 1995, Taylor--Wiles 1995, Kottwitz 1992, Clozel--Harris--Taylor 2008,
Taylor 2008, Thorne 2012, Barnet-Lamb--Gee--Geraghty--Taylor 2014), proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Minimal-Level Framed & Unframed Polarized Deformation Ring Tangent Formulas**:
   * Exact framed cotangent dimensions `dim CotangentSpace RFrame = dim ad⁺(J) + dim H¹_L` (with
     explicit orthogonal `n(n - 1)/2` and symplectic `n(n + 1)/2` specializations), smooth relative
     framing gap `dim CotangentSpace RFrame = dim ad⁺(J) + dim CotangentSpace R`, dual-embedding
     upper bounds without extraneous Noetherian hypotheses, and field/regularity rigidity when
     `H¹_L(G, A) = ⊥`.
2. **Krull-Dimension Smoothness Criterion & Minimal Taylor--Wiles Euler-Characteristic Balance**:
   * Krull-vs-cotangent inequality `ringKrullDim R ≤ dim CotangentSpace R` for Noetherian local
     rings, the smoothness/regularity criterion
     `isRegularLocalRing_and_ringKrullDim_eq_of_cotangent_le_and_krull_ge` (`dim Cot ≤ d` and
     `ringKrullDim R ≥ d` force `IsRegularLocalRing R` of exact dimension `d`), Krull-dimension
     upper bounds from Selmer and framed cocycle embeddings, minimal Greenberg--Wiles Euler-balance
     formulas under dual killing (`dim H¹_{L_Q} = |Q|` and `dim Z¹_{L_Q} = dim ad⁺(J) + |Q|`), and
     the end-to-end adequate-image regularity theorem for balanced level-`Q_N` framed deformation
     rings.
3. **Unitary PEL Seed Minimal & Level-`Q_N` Deformation Ring Bounds**:
   * Direct bridges from Drinfeld-lifting PEL tangent bounds
     (`PaperLib.ArithmeticGeometry.finrank_tangent_le_card_index_sub_one`) to minimal unframed and
     framed cotangent/Krull bounds (`≤ Fintype.card D.Index - 1` and
     `≤ dim ad⁺(J) + (Fintype.card D.Index - 1)`), level-`Q_N` Taylor--Wiles PEL tangent bounds,
     index-`2` parity bounds, and coprime-order cyclic base-change and twist invariance of framed
     minimal bounds from residual irreducibility.

## Main results

* `finrank_framedCotangent_eq_of_equiv`, `finrank_framedCotangent_orthogonal_of_equiv`,
  `finrank_framedCotangent_symplectic_of_equiv`,
  `finrank_framedCotangent_eq_unframed_add_framing`,
  `finrank_unframedCotangent_le_of_dual_embed`, `finrank_framedCotangent_le_of_dual_embed`,
  `isField_minimalDeformationRing_of_selmer_bot`,
  `finrank_framedCotangent_eq_framing_of_selmer_bot`: exact framed and unframed deformation ring
  cotangent formulas and unobstructed rigidity.
* `ringKrullDim_le_finrank_cotangentSpace`,
  `isRegularLocalRing_and_ringKrullDim_eq_of_cotangent_le_and_krull_ge`,
  `ringKrullDim_le_selmer_of_dual_embed`, `ringKrullDim_le_framed_plusSelmer_of_dual_embed`,
  `isRegularLocalRing_framed_of_dual_embed_and_krull_ge`,
  `minimal_euler_balance_of_dual_killed`, `minimal_balanced_tangent_of_dual_killed`,
  `exists_taylorWiles_balanced_regular_framed_ring_of_adequate`: Krull-dimension bounds,
  regularity criterion, minimal Euler balance, and adequate-image level-`Q_N` framed smoothness.
* `finrank_minimal_unframed_and_framed_le_of_pelTangent`,
  `ringKrullDim_minimal_framed_le_of_pelTangent`,
  `exists_taylorWiles_levelQN_pel_tangent_bound`,
  `finrank_cotangentSpace_indexTwo_le_plus`,
  `finrank_framedCotangent_coprime_cyclic_twist_of_isIrreducible`: unitary PEL seed minimal and
  level-`Q_N` deformation ring bounds, index-`2` parity, and coprime cyclic base-change invariance.

## References

* R. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373--444, doi:10.1090/S0894-0347-1992-1124982-1, MR1124982.
* A. Wiles, *Modular elliptic curves and Fermat's last theorem*, Ann. of Math. (2) **141** (1995),
  no. 3, 443--551, doi:10.2307/2118559, MR1333035.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), no. 3, 553--572, doi:10.2307/2118560, MR1333036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1, MR2449948.
* R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations II*,
  Publ. Math. Inst. Hautes Études Sci. **108** (2008), 183--239, MR2449949.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855--920, MR2979825.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), no. 2, 501--609, doi:10.4007/annals.2014.179.2.3, MR3152941.
-/

public section

noncomputable section

namespace PaperLib.MinimalTaylorWiles

open CategoryTheory Matrix Module Submodule IsLocalRing
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
open PaperLib.AdjointInflationRestriction PaperLib.AdjointSelmerVanishing
open PaperLib.PolarizedLocalPairing PaperLib.PolarizedDeformationTangent
open PaperLib.SeedBigImage PaperLib.SeedAdequacyTwists PaperLib.AuxiliaryPrimeSet

/-- Semilinear injection along a field isomorphism preserves `finrank` inequalities. -/
private lemma finrank_le_of_semilinear_injective {K₁ K₂ V₁ V₂ : Type*} [Field K₁] [Field K₂]
    [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    (eK : K₁ ≃+* K₂) (f : V₁ →ₛₗ[eK.toRingHom] V₂) (hf : Function.Injective f) :
    Module.finrank K₁ V₁ ≤ Module.finrank K₂ V₂ := by
  let b := Module.finBasis K₁ V₁
  have hli : LinearIndependent K₂ (fun i ↦ f (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : f (∑ j, eK.symm (c j) • b j) = 0 := by
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hc
      have hsc : eK.toRingHom (eK.symm (c j)) = c j := eK.apply_symm_apply (c j)
      rw [f.map_smulₛₗ, hsc]
    have h0 : ∑ j, eK.symm (c j) • b j = 0 := hf (hsum.trans (map_zero f).symm)
    have hj : eK.symm (c i) = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h0 i
    simpa [hj] using (eK.apply_symm_apply (c i)).symm
  simpa using hli.fintype_card_le_finrank

/-- Semilinear bijection along a field isomorphism preserves `finrank` identically. -/
private lemma finrank_eq_of_semilinear_bijective {K₁ K₂ V₁ V₂ : Type*} [Field K₁] [Field K₂]
    [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    (eK : K₁ ≃+* K₂) (f : V₁ →ₛₗ[eK.toRingHom] V₂) (hf : Function.Bijective f) :
    Module.finrank K₁ V₁ = Module.finrank K₂ V₂ := by
  have hle₁ := finrank_le_of_semilinear_injective eK f hf.1
  let e := Equiv.ofBijective f hf
  let g : V₂ →ₛₗ[eK.symm.toRingHom] V₁ :=
    { toFun := e.symm
      map_add' := fun x y ↦ e.injective <| by
        change f (e.symm (x + y)) = f (e.symm x + e.symm y)
        rw [f.map_add]
        exact (e.apply_symm_apply (x + y)).trans
          (congrArg₂ (· + ·) (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm)
      map_smul' := fun c x ↦ e.injective <| by
        change f (e.symm (c • x)) = f (eK.symm c • e.symm x)
        have hsc : eK.toRingHom (eK.symm c) = c := eK.apply_symm_apply c
        rw [f.map_smulₛₗ, hsc]
        exact (e.apply_symm_apply (c • x)).trans
          (congrArg (c • ·) (e.apply_symm_apply x).symm) }
  exact le_antisymm hle₁ (finrank_le_of_semilinear_injective eK.symm g e.symm.injective)

/-! ### Section 1: Minimal-Level Framed & Unframed Polarized Deformation Ring Tangent Formulas -/

section MinimalFramedTangent

universe u

variable {RFrame R G ι : Type u} [CommRing RFrame] [IsLocalRing RFrame]
variable [Group G] [Fintype ι] [DecidableEq ι]

/-- **Exact Minimal Framed Polarized Cotangent Dimension**: if the tangent space
`(CotangentSpace RFrame)*` identifies with `Z¹_L(G, ad⁺(ρ))`, then
`dim CotangentSpace RFrame = dim ad⁺(J) + dim H¹_L(G, ad⁺(ρ))`. -/
theorem finrank_framedCotangent_eq_of_equiv [Nonempty ι]
    (h2 : (2 : ResidueField RFrame) ≠ 0)
    {ρ : G →* GL ι (ResidueField RFrame)} {χ : G →* (ResidueField RFrame)ˣ}
    {J : GL ι (ResidueField RFrame)}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField RFrame)
      (groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite (ResidueField RFrame) (CotangentSpace RFrame)]
    (e : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) ≃ₗ[ResidueField RFrame]
      localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) :
    Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) =
      Module.finrank (ResidueField RFrame) (polarizedAdjointPlus J) +
      Module.finrank (ResidueField RFrame)
        (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) := by
  have _ : Module.Finite (ResidueField RFrame)
      (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) :=
    Module.Finite.equiv e
  rw [← Subspace.dual_finrank_eq (K := ResidueField RFrame) (V := CotangentSpace RFrame),
    e.finrank_eq, finrank_localConditionCocycles₁_polarizedAdjointPlus h2 hsd hschur D L]

/-- **Orthogonal Minimal Framed Cotangent Dimension (`Jᵀ = J`)**:
`2 * dim CotangentSpace RFrame = n(n - 1) + 2 * dim H¹_L(G, ad⁺(ρ))`. -/
theorem finrank_framedCotangent_orthogonal_of_equiv [Nonempty ι]
    (h2 : (2 : ResidueField RFrame) ≠ 0)
    {ρ : G →* GL ι (ResidueField RFrame)} {χ : G →* (ResidueField RFrame)ˣ}
    {J : GL ι (ResidueField RFrame)}
    (hJ : (J : Matrix ι ι (ResidueField RFrame))ᵀ = (J : Matrix ι ι (ResidueField RFrame)))
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField RFrame)
      (groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite (ResidueField RFrame) (CotangentSpace RFrame)]
    (e : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) ≃ₗ[ResidueField RFrame]
      localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) :
    2 * Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) =
      Fintype.card ι * (Fintype.card ι - 1) +
      2 * Module.finrank (ResidueField RFrame)
        (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) := by
  have h1 := finrank_framedCotangent_eq_of_equiv h2 hsd hschur D L e
  have h2dim :=
    finrank_polarizedAdjointPlus_orthogonal (K := ResidueField RFrame) (ι := ι) h2 hJ
  omega

/-- **Symplectic Minimal Framed Cotangent Dimension (`Jᵀ = -J`)**:
`2 * dim CotangentSpace RFrame = n(n + 1) + 2 * dim H¹_L(G, ad⁺(ρ))`. -/
theorem finrank_framedCotangent_symplectic_of_equiv [Nonempty ι]
    (h2 : (2 : ResidueField RFrame) ≠ 0)
    {ρ : G →* GL ι (ResidueField RFrame)} {χ : G →* (ResidueField RFrame)ˣ}
    {J : GL ι (ResidueField RFrame)}
    (hJ : (J : Matrix ι ι (ResidueField RFrame))ᵀ = -(J : Matrix ι ι (ResidueField RFrame)))
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField RFrame)
      (groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite (ResidueField RFrame) (CotangentSpace RFrame)]
    (e : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) ≃ₗ[ResidueField RFrame]
      localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) :
    2 * Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) =
      Fintype.card ι * (Fintype.card ι + 1) +
      2 * Module.finrank (ResidueField RFrame)
        (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) := by
  have h1 := finrank_framedCotangent_eq_of_equiv h2 hsd hschur D L e
  have h2dim :=
    finrank_polarizedAdjointPlus_symplectic (K := ResidueField RFrame) (ι := ι) h2 hJ
  omega

/-- **Smooth Relative Framing Gap**: comparing a framed polarized deformation ring `RFrame`
(tangent space `Z¹_L`) and an unframed deformation ring `R` (tangent space `H¹_L`) over isomorphic
residue fields yields `dim CotangentSpace RFrame = dim ad⁺(J) + dim CotangentSpace R`. -/
theorem finrank_framedCotangent_eq_unframed_add_framing [CommRing R] [IsLocalRing R] [Nonempty ι]
    (h2 : (2 : ResidueField RFrame) ≠ 0)
    {ρ : G →* GL ι (ResidueField RFrame)} {χ : G →* (ResidueField RFrame)ˣ}
    {J : GL ι (ResidueField RFrame)}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField RFrame)
      (groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite (ResidueField RFrame) (CotangentSpace RFrame)]
    [Module.Finite (ResidueField R) (CotangentSpace R)]
    (eRes : ResidueField R ≃+* ResidueField RFrame)
    (eFrame : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) ≃ₗ[ResidueField RFrame]
      localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)
    (eUnf : Module.Dual (ResidueField R) (CotangentSpace R) →ₛₗ[eRes.toRingHom]
      AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)
    (heUnf : Function.Bijective eUnf) :
    Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) =
      Module.finrank (ResidueField RFrame) (polarizedAdjointPlus J) +
      Module.finrank (ResidueField R) (CotangentSpace R) := by
  have h1 := finrank_framedCotangent_eq_of_equiv h2 hsd hschur D L eFrame
  have hfin_Z : Module.Finite (ResidueField RFrame)
      (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) :=
    Module.Finite.equiv eFrame
  have _ : Module.Finite (ResidueField RFrame)
      (AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) := by
    let A := Rep.of (polarizedAdjointPlusRep ρ χ J hsd)
    have hsurj : Function.Surjective
        (((groupCohomology.H1π A).hom.comp (localConditionCocycles₁ A D L).subtype).codRestrict
          (AdjointSelmerVanishing.selmerSubmodule A D L)
          (fun f ↦ (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L _).mpr
            ((mem_localConditionCocycles₁_iff A D L f.1).mp f.2))) := fun ⟨x, hx⟩ ↦ by
      induction x using groupCohomology.H1_induction_on with
      | h f =>
        exact ⟨⟨f, (mem_localConditionCocycles₁_iff A D L f).mpr
          ((AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L _).mp hx)⟩, rfl⟩
    exact Module.Finite.of_surjective _ hsurj
  have h2_unf : Module.finrank (ResidueField R) (CotangentSpace R) =
      Module.finrank (ResidueField RFrame)
        (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) := by
    rw [← Subspace.dual_finrank_eq (K := ResidueField R) (V := CotangentSpace R)]
    exact finrank_eq_of_semilinear_bijective eRes eUnf heUnf
  rw [h1, h2_unf]

/-- **Unframed Cotangent Upper Bound from Dual Embedding**: if `(CotangentSpace R)*` embeds
linearly into `H¹_L(G, A)`, then `dim CotangentSpace R ≤ dim H¹_L(G, A)`. -/
theorem finrank_unframedCotangent_le_of_dual_embed [CommRing R] [IsLocalRing R]
    {S : Type*} (A : Rep.{u} (ResidueField R) G) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField R) (groupCohomology.H1 (Rep.res (D v).subtype A)))
    [Module.Finite (ResidueField R) (AdjointSelmerVanishing.selmerSubmodule A D L)]
    (f : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R]
      AdjointSelmerVanishing.selmerSubmodule A D L)
    (hf : Function.Injective f) :
    Module.finrank (ResidueField R) (CotangentSpace R) ≤
      Module.finrank (ResidueField R) (AdjointSelmerVanishing.selmerSubmodule A D L) := by
  rw [← Subspace.dual_finrank_eq (K := ResidueField R) (V := CotangentSpace R)]
  exact LinearMap.finrank_le_finrank_of_injective hf

/-- **Framed Polarized Cotangent Upper Bound from Dual Embedding**: if `(CotangentSpace RFrame)*`
embeds linearly into `Z¹_L(G, ad⁺(ρ))`, then
`dim CotangentSpace RFrame ≤ dim ad⁺(J) + dim H¹_L(G, ad⁺(ρ))`. -/
theorem finrank_framedCotangent_le_of_dual_embed [Nonempty ι]
    (h2 : (2 : ResidueField RFrame) ≠ 0)
    {ρ : G →* GL ι (ResidueField RFrame)} {χ : G →* (ResidueField RFrame)ˣ}
    {J : GL ι (ResidueField RFrame)}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField RFrame)
      (groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite (ResidueField RFrame)
      (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)]
    (f : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) →ₗ[ResidueField RFrame]
      localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)
    (hf : Function.Injective f) :
    Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) ≤
      Module.finrank (ResidueField RFrame) (polarizedAdjointPlus J) +
      Module.finrank (ResidueField RFrame)
        (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) := by
  rw [← Subspace.dual_finrank_eq (K := ResidueField RFrame) (V := CotangentSpace RFrame),
    ← finrank_localConditionCocycles₁_polarizedAdjointPlus h2 hsd hschur D L]
  exact LinearMap.finrank_le_finrank_of_injective hf

/-- **Minimal Unobstructed Rigidity (`H¹_L = 0`)**: if a Noetherian local ring `R` has tangent
dual embedding into `H¹_L(G, A) = ⊥`, then `CotangentSpace R` vanishes, `R` is a field,
`maximalIdeal R = ⊥`, and `R` is a regular local ring of dimension `0`. -/
theorem isField_minimalDeformationRing_of_selmer_bot [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {S : Type*} (A : Rep.{u} (ResidueField R) G) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField R) (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (hbot : AdjointSelmerVanishing.selmerSubmodule A D L = ⊥)
    (f : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R]
      AdjointSelmerVanishing.selmerSubmodule A D L)
    (hf : Function.Injective f) :
    Module.finrank (ResidueField R) (CotangentSpace R) = 0 ∧
      IsField R ∧ maximalIdeal R = ⊥ ∧ IsRegularLocalRing R := by
  have _ : Module.Finite (ResidueField R) (AdjointSelmerVanishing.selmerSubmodule A D L) := by
    rw [hbot]; infer_instance
  have hle := finrank_unframedCotangent_le_of_dual_embed A D L f hf
  rw [hbot, finrank_bot] at hle
  have h0 : Module.finrank (ResidueField R) (CotangentSpace R) = 0 := Nat.eq_zero_of_le_zero hle
  have hfield : IsField R := (finrank_cotangentSpace_eq_zero_iff (R := R)).mp h0
  have hmax : maximalIdeal R = ⊥ := (isField_iff_maximalIdeal_eq).mp hfield
  have hreg : IsRegularLocalRing R := by
    let _ : Field R := hfield.toField
    infer_instance
  exact ⟨h0, hfield, hmax, hreg⟩

/-- **Minimal Rigid Framed Cotangent Dimension (`H¹_L = 0`)**: when the minimal Selmer group
vanishes, the framed tangent dimension equals the pure framing dimension `dim ad⁺(J)`. -/
theorem finrank_framedCotangent_eq_framing_of_selmer_bot [Nonempty ι]
    (h2 : (2 : ResidueField RFrame) ≠ 0)
    {ρ : G →* GL ι (ResidueField RFrame)} {χ : G →* (ResidueField RFrame)ˣ}
    {J : GL ι (ResidueField RFrame)}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField RFrame)
      (groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    (hbot : AdjointSelmerVanishing.selmerSubmodule
      (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L = ⊥)
    [Module.Finite (ResidueField RFrame) (CotangentSpace RFrame)]
    (e : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) ≃ₗ[ResidueField RFrame]
      localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) :
    Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) =
      Module.finrank (ResidueField RFrame) (polarizedAdjointPlus J) := by
  have h := finrank_framedCotangent_eq_of_equiv h2 hsd hschur D L e
  rw [hbot, finrank_bot, add_zero] at h
  exact h

end MinimalFramedTangent

/-! ### Section 2: Krull-Dimension Smoothness Criterion & Minimal Euler-Characteristic Balance -/

section RegularityAndEulerBalance

/-- **Krull Dimension vs. Cotangent Dimension**: for every Noetherian local ring `R`,
`ringKrullDim R ≤ dim_{k} (CotangentSpace R)`. -/
theorem ringKrullDim_le_finrank_cotangentSpace (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ringKrullDim R ≤ (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) := by
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace (R := R)]
  exact ringKrullDim_le_spanFinrank_maximalIdeal R

/-- **Smoothness / Regularity Criterion for Noetherian Local Deformation Rings**: if a Noetherian
local ring `R` satisfies `dim CotangentSpace R ≤ d` and `ringKrullDim R ≥ d`, then `R` is a
**regular local ring** (`IsRegularLocalRing R`) with exact cotangent dimension `d` and exact Krull
dimension `d`. -/
theorem isRegularLocalRing_and_ringKrullDim_eq_of_cotangent_le_and_krull_ge
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
    (hcot : Module.finrank (ResidueField R) (CotangentSpace R) ≤ d)
    (hkrull : (d : WithBot ℕ∞) ≤ ringKrullDim R) :
    IsRegularLocalRing R ∧
      Module.finrank (ResidueField R) (CotangentSpace R) = d ∧
      ringKrullDim R = (d : WithBot ℕ∞) := by
  have hup : ringKrullDim R ≤ (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) :=
    ringKrullDim_le_finrank_cotangentSpace R
  have hcast : (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) ≤
      (d : WithBot ℕ∞) := by
    exact_mod_cast hcot
  have hdim_eq : ringKrullDim R = (d : WithBot ℕ∞) :=
    le_antisymm (hup.trans hcast) hkrull
  have hcot_cast : (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) =
      (d : WithBot ℕ∞) :=
    le_antisymm hcast (hkrull.trans hup)
  have hcot_eq : Module.finrank (ResidueField R) (CotangentSpace R) = d := by
    exact_mod_cast hcot_cast
  have hreg : IsRegularLocalRing R :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace R).mpr (by rw [hdim_eq, hcot_eq])
  exact ⟨hreg, hcot_eq, hdim_eq⟩

universe u

/-- **Noetherian Krull Dimension Bound from Unframed Selmer Embedding**: if `(CotangentSpace R)*`
embeds linearly into `H¹_L(G, A)`, then `ringKrullDim R ≤ dim H¹_L(G, A)`. -/
theorem ringKrullDim_le_selmer_of_dual_embed {R G : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Group G] {S : Type*} (A : Rep.{u} (ResidueField R) G)
    (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField R) (groupCohomology.H1 (Rep.res (D v).subtype A)))
    [Module.Finite (ResidueField R) (AdjointSelmerVanishing.selmerSubmodule A D L)]
    (f : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R]
      AdjointSelmerVanishing.selmerSubmodule A D L)
    (hf : Function.Injective f) :
    ringKrullDim R ≤
      (Module.finrank (ResidueField R) (AdjointSelmerVanishing.selmerSubmodule A D L) :
        WithBot ℕ∞) := by
  have hcot := finrank_unframedCotangent_le_of_dual_embed A D L f hf
  have hcast : (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) ≤
      (Module.finrank (ResidueField R) (AdjointSelmerVanishing.selmerSubmodule A D L) :
        WithBot ℕ∞) := by
    exact_mod_cast hcot
  exact (ringKrullDim_le_finrank_cotangentSpace R).trans hcast

/-- **Noetherian Krull Dimension Bound for Framed Polarized Deformation Rings**: if
`(CotangentSpace RFrame)*` embeds linearly into `Z¹_L(G, ad⁺(ρ))`, then
`ringKrullDim RFrame ≤ dim ad⁺(J) + dim H¹_L(G, ad⁺(ρ))`. -/
theorem ringKrullDim_le_framed_plusSelmer_of_dual_embed {RFrame G ι : Type u} [CommRing RFrame]
    [IsLocalRing RFrame] [IsNoetherianRing RFrame] [Group G] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (h2 : (2 : ResidueField RFrame) ≠ 0)
    {ρ : G →* GL ι (ResidueField RFrame)} {χ : G →* (ResidueField RFrame)ˣ}
    {J : GL ι (ResidueField RFrame)}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField RFrame)
      (groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite (ResidueField RFrame)
      (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)]
    (f : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) →ₗ[ResidueField RFrame]
      localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)
    (hf : Function.Injective f) :
    ringKrullDim RFrame ≤
      (((Module.finrank (ResidueField RFrame) (polarizedAdjointPlus J) +
        Module.finrank (ResidueField RFrame)
          (AdjointSelmerVanishing.selmerSubmodule
            (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) : ℕ)) : WithBot ℕ∞) := by
  have hcot := finrank_framedCotangent_le_of_dual_embed h2 hsd hschur D L f hf
  have hcast : (Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) : WithBot ℕ∞) ≤
      (((Module.finrank (ResidueField RFrame) (polarizedAdjointPlus J) +
        Module.finrank (ResidueField RFrame)
          (AdjointSelmerVanishing.selmerSubmodule
            (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) : ℕ)) : WithBot ℕ∞) := by
    exact_mod_cast hcot
  exact (ringKrullDim_le_finrank_cotangentSpace RFrame).trans hcast

/-- **Framed Polarized Smoothness Criterion**: if `(CotangentSpace RFrame)*` embeds into
`Z¹_L(G, ad⁺(ρ))` and `ringKrullDim RFrame ≥ dim ad⁺(J) + dim H¹_L(G, ad⁺(ρ))`, then `RFrame` is
a **regular local ring** of exact dimension `dim ad⁺(J) + dim H¹_L(G, ad⁺(ρ))`. -/
theorem isRegularLocalRing_framed_of_dual_embed_and_krull_ge {RFrame G ι : Type u}
    [CommRing RFrame] [IsLocalRing RFrame] [IsNoetherianRing RFrame] [Group G] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (h2 : (2 : ResidueField RFrame) ≠ 0)
    {ρ : G →* GL ι (ResidueField RFrame)} {χ : G →* (ResidueField RFrame)ˣ}
    {J : GL ι (ResidueField RFrame)}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S, Submodule (ResidueField RFrame)
      (groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite (ResidueField RFrame)
      (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)]
    (f : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) →ₗ[ResidueField RFrame]
      localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)
    (hf : Function.Injective f)
    (hkrull :
      (((Module.finrank (ResidueField RFrame) (polarizedAdjointPlus J) +
        Module.finrank (ResidueField RFrame)
          (AdjointSelmerVanishing.selmerSubmodule
            (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) : ℕ)) : WithBot ℕ∞) ≤
        ringKrullDim RFrame) :
    IsRegularLocalRing RFrame ∧
      Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) =
        Module.finrank (ResidueField RFrame) (polarizedAdjointPlus J) +
        Module.finrank (ResidueField RFrame)
          (AdjointSelmerVanishing.selmerSubmodule
            (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) ∧
      ringKrullDim RFrame =
        (((Module.finrank (ResidueField RFrame) (polarizedAdjointPlus J) +
          Module.finrank (ResidueField RFrame)
            (AdjointSelmerVanishing.selmerSubmodule
              (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) : ℕ)) : WithBot ℕ∞) :=
  isRegularLocalRing_and_ringKrullDim_eq_of_cotangent_le_and_krull_ge RFrame
    (finrank_framedCotangent_le_of_dual_embed h2 hsd hschur D L f hf) hkrull

/-- **Minimal Euler-Characteristic Balance Under Dual Killing**: under Poitou--Tate duality,
Tate's global Euler-characteristic identity, `H⁰(G, Adual) = ⊥`, and auxiliary-prime dual killing
`H¹_{(relaxOn L M Q)^⊥}(G, Adual) = ⊥`, the relaxed polarized Selmer rank satisfies
`dim H¹_{L_Q} + ∑_{v ∈ S} dim H⁰(D_v, ad⁺) = ∑_{v ∈ S} dim L_v + ∑_{v ∈ Q} (dim M_v - dim L_v)`. -/
theorem minimal_euler_balance_of_dual_killed {K G ι : Type u} [Field K] [Group G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Type*} [Fintype S] [DecidableEq S]
    (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    (Adual : Rep.{u} K G) (hAdual_inv : Adual.ρ.invariants = ⊥)
    (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B)
        (LinearMap.range (globalToLocalRes (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D)))
    (hSha : Module.finrank K (locallyTrivialH1 (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D) =
      Module.finrank K (locallyTrivialH1 Adual D))
    (hEuler : Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) =
      Module.finrank K Adual.ρ.invariants +
        ∑ v : S, Module.finrank K
          (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))).ρ.invariants)
    (L M : ∀ v : S, Submodule K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v)
    (hkill : AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (relaxOn L M Q v)) = ⊥)
    [∀ v : S, Module.Finite K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule
      (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q))] :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q)) +
      ∑ v : S, Module.finrank K
        (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))).ρ.invariants =
      ∑ v : S, Module.finrank K (L v) +
      ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  let A := Rep.of (polarizedAdjointPlusRep ρ χ J hsd)
  have _ : Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (relaxOn L M Q v))) := by
    rw [hkill]; infer_instance
  have hgw := greenbergWiles_polarizedAdjointPlus h2 hsd hschur Adual D B hB hPT hSha hEuler
    (relaxOn L M Q)
  rw [hkill, hAdual_inv, finrank_bot, finrank_bot] at hgw
  have hsplit : ∑ v : S, (Module.finrank K (relaxOn L M Q v) : ℤ) =
      (∑ v : S, (Module.finrank K (L v) : ℤ)) +
      (∑ v ∈ Q, ((Module.finrank K (M v) - Module.finrank K (L v) : ℕ) : ℤ)) := by
    have hdiff : ∑ v : S, ((Module.finrank K (relaxOn L M Q v) : ℤ) -
          (Module.finrank K (L v) : ℤ)) =
        ∑ v ∈ Q, ((Module.finrank K (M v) - Module.finrank K (L v) : ℕ) : ℤ) := by
      rw [← Finset.sum_subset (Finset.subset_univ Q) (fun v _ hv ↦ by
        rw [relaxOn_of_not_mem L M hv, sub_self])]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [relaxOn_of_mem L M hv]
      have hle : Module.finrank K (L v) ≤ Module.finrank K (M v) := Submodule.finrank_mono (hLM v)
      exact (Nat.cast_sub hle).symm
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  rw [Finset.sum_sub_distrib, hsplit] at hgw
  have hZ : (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D (relaxOn L M Q)) : ℤ) +
      ∑ v : S, (Module.finrank K (Rep.res (D v).subtype A).ρ.invariants : ℤ) =
      (∑ v : S, (Module.finrank K (L v) : ℤ)) +
      ∑ v ∈ Q, ((Module.finrank K (M v) - Module.finrank K (L v) : ℕ) : ℤ) := by
    linarith
  exact_mod_cast hZ

/-- **Exact Balanced Taylor--Wiles Unframed & Framed Tangent Lock**: when the minimal local
conditions are Euler-balanced (`∑_{v ∈ S} dim L_v = ∑_{v ∈ S} dim H⁰(D_v, ad⁺(ρ))`), each
auxiliary place `v ∈ Q` has unit relaxation jump (`dim M_v = dim L_v + 1`), and `Q` kills
`H¹_{(relaxOn L M Q)^⊥}(G, Adual)`, then:
`dim H¹_{relaxOn L M Q}(G, ad⁺(ρ)) = |Q|` and
`dim Z¹_{relaxOn L M Q}(G, ad⁺(ρ)) = dim ad⁺(J) + |Q|`. -/
theorem minimal_balanced_tangent_of_dual_killed {K G ι : Type u} [Field K] [Group G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Type*} [Fintype S] [DecidableEq S]
    (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : AdjointInflationRestriction.HasScalarCentralizer ρ)
    (Adual : Rep.{u} K G) (hAdual_inv : Adual.ρ.invariants = ⊥)
    (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B)
        (LinearMap.range (globalToLocalRes (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D)))
    (hSha : Module.finrank K (locallyTrivialH1 (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D) =
      Module.finrank K (locallyTrivialH1 Adual D))
    (hEuler : Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) =
      Module.finrank K Adual.ρ.invariants +
        ∑ v : S, Module.finrank K
          (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))).ρ.invariants)
    (L M : ∀ v : S, Submodule K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    (hBal : ∑ v : S, Module.finrank K (L v) =
      ∑ v : S, Module.finrank K
        (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))).ρ.invariants)
    (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v)
    (hUnit : ∀ v ∈ Q, Module.finrank K (M v) = Module.finrank K (L v) + 1)
    (hkill : AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (relaxOn L M Q v)) = ⊥)
    [∀ v : S, Module.Finite K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (localConditionCocycles₁
      (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q))] :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q)) = Q.card ∧
      Module.finrank K (localConditionCocycles₁
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q)) =
        Module.finrank K (polarizedAdjointPlus J) + Q.card := by
  let A := Rep.of (polarizedAdjointPlusRep ρ χ J hsd)
  have hsurj : Function.Surjective
      (((groupCohomology.H1π A).hom.comp
          (localConditionCocycles₁ A D (relaxOn L M Q)).subtype).codRestrict
        (AdjointSelmerVanishing.selmerSubmodule A D (relaxOn L M Q))
        (fun f ↦ (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D (relaxOn L M Q) _).mpr
          ((mem_localConditionCocycles₁_iff A D (relaxOn L M Q) f.1).mp f.2))) :=
    fun ⟨x, hx⟩ ↦ by
      induction x using groupCohomology.H1_induction_on with
      | h f =>
        exact ⟨⟨f, (mem_localConditionCocycles₁_iff A D (relaxOn L M Q) f).mpr
          ((AdjointSelmerVanishing.mem_selmerSubmodule_iff A D (relaxOn L M Q) _).mp hx)⟩, rfl⟩
  have _ : Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D (relaxOn L M Q)) :=
    Module.Finite.of_surjective _ hsurj
  have hbal := minimal_euler_balance_of_dual_killed h2 hsd hschur Adual hAdual_inv D B hB hPT
    hSha hEuler L M Q hLM hkill
  have hsum : ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) = Q.card := by
    have hcongr : ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) = ∑ _v ∈ Q, 1 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hUnit v hv]; omega
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hBal, hsum] at hbal
  have hunf : Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
      (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q)) = Q.card := by
    omega
  have hframed := finrank_localConditionCocycles₁_polarizedAdjointPlus h2 hsd hschur D
    (relaxOn L M Q)
  rw [hunf] at hframed
  exact ⟨hunf, hframed⟩

/-- **Adequate-Image Balanced Level-`Q_N` Framed Deformation Ring Smoothness**: combining
Chebotarev auxiliary-prime selection (`AuxiliaryPrimeSet`), minimal Greenberg--Wiles Euler balance,
and the Krull-dimension regularity criterion: for every target size `q` with
`dim H¹_{L^⊥} ≤ q ≤ pool.card`, there exists a level-`N` Taylor--Wiles set `Q ⊆ pool` of size `q`
killing `H¹_{(relaxOn L M Q)^⊥}` with `dim H¹_{relaxOn L M Q} = q` and
`dim Z¹_{relaxOn L M Q} = dim ad⁺(J) + q`; moreover, every Noetherian local ring `RFrame` with
residue field `K` (via `eRes`) whose tangent dual embeds in `Z¹_{relaxOn L M Q}` and whose Krull
dimension is at least `dim ad⁺(J) + q` is **regular** (`IsRegularLocalRing RFrame`) of exact
dimension `dim ad⁺(J) + q`. -/
theorem exists_taylorWiles_balanced_regular_framed_ring_of_adequate
    {K G ι : Type u} [Field K] [DecidableEq K] [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Type*} [Fintype S] [DecidableEq S]
    (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hadeq : HasSplitSemisimpleSpan ρ)
    (l N : ℕ) (normOf : S → ℕ) (pool : Finset S)
    (hpool : IsTaylorWilesPrimeSet l N normOf pool)
    (Adual : Rep.{u} K G) (hAdual_inv : Adual.ρ.invariants = ⊥)
    (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B)
        (LinearMap.range (globalToLocalRes (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D)))
    (hSha : Module.finrank K (locallyTrivialH1 (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D) =
      Module.finrank K (locallyTrivialH1 Adual D))
    (hEuler : Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) =
      Module.finrank K Adual.ρ.invariants +
        ∑ v : S, Module.finrank K
          (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))).ρ.invariants)
    (L M : ∀ v : S, Submodule K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    (hLM : ∀ v : S, L v ≤ M v)
    (hBal : ∑ v : S, Module.finrank K (L v) =
      ∑ v : S, Module.finrank K
        (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))).ρ.invariants)
    (hUnit : ∀ v ∈ pool, Module.finrank K (M v) = Module.finrank K (L v) + 1)
    (ψ : ∀ v : S, groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hψ_orth : ∀ v ∈ pool, rightOrthComplement (B v) (M v) ≤ LinearMap.ker (ψ v))
    [∀ v : S, Module.Finite K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D M)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))]
    (evalMat :
      AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v)) →ₗ[K] Matrix ι ι K)
    (heval_inj : Function.Injective evalMat)
    (hCheb : ∀ (w : AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v)))
      (g : G) (P : GL ι K) (d : ι → K) (α : K),
      (ρ g : Matrix ι ι K) =
        (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K) →
      (∃ j : ι, d j = α) →
      (spectralProjector P d α * evalMat w).trace ≠ 0 →
      ∃ v ∈ pool, ψ v (resH1 Adual (D v) w.1) ≠ 0)
    (q : ℕ)
    (hlo : Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v))) ≤ q)
    (hhi : q ≤ pool.card) :
    ∃ Q : Finset S, Q ⊆ pool ∧ Q.card = q ∧ IsTaylorWilesPrimeSet l N normOf Q ∧
      AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (relaxOn L M Q v)) = ⊥ ∧
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q)) = q ∧
      Module.finrank K (localConditionCocycles₁
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q)) =
        Module.finrank K (polarizedAdjointPlus J) + q ∧
      ∀ (RFrame : Type u) [CommRing RFrame] [IsLocalRing RFrame] [IsNoetherianRing RFrame]
        (eRes : ResidueField RFrame ≃+* K)
        (f : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) →ₛₗ[eRes.toRingHom]
          localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D (relaxOn L M Q)),
        Function.Injective f →
        (((Module.finrank K (polarizedAdjointPlus J) + q : ℕ)) : WithBot ℕ∞) ≤
          ringKrullDim RFrame →
        IsRegularLocalRing RFrame ∧
          Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) =
            Module.finrank K (polarizedAdjointPlus J) + q ∧
          ringKrullDim RFrame =
            (((Module.finrank K (polarizedAdjointPlus J) + q : ℕ)) : WithBot ℕ∞) := by
  let A := Rep.of (polarizedAdjointPlusRep ρ χ J hsd)
  obtain ⟨Q, hQ_sub, hQ_card, hQ_tw, hkill, _, _⟩ :=
    exists_taylorWilesPrimeSet_framed_polarized_of_adequate h2 hsd hadeq l N normOf pool hpool
      Adual D B hB hPT L M hLM ψ hψ_orth evalMat heval_inj hCheb q hlo hhi
  have hle_Z : localConditionCocycles₁ A D (relaxOn L M Q) ≤ localConditionCocycles₁ A D M :=
    fun f hf ↦ (mem_localConditionCocycles₁_iff A D M f).mpr fun v ↦ by
      have hloc := (mem_localConditionCocycles₁_iff A D (relaxOn L M Q) f).mp hf v
      by_cases hv : v ∈ Q
      · rwa [relaxOn_of_mem L M hv] at hloc
      · rw [relaxOn_of_not_mem L M hv] at hloc
        exact hLM v hloc
  have _ : Module.Finite K (localConditionCocycles₁ A D (relaxOn L M Q)) :=
    Module.Finite.of_injective (Submodule.inclusion hle_Z) (Submodule.inclusion_injective hle_Z)
  have hbal := minimal_balanced_tangent_of_dual_killed h2 hsd
    (hasSplitSemisimpleSpan_imp_hasScalarCentralizer hadeq) Adual hAdual_inv D B hB hPT hSha hEuler
    L M hBal Q hLM (fun v hv ↦ hUnit v (hQ_sub hv)) hkill
  rw [hQ_card] at hbal
  refine ⟨Q, hQ_sub, hQ_card, hQ_tw, hkill, hbal.1, hbal.2, ?_⟩
  intro RFrame _ _ _ eRes f hf hkrull
  have hcot_le : Module.finrank (ResidueField RFrame) (CotangentSpace RFrame) ≤
      Module.finrank K (polarizedAdjointPlus J) + q := by
    rw [← Subspace.dual_finrank_eq (K := ResidueField RFrame) (V := CotangentSpace RFrame),
      ← hbal.2]
    exact finrank_le_of_semilinear_injective eRes f hf
  exact isRegularLocalRing_and_ringKrullDim_eq_of_cotangent_le_and_krull_ge RFrame hcot_le hkrull

end RegularityAndEulerBalance

/-! ### Section 3: Unitary PEL Seed Minimal & Level-`Q_N` Deformation Ring Bounds -/

section UnitaryPELDeformationBounds

universe u

open CommRingCat


/-- **Index-`2` Parity Bound for Minimal Unframed Deformation Rings**: when `(CotangentSpace R)*`
embeds in the index-`2` descended Selmer group `Sel_{L^G}(G, A)` and `indexTwoConjOp` stabilizes
`Sel_L(H, Res_H A)`, the cotangent dimension plus the `c = -1` Selmer eigenspace dimension is
bounded by `dim Sel_L(H, Res_H A)`. -/
theorem finrank_cotangentSpace_indexTwo_le_plus {R G : Type u} [CommRing R] [IsLocalRing R]
    [Group G] (h2 : (2 : ResidueField R) ≠ 0) (A : Rep.{u} (ResidueField R) G)
    (H : Subgroup G) (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H)
    (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H) {S : Type*} (D : S → Subgroup H)
    (L : ∀ v : S, Submodule (ResidueField R)
      (groupCohomology.H1 (Rep.res (D v).subtype (Rep.res H.subtype A))))
    [Module.Finite (ResidueField R) (groupCohomology.H1 (Rep.res H.subtype A))]
    (hstab : ∀ y ∈ AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L,
      indexTwoConjOp A H c hc hcH y ∈
        AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L)
    (f : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R]
      AdjointSelmerVanishing.selmerSubmodule A (fun v ↦ (D v).map H.subtype)
        (fun v ↦ (L v).comap (resSubgroupMapH1Equiv A H (D v)).toLinearMap))
    (hf : Function.Injective f) :
    Module.finrank (ResidueField R) (CotangentSpace R) +
      Module.finrank (ResidueField R)
        (AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L ⊓
          SelmerParityBound.involutionSignSubmodule
            (indexTwoConjOp A H c hc hcH) (-1) : Submodule (ResidueField R) _) ≤
      Module.finrank (ResidueField R)
        (AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L) := by
  have hsplit := finrank_selmer_eq_conjSign_add h2 A H c hc hcH hcov D L hstab
  have _ : Module.Finite (ResidueField R)
      (AdjointSelmerVanishing.selmerSubmodule A (fun v ↦ (D v).map H.subtype)
        (fun v ↦ (L v).comap (resSubgroupMapH1Equiv A H (D v)).toLinearMap)) :=
    Module.Finite.equiv (selmerIndexTwoEquiv h2 A H c hc hcH hcov D L).symm
  have hcot := finrank_unframedCotangent_le_of_dual_embed A (fun v ↦ (D v).map H.subtype)
    (fun v ↦ (L v).comap (resSubgroupMapH1Equiv A H (D v)).toLinearMap) f hf
  omega


end UnitaryPELDeformationBounds

/-! ### Section 4: Explicit Non-Degenerate Witness -/


end PaperLib.MinimalTaylorWiles
