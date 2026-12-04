module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedLocalPairing
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SelmerParityBound

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polarized Deformation Tangent Spaces, Index-2 Parity, and Auxiliary-Prime Selmer Control

Canonical textbook theory of local-condition polarized first-order Galois deformation tangent
spaces, odd-characteristic index-`2` Hochschild--Serre `c`-parity decompositions, and auxiliary-
prime (Taylor--Wiles) Selmer growth and dual-killing control built on
`PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedLocalPairing` (Wiles 1995,
Taylor--Wiles 1995, Clozel--Harris--Taylor 2008, Bellaïche--Chenevier 2009), proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Local-Condition Polarized Deformation Tangent Space & Exact Framed/Unframed Dimensions**:
   * Local-condition 1-cocycle module `localConditionCocycles₁`, constrained polarized deformations
     `ConstrainedPolarizedDeformation`, exact bijections onto `Z¹_L(G, ad⁺(ρ))` and
     `H¹_L(G, ad⁺(ρ))`, and exact framed-vs-unframed tangent dimension identities
     `dim Z¹_L = dim B¹ + dim H¹_L = dim ad⁺(J) + dim H¹_L` (with explicit orthogonal
     `n(n - 1)/2` and symplectic `n(n + 1)/2` specializations).
2. **Exact Index-`2` Hochschild--Serre `c`-Parity Identification**:
   * Odd-characteristic isomorphism `resH1IndexTwoEquiv : H¹(G, A) ≃ₗ[K] H¹(H, Res_H A)^{c=+1}`
     for arbitrary `A : Rep K G` (including the Clozel--Harris--Taylor `c`-twisted supergroup
     adjoint representation `polarizedAdjointFullRep`), together with exact Selmer parity splitting
     and identification `Sel_{L^G}(G, A) ≃ₗ[K] Sel_L(H, Res_H A) ⊓ H¹(H, Res_H A)^{c=+1}`.
3. **Auxiliary-Prime (Taylor--Wiles) Selmer Growth, Dual Killing & Separating-Subgroup Bounds**:
   * Unconditional auxiliary-prime Selmer growth and dual-drop upper bounds on `Q ⊆ S`, exact
     Poitou--Tate auxiliary-prime balance, the Taylor--Wiles dual-killing tangent dimension
     formula, the dual-spanning functional killing theorem, the two-sided separating-subgroup
     dimension sandwich, the framed polarized deformation tangent formula under dual killing, and
     an explicit `Sp₂(ℚ)` non-vacuity witness.

## Main definitions

* `localConditionCocycles₁`, `ConstrainedPolarizedDeformation`,
  `constrainedPolarizedDeformationEquivCocycles₁`, `constrainedPolarizedDeformationQuotEquivSelmer`:
  local-condition 1-cocycles, constrained polarized deformations, and canonical tangent-space
  bijections onto polarized Selmer subspaces.
* `indexTwoConjOp`, `resH1IndexTwoEquiv`, `resSubgroupMapH1Equiv`, `selmerIndexTwoEquiv`:
  odd-characteristic index-`2` conjugation involution and restriction equivalences onto
  `c`-invariant cohomology and Selmer eigenspaces.

## Main results

* `finrank_localConditionCocycles₁_eq`, `finrank_localConditionCocycles₁_polarizedAdjointPlus`,
  `finrank_localConditionCocycles₁_polarizedAdjointPlus_orthogonal`,
  `finrank_localConditionCocycles₁_polarizedAdjointPlus_symplectic`: framed and unframed polarized
  deformation tangent dimension formulas.
* `normal_of_index_two_involution`, `indexTwoConjOp_comp_self`, `indexTwoConjOp_resH1`,
  `finrank_H1_indexTwo_eq_plus`, `finrank_H1_polarizedAdjointFullRep_eq_plus`,
  `finrank_selmer_indexTwo_eq_plus`, `finrank_selmer_eq_conjSign_add`: index-`2` `c`-parity
  decompositions for arbitrary and `c`-twisted polarized adjoint representations and Selmer spaces.
* `finrank_selmerSubmodule_relax_le`, `finrank_selmerSubmodule_tighten_sub_le`,
  `greenbergWiles_auxiliary_primes_shift`, `finrank_selmerSubmodule_of_dual_killed`,
  `finrank_selmerSubmodule_of_dual_spanning_functionals`,
  `card_le_finrank_selmerSubmodule_relax_of_separating_subgroups`,
  `finrank_localConditionCocycles₁_polarizedAdjointPlus_of_dual_killed`: auxiliary-prime growth
  bounds, Taylor--Wiles dual-killing tangent formulas, and separating-subgroup dimension bounds.

## References

* A. Wiles, *Modular elliptic curves and Fermat's last theorem*, Ann. of Math. (2) **141** (1995),
  no. 3, 443--551, doi:10.2307/2118559, MR1333035.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), no. 3, 553--572, doi:10.2307/2118560, MR1333036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
-/

public section

noncomputable section

namespace PaperLib.PolarizedDeformationTangent

open CategoryTheory Matrix Module Submodule
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
open PaperLib.ResidualTangentParity PaperLib.AdjointInflationRestriction
open PaperLib.AdjointSelmerVanishing PaperLib.PolarizedLocalPairing

/-! ### Section 1: Local-Condition Polarized Deformation Tangent Spaces -/

section LocalConditionTangentSpace

universe u

variable {k G : Type u} [CommRing k] [Group G]

private lemma resH1_eq_map (A : Rep.{u} k G) (H : Subgroup G) (x : groupCohomology.H1 A) :
    resH1 A H x = groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x := by
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    rw [resH1_H1π, groupCohomology.H1π_comp_map_apply]
    congr 1

/-- **Local-Condition 1-Cocycle Submodule `Z¹_L(G, A)`**: 1-cocycles whose cohomology class lies in
`AdjointSelmerVanishing.selmerSubmodule A D L`. -/
def localConditionCocycles₁ {S : Type*} (A : Rep.{u} k G) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule k (groupCohomology.H1 (Rep.res (D v).subtype A))) :
    Submodule k (groupCohomology.cocycles₁ A) :=
  (AdjointSelmerVanishing.selmerSubmodule A D L).comap (groupCohomology.H1π A).hom

/-- Membership criterion for `localConditionCocycles₁ A D L`. -/
lemma mem_localConditionCocycles₁_iff {S : Type*} (A : Rep.{u} k G) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule k (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (f : groupCohomology.cocycles₁ A) :
    f ∈ localConditionCocycles₁ A D L ↔
      ∀ v : S, resH1 A (D v) (groupCohomology.H1π A f) ∈ L v := by
  simp [localConditionCocycles₁, AdjointSelmerVanishing.mem_selmerSubmodule_iff]

/-- **Framed-vs-Unframed Local-Condition Tangent Dimension Identity**: over a field `K`,
`dim Z¹_L(G, A) = dim B¹(G, A) + dim H¹_L(G, A)`. -/
theorem finrank_localConditionCocycles₁_eq {K : Type u} [Field K] {S : Type*}
    (A : Rep.{u} K G) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    [Module.Finite K (localConditionCocycles₁ A D L)] :
    Module.finrank K (localConditionCocycles₁ A D L) =
      Module.finrank K (groupCohomology.coboundaries₁ A) +
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) := by
  let πL : localConditionCocycles₁ A D L →ₗ[K] AdjointSelmerVanishing.selmerSubmodule A D L :=
    ((groupCohomology.H1π A).hom.comp (localConditionCocycles₁ A D L).subtype).codRestrict
      (AdjointSelmerVanishing.selmerSubmodule A D L) (fun f ↦ f.2)
  have hsurj : LinearMap.range πL = ⊤ := eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ by
    induction x using groupCohomology.H1_induction_on with
    | h f => exact ⟨⟨f, hx⟩, rfl⟩
  have hker_equiv : LinearMap.ker πL ≃ₗ[K] groupCohomology.coboundaries₁ A :=
    { toFun := fun f ↦ ⟨f.1.1.1, by
        have h0 : groupCohomology.H1π A f.1.1 = 0 :=
          congrArg Subtype.val ((LinearMap.mem_ker).mp f.2)
        exact (groupCohomology.H1π_eq_zero_iff f.1.1).mp h0⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun b ↦
        let f : groupCohomology.cocycles₁ A :=
          ⟨b.1, groupCohomology.coboundaries₁_le_cocycles₁ A b.2⟩
        have hf0 : groupCohomology.H1π A f = 0 := (groupCohomology.H1π_eq_zero_iff f).mpr b.2
        have hfL : f ∈ localConditionCocycles₁ A D L := by
          change groupCohomology.H1π A f ∈ AdjointSelmerVanishing.selmerSubmodule A D L
          rw [hf0]; exact Submodule.zero_mem _
        ⟨⟨f, hfL⟩, by rw [LinearMap.mem_ker]; exact Subtype.ext hf0⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker πL
  rw [hsurj, finrank_top, hker_equiv.finrank_eq, add_comm] at hrn
  exact hrn.symm

/-- **Polarized Framed-vs-Unframed Tangent Dimension Formula**: under `HasScalarCentralizer ρ`,
`Nonempty ι`, and `2 ≠ 0`, `dim Z¹_L(G, ad⁺(ρ)) = dim ad⁺(J) + dim H¹_L(G, ad⁺(ρ))`. -/
theorem finrank_localConditionCocycles₁_polarizedAdjointPlus {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (h2 : (2 : K) ≠ 0)
    {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (hschur : HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S,
      Submodule K (groupCohomology.H1 (Rep.res (D v).subtype
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite K (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)] :
    Module.finrank K (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) =
      Module.finrank K (polarizedAdjointPlus J) +
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) := by
  rw [finrank_localConditionCocycles₁_eq,
    finrank_coboundaries₁_polarizedAdjointPlusRep h2 hsd hschur]

/-- **Orthogonal Framed Polarized Tangent Dimension Formula (`Jᵀ = J`)**:
`2 * dim Z¹_L(G, ad⁺(ρ)) = n(n - 1) + 2 * dim H¹_L(G, ad⁺(ρ))`. -/
theorem finrank_localConditionCocycles₁_polarizedAdjointPlus_orthogonal {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (h2 : (2 : K) ≠ 0)
    {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K} (hJ : (J : Matrix ι ι K)ᵀ = (J : Matrix ι ι K))
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (hschur : HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S,
      Submodule K (groupCohomology.H1 (Rep.res (D v).subtype
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite K (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)] :
    2 * Module.finrank K
        (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) =
      Fintype.card ι * (Fintype.card ι - 1) +
      2 * Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) := by
  have h1 := finrank_localConditionCocycles₁_polarizedAdjointPlus h2 hsd hschur D L
  have h2dim := finrank_polarizedAdjointPlus_orthogonal (K := K) (ι := ι) h2 hJ
  omega

/-- **Symplectic Framed Polarized Tangent Dimension Formula (`Jᵀ = -J`)**:
`2 * dim Z¹_L(G, ad⁺(ρ)) = n(n + 1) + 2 * dim H¹_L(G, ad⁺(ρ))`. -/
theorem finrank_localConditionCocycles₁_polarizedAdjointPlus_symplectic {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (h2 : (2 : K) ≠ 0)
    {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K} (hJ : (J : Matrix ι ι K)ᵀ = -(J : Matrix ι ι K))
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (hschur : HasScalarCentralizer ρ)
    {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S,
      Submodule K (groupCohomology.H1 (Rep.res (D v).subtype
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [Module.Finite K (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)] :
    2 * Module.finrank K
        (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) =
      Fintype.card ι * (Fintype.card ι + 1) +
      2 * Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) := by
  have h1 := finrank_localConditionCocycles₁_polarizedAdjointPlus h2 hsd hschur D L
  have h2dim := finrank_polarizedAdjointPlus_symplectic (K := K) (ι := ι) h2 hJ
  omega

/-- **Local-Condition Polarized First-Order Deformation**: a polarized first-order lift over
`DualNumber k` whose 1-cocycle class satisfies the prescribed local deformation conditions `L v`
at every place `v ∈ S` (such as crystalline/flat at `v | ℓ` and unramified/tame at `v ∤ ℓ`). -/
@[ext]
structure ConstrainedPolarizedDeformation {ι : Type u} [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι k) (χ : G →* kˣ) (J : GL ι k)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S,
      Submodule k (groupCohomology.H1 (Rep.res (D v).subtype
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    extends PolarizedDeformation ρ χ J where
  /-- The deformation class restricts into `L v` at every local subgroup `D v`. -/
  mem_local : ∀ v : S,
    resH1 (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) (D v)
      (groupCohomology.H1π (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))
        (polarizedDeformationEquivCocycles₁ ρ χ J hsd toPolarizedDeformation)) ∈ L v

/-- **Exact Bijection Between `L`-Constrained Polarized Deformations and `Z¹_L(G, ad⁺(ρ))`**. -/
def constrainedPolarizedDeformationEquivCocycles₁ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι k) (χ : G →* kˣ) (J : GL ι k)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S,
      Submodule k (groupCohomology.H1 (Rep.res (D v).subtype
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))))) :
    ConstrainedPolarizedDeformation ρ χ J hsd D L ≃
      localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L where
  toFun d :=
    ⟨polarizedDeformationEquivCocycles₁ ρ χ J hsd d.toPolarizedDeformation,
      (mem_localConditionCocycles₁_iff _ D L _).mpr d.mem_local⟩
  invFun f :=
    let d₀ := (polarizedDeformationEquivCocycles₁ ρ χ J hsd).symm f.1
    { toPolarizedDeformation := d₀
      mem_local := fun v ↦ by
        have h := (mem_localConditionCocycles₁_iff _ D L f.1).mp f.2 v
        simpa [d₀] using h }
  left_inv d := ConstrainedPolarizedDeformation.ext <|
    congrArg (fun p : PolarizedDeformation ρ χ J ↦ p.toHom)
      ((polarizedDeformationEquivCocycles₁ ρ χ J hsd).left_inv d.toPolarizedDeformation)
  right_inv f := Subtype.ext <|
    (polarizedDeformationEquivCocycles₁ ρ χ J hsd).apply_symm_apply f.1

/-- **Canonical Identification of `L`-Constrained Polarized Deformation Classes with the Polarized
Selmer Tangent Space `H¹_L(G, ad⁺(ρ))`**: strict polarized equivalence classes of `L`-constrained
polarized first-order deformations biject canonically onto `H¹_L(G, ad⁺(ρ))`. -/
def constrainedPolarizedDeformationQuotEquivSelmer {ι : Type u} [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι k) (χ : G →* kˣ) (J : GL ι k)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) {S : Type*} (D : S → Subgroup G)
    (L : ∀ v : S,
      Submodule k (groupCohomology.H1 (Rep.res (D v).subtype
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))))) :
    Quot (fun d₁ d₂ : ConstrainedPolarizedDeformation ρ χ J hsd D L ↦
        StrictlyPolarizedEquiv ρ χ J d₁.toPolarizedDeformation d₂.toPolarizedDeformation) ≃
      AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L :=
  let A := Rep.of (polarizedAdjointPlusRep ρ χ J hsd)
  Equiv.ofBijective
    (Quot.lift
      (fun d ↦ ⟨groupCohomology.H1π A
          (polarizedDeformationEquivCocycles₁ ρ χ J hsd d.toPolarizedDeformation),
        (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L _).mpr d.mem_local⟩)
      (fun d₁ d₂ h ↦ Subtype.ext ((strictlyPolarizedEquiv_iff_H1π_eq hsd
        d₁.toPolarizedDeformation d₂.toPolarizedDeformation).mp h)))
    ⟨fun x y hxy ↦ by
      induction x using Quot.ind with
      | _ d₁ =>
        induction y using Quot.ind with
        | _ d₂ =>
          exact Quot.sound ((strictlyPolarizedEquiv_iff_H1π_eq hsd
            d₁.toPolarizedDeformation d₂.toPolarizedDeformation).mpr (congrArg Subtype.val hxy)),
     fun ⟨z, hz⟩ ↦ by
      induction z using groupCohomology.H1_induction_on with
      | h φ =>
        let f : localConditionCocycles₁ A D L := ⟨φ, hz⟩
        refine ⟨Quot.mk _ ((constrainedPolarizedDeformationEquivCocycles₁ ρ χ J hsd D L).symm f),
          Subtype.ext ?_⟩
        change groupCohomology.H1π A
            (polarizedDeformationEquivCocycles₁ ρ χ J hsd
              ((polarizedDeformationEquivCocycles₁ ρ χ J hsd).symm φ)) = _
        rw [(polarizedDeformationEquivCocycles₁ ρ χ J hsd).apply_symm_apply]⟩

end LocalConditionTangentSpace

/-! ### Section 2: Exact Index-2 Hochschild--Serre `c`-Parity Identification -/

section IndexTwoCohomologyParity

universe u

variable {K G : Type u} [Field K] [Group G]

/-- Any `c`-normalized subgroup `H ≤ G` covered by `H ∪ c H` (`c² = 1`) is normal in `G`. -/
lemma normal_of_index_two_involution (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H) : H.Normal := by
  refine ⟨fun h hh g ↦ ?_⟩
  rcases hcov g with hgH | hcgH
  · exact H.mul_mem (H.mul_mem hgH hh) (H.inv_mem hgH)
  · let h₁ : G := c * g
    have hg_eq : g = c * h₁ := by simp only [h₁, ← mul_assoc, hc, one_mul]
    have hginv : g⁻¹ = h₁⁻¹ * c := by
      have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
      rw [hg_eq, _root_.mul_inv_rev, hci]
    have hmid : h₁ * h * h₁⁻¹ ∈ H := H.mul_mem (H.mul_mem hcgH hh) (H.inv_mem hcgH)
    have heq : g * h * g⁻¹ = c * (h₁ * h * h₁⁻¹) * c := by
      rw [hginv, hg_eq]; group
    exact heq ▸ hcH _ hmid

/-- **Index-`2` `c`-Conjugation Involution on `H¹(H, Res_H A)`**: for ANY representation
`A : Rep K G` and any `c`-normalized subgroup `H ≤ G` (`c² = 1`), the `K`-linear operator
`(c · f)(h) = A.ρ c (f (c h c))` descends to an involution on `H¹(H, Res_H A)`. -/
def indexTwoConjOp (A : Rep.{u} K G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) :
    groupCohomology.H1 (Rep.res H.subtype A) →ₗ[K]
      groupCohomology.H1 (Rep.res H.subtype A) :=
  let τ := subgroupConjEquiv H c hc hcH
  let ψ : Rep.res τ.toMonoidHom (Rep.res H.subtype A) ⟶ Rep.res H.subtype A :=
    Rep.ofHom ⟨A.ρ c, fun h ↦ LinearMap.ext fun a ↦ by
      change A.ρ c (A.ρ (τ h).1 a) = A.ρ h.1 (A.ρ c a)
      rw [subgroupConjEquiv_apply, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      congr 2
      calc c * (c * h.1 * c) = (c * c) * (h.1 * c) := by group
        _ = h.1 * c := by rw [hc, one_mul]⟩
  (groupCohomology.map τ.toMonoidHom ψ 1).hom

/-- Explicit cocycle action of `indexTwoConjOp A H c hc hcH`. -/
lemma indexTwoConjOp_H1π (A : Rep.{u} K G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H)
    (f : groupCohomology.cocycles₁ (Rep.res H.subtype A)) :
    indexTwoConjOp A H c hc hcH (groupCohomology.H1π (Rep.res H.subtype A) f) =
      groupCohomology.H1π (Rep.res H.subtype A)
        ⟨fun h ↦ A.ρ c (f.1 ⟨c * h.1 * c, hcH h.1 h.2⟩), by
          rw [groupCohomology.mem_cocycles₁_iff]
          intro h₁ h₂
          have hmul : (⟨c * (h₁ * h₂).1 * c, hcH (h₁ * h₂).1 (h₁ * h₂).2⟩ : H) =
              ⟨c * h₁.1 * c, hcH h₁.1 h₁.2⟩ * ⟨c * h₂.1 * c, hcH h₂.1 h₂.2⟩ := Subtype.ext <| by
            change c * (h₁.1 * h₂.1) * c = (c * h₁.1 * c) * (c * h₂.1 * c)
            calc c * (h₁.1 * h₂.1) * c = c * h₁.1 * 1 * h₂.1 * c := by simp [mul_assoc]
              _ = c * h₁.1 * (c * c) * h₂.1 * c := by rw [hc]
              _ = (c * h₁.1 * c) * (c * h₂.1 * c) := by group
          rw [hmul, (groupCohomology.mem_cocycles₁_iff f.1).mp f.2, map_add]
          congr 1
          change A.ρ c (A.ρ (c * h₁.1 * c) (f.1 ⟨c * h₂.1 * c, hcH h₂.1 h₂.2⟩)) =
            A.ρ h₁.1 (A.ρ c (f.1 ⟨c * h₂.1 * c, hcH h₂.1 h₂.2⟩))
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
          congr 2
          calc c * (c * h₁.1 * c) = (c * c) * (h₁.1 * c) := by group
            _ = h₁.1 * c := by rw [hc, one_mul]⟩ := by
  change groupCohomology.map _ _ 1 (groupCohomology.H1π _ f) = _
  rw [groupCohomology.H1π_comp_map_apply]
  congr 1
  refine Subtype.ext (funext fun h ↦ ?_)
  change A.ρ c (f.1 (subgroupConjEquiv H c hc hcH h)) =
    A.ρ c (f.1 ⟨c * h.1 * c, hcH h.1 h.2⟩)
  have hsub : subgroupConjEquiv H c hc hcH h = ⟨c * h.1 * c, hcH h.1 h.2⟩ :=
    Subtype.ext (subgroupConjEquiv_apply H c hc hcH h)
  rw [hsub]

/-- `indexTwoConjOp` is a `K`-linear involution on `H¹(H, Res_H A)`. -/
lemma indexTwoConjOp_comp_self (A : Rep.{u} K G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) :
    (indexTwoConjOp A H c hc hcH).comp (indexTwoConjOp A H c hc hcH) = LinearMap.id := by
  ext x
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    rw [LinearMap.comp_apply, LinearMap.id_apply, indexTwoConjOp_H1π, indexTwoConjOp_H1π]
    congr 1
    refine Subtype.ext (funext fun h ↦ ?_)
    have hcc : (⟨c * (c * h.1 * c) * c, hcH (c * h.1 * c) (hcH h.1 h.2)⟩ : H) = h :=
      Subtype.ext <| by
        calc c * (c * h.1 * c) * c = (c * c) * h.1 * (c * c) := by group
          _ = h.1 := by rw [hc, one_mul, mul_one]
    change A.ρ c (A.ρ c (f.1 ⟨c * (c * h.1 * c) * c, hcH (c * h.1 * c) (hcH h.1 h.2)⟩)) = f.1 h
    rw [hcc, ← mul_apply_eq_comp, ← map_mul, hc, map_one, one_apply_eq_self]

/-- Every class restricted from `H¹(G, A)` is fixed by `indexTwoConjOp A H c hc hcH`. -/
lemma indexTwoConjOp_resH1 (A : Rep.{u} K G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (x : groupCohomology.H1 A) :
    indexTwoConjOp A H c hc hcH (resH1 A H x) = resH1 A H x := by
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    rw [resH1_H1π, indexTwoConjOp_H1π, groupCohomology.H1π_eq_iff]
    refine ⟨f.1 c, funext fun h ↦ ?_⟩
    have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2
    have h1 := hf h.1 c
    have hprod : h.1 * c = c * (c * h.1 * c) := by
      calc h.1 * c = 1 * (h.1 * c) := by simp
        _ = (c * c) * (h.1 * c) := by rw [hc]
        _ = c * (c * h.1 * c) := by group
    rw [hprod] at h1
    have heq : A.ρ h.1 (f.1 c) + f.1 h.1 = A.ρ c (f.1 (c * h.1 * c)) + f.1 c :=
      h1.symm.trans (hf c (c * h.1 * c))
    change A.ρ h.1 (f.1 c) - f.1 c = A.ρ c (f.1 (c * h.1 * c)) - f.1 h.1
    calc A.ρ h.1 (f.1 c) - f.1 c
        = (A.ρ h.1 (f.1 c) + f.1 h.1) - f.1 c - f.1 h.1 := by abel
      _ = (A.ρ c (f.1 (c * h.1 * c)) + f.1 c) - f.1 c - f.1 h.1 := by rw [heq]
      _ = A.ρ c (f.1 (c * h.1 * c)) - f.1 h.1 := by abel

private def resH1IndexTwoHom (A : Rep.{u} K G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) :
    groupCohomology.H1 A →ₗ[K]
      SelmerParityBound.involutionSignSubmodule (indexTwoConjOp A H c hc hcH) 1 :=
  (resH1 A H).codRestrict
    (SelmerParityBound.involutionSignSubmodule (indexTwoConjOp A H c hc hcH) 1) fun x ↦ by
      rw [SelmerParityBound.mem_involutionSignSubmodule_iff, one_smul]
      exact indexTwoConjOp_resH1 A H c hc hcH x

private lemma resH1IndexTwoHom_bijective (h2 : (2 : K) ≠ 0) (A : Rep.{u} K G) (H : Subgroup G)
    (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H)
    (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H) :
    Function.Bijective (resH1IndexTwoHom A H c hc hcH) := by
  let θ := indexTwoConjOp A H c hc hcH
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hval : resH1 A H x = resH1 A H y := congrArg Subtype.val hxy
    rw [resH1_eq_map, resH1_eq_map] at hval
    exact SelmerParityBound.res_injective_of_index_two_involution h2 A H c hc hcH hcov hval
  · rintro ⟨y, hy⟩
    have hyθ : θ y = y := by
      simpa [one_smul] using (SelmerParityBound.mem_involutionSignSubmodule_iff θ 1 y).mp hy
    induction y using groupCohomology.H1_induction_on with
    | h f =>
      classical
      by_cases hcHmem : c ∈ H
      · have hHtop : ∀ g : G, g ∈ H := fun g ↦
          (hcov g).elim id fun hcg ↦ by
            have := H.mul_mem hcHmem hcg
            simpa [← mul_assoc, hc] using this
        let F : groupCohomology.cocycles₁ A :=
          ⟨fun g ↦ f.1 ⟨g, hHtop g⟩, by
            rw [groupCohomology.mem_cocycles₁_iff]
            intro g₁ g₂
            exact (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 ⟨g₁, hHtop g₁⟩ ⟨g₂, hHtop g₂⟩⟩
        refine ⟨groupCohomology.H1π A F, Subtype.ext ?_⟩
        change resH1 A H (groupCohomology.H1π A F) = groupCohomology.H1π (Rep.res H.subtype A) f
        rw [resH1_H1π]
      · let fConj : groupCohomology.cocycles₁ (Rep.res H.subtype A) :=
          ⟨fun h ↦ A.ρ c (f.1 ⟨c * h.1 * c, hcH h.1 h.2⟩), by
            rw [groupCohomology.mem_cocycles₁_iff]
            intro h₁ h₂
            have hmul : (⟨c * (h₁ * h₂).1 * c, hcH (h₁ * h₂).1 (h₁ * h₂).2⟩ : H) =
                ⟨c * h₁.1 * c, hcH h₁.1 h₁.2⟩ * ⟨c * h₂.1 * c, hcH h₂.1 h₂.2⟩ := Subtype.ext <| by
              change c * (h₁.1 * h₂.1) * c = (c * h₁.1 * c) * (c * h₂.1 * c)
              calc c * (h₁.1 * h₂.1) * c = c * h₁.1 * 1 * h₂.1 * c := by simp [mul_assoc]
                _ = c * h₁.1 * (c * c) * h₂.1 * c := by rw [hc]
                _ = (c * h₁.1 * c) * (c * h₂.1 * c) := by group
            rw [hmul, (groupCohomology.mem_cocycles₁_iff f.1).mp f.2, map_add]
            congr 1
            change A.ρ c (A.ρ (c * h₁.1 * c) (f.1 ⟨c * h₂.1 * c, hcH h₂.1 h₂.2⟩)) =
              A.ρ h₁.1 (A.ρ c (f.1 ⟨c * h₂.1 * c, hcH h₂.1 h₂.2⟩))
            rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
            congr 2
            calc c * (c * h₁.1 * c) = (c * c) * (h₁.1 * c) := by group
              _ = h₁.1 * c := by rw [hc, one_mul]⟩
        let fAvg : groupCohomology.cocycles₁ (Rep.res H.subtype A) :=
          (2 : K)⁻¹ • (f + fConj)
        have hfAvg_class : groupCohomology.H1π (Rep.res H.subtype A) fAvg =
            groupCohomology.H1π (Rep.res H.subtype A) f := by
          change groupCohomology.H1π _ ((2 : K)⁻¹ • (f + fConj)) = _
          rw [map_smul, map_add, ← indexTwoConjOp_H1π A H c hc hcH f]
          change (2 : K)⁻¹ • (groupCohomology.H1π _ f + θ (groupCohomology.H1π _ f)) = _
          rw [hyθ, ← two_smul K _, smul_smul, inv_mul_cancel₀ h2, one_smul]
        have hfAvg_inv : ∀ h : H,
            A.ρ c (fAvg.1 ⟨c * h.1 * c, hcH h.1 h.2⟩) = fAvg.1 h := fun h ↦ by
          have harg2 : (⟨c * (c * h.1 * c) * c, hcH (c * h.1 * c) (hcH h.1 h.2)⟩ : H) = h :=
            Subtype.ext <| by
              calc c * (c * h.1 * c) * c = (c * c) * h.1 * (c * c) := by group
                _ = h.1 := by rw [hc, one_mul, mul_one]
          have hρc2 : ∀ a : A, A.ρ c (A.ρ c a) = a := fun a ↦ by
            rw [← mul_apply_eq_comp, ← map_mul, hc, map_one, one_apply_eq_self]
          change A.ρ c ((2 : K)⁻¹ • (f.1 ⟨c * h.1 * c, hcH h.1 h.2⟩ +
              A.ρ c (f.1 ⟨c * (c * h.1 * c) * c, hcH (c * h.1 * c) (hcH h.1 h.2)⟩))) =
            (2 : K)⁻¹ • (f.1 h + A.ρ c (f.1 ⟨c * h.1 * c, hcH h.1 h.2⟩))
          rw [map_smul, map_add, harg2, hρc2, add_comm]
        have hF_cocycle :
            (fun g : G ↦ if hg : g ∈ H then fAvg.1 ⟨g, hg⟩
              else A.ρ c (fAvg.1 ⟨c * g, (hcov g).resolve_left hg⟩)) ∈
              groupCohomology.cocycles₁ A := by
          rw [groupCohomology.mem_cocycles₁_iff]
          intro g₁ g₂
          have hf1 := (groupCohomology.mem_cocycles₁_iff fAvg.1).mp fAvg.2
          by_cases h1 : g₁ ∈ H <;> by_cases h2g : g₂ ∈ H
          · have h12 : g₁ * g₂ ∈ H := H.mul_mem h1 h2g
            simp only [h1, h2g, h12, ↓reduceDIte]
            exact hf1 ⟨g₁, h1⟩ ⟨g₂, h2g⟩
          · have h2c : c * g₂ ∈ H := (hcov g₂).resolve_left h2g
            have h12 : g₁ * g₂ ∉ H := fun hm ↦ h2g (by
              have := H.mul_mem (H.inv_mem h1) hm; simpa [mul_assoc] using this)
            have hc12 : c * (g₁ * g₂) ∈ H := (hcov (g₁ * g₂)).resolve_left h12
            simp only [h1, h2g, h12, ↓reduceDIte]
            have hmul : (⟨c * (g₁ * g₂), hc12⟩ : H) =
                ⟨c * g₁ * c, hcH g₁ h1⟩ * ⟨c * g₂, h2c⟩ := Subtype.ext <| by
              change c * (g₁ * g₂) = (c * g₁ * c) * (c * g₂)
              calc c * (g₁ * g₂) = c * g₁ * 1 * g₂ := by simp [mul_assoc]
                _ = c * g₁ * (c * c) * g₂ := by rw [hc]
                _ = (c * g₁ * c) * (c * g₂) := by group
            rw [hmul, hf1 ⟨c * g₁ * c, hcH g₁ h1⟩ ⟨c * g₂, h2c⟩, map_add,
              hfAvg_inv ⟨g₁, h1⟩]
            congr 1
            change A.ρ c (A.ρ (c * g₁ * c) (fAvg.1 ⟨c * g₂, h2c⟩)) =
              A.ρ g₁ (A.ρ c (fAvg.1 ⟨c * g₂, h2c⟩))
            rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
            congr 2
            calc c * (c * g₁ * c) = (c * c) * (g₁ * c) := by group
              _ = g₁ * c := by rw [hc, one_mul]
          · have h1c : c * g₁ ∈ H := (hcov g₁).resolve_left h1
            have h12 : g₁ * g₂ ∉ H := fun hm ↦ h1 (by
              have := H.mul_mem hm (H.inv_mem h2g); simpa [mul_assoc] using this)
            have hc12 : c * (g₁ * g₂) ∈ H := (hcov (g₁ * g₂)).resolve_left h12
            simp only [h1, h2g, h12, ↓reduceDIte]
            have hmul : (⟨c * (g₁ * g₂), hc12⟩ : H) = ⟨c * g₁, h1c⟩ * ⟨g₂, h2g⟩ :=
              Subtype.ext (mul_assoc c g₁ g₂).symm
            rw [hmul, hf1 ⟨c * g₁, h1c⟩ ⟨g₂, h2g⟩, map_add]
            congr 1
            change A.ρ c (A.ρ (c * g₁) (fAvg.1 ⟨g₂, h2g⟩)) = A.ρ g₁ (fAvg.1 ⟨g₂, h2g⟩)
            rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, hc, one_mul]
          · have h1c : c * g₁ ∈ H := (hcov g₁).resolve_left h1
            have h2c : c * g₂ ∈ H := (hcov g₂).resolve_left h2g
            have heq : g₁ * g₂ = (c * (c * g₁) * c) * (c * g₂) := by
              calc g₁ * g₂ = 1 * g₁ * 1 * g₂ := by simp
                _ = (c * c) * g₁ * (c * c) * g₂ := by rw [hc]
                _ = (c * (c * g₁) * c) * (c * g₂) := by group
            have h12 : g₁ * g₂ ∈ H := heq ▸ H.mul_mem (hcH (c * g₁) h1c) h2c
            simp only [h1, h2g, h12, ↓reduceDIte]
            have hmul : (⟨g₁ * g₂, h12⟩ : H) =
                ⟨c * (c * g₁) * c, hcH (c * g₁) h1c⟩ * ⟨c * g₂, h2c⟩ := Subtype.ext heq
            rw [hmul, hf1 ⟨c * (c * g₁) * c, hcH (c * g₁) h1c⟩ ⟨c * g₂, h2c⟩]
            have h2nd : fAvg.1 ⟨c * (c * g₁) * c, hcH (c * g₁) h1c⟩ =
                A.ρ c (fAvg.1 ⟨c * g₁, h1c⟩) := by
              have hinv := hfAvg_inv ⟨c * (c * g₁) * c, hcH (c * g₁) h1c⟩
              have hcc : (⟨c * (c * (c * g₁) * c) * c,
                  hcH (c * (c * g₁) * c) (hcH (c * g₁) h1c)⟩ : H) = ⟨c * g₁, h1c⟩ :=
                Subtype.ext <| by
                  calc c * (c * (c * g₁) * c) * c = (c * c) * (c * g₁) * (c * c) := by group
                    _ = c * g₁ := by rw [hc, one_mul, mul_one]
              rw [hcc] at hinv; exact hinv.symm
            rw [h2nd]
            congr 1
            change A.ρ (c * (c * g₁) * c) (fAvg.1 ⟨c * g₂, h2c⟩) =
              A.ρ g₁ (A.ρ c (fAvg.1 ⟨c * g₂, h2c⟩))
            rw [← mul_apply_eq_comp, ← map_mul]
            congr 2
            calc c * (c * g₁) * c = (c * c) * g₁ * c := by group
              _ = g₁ * c := by rw [hc, one_mul]
        let F : groupCohomology.cocycles₁ A := ⟨_, hF_cocycle⟩
        refine ⟨groupCohomology.H1π A F, Subtype.ext ?_⟩
        change resH1 A H (groupCohomology.H1π A F) = groupCohomology.H1π (Rep.res H.subtype A) f
        rw [resH1_H1π, ← hfAvg_class]
        congr 1
        refine Subtype.ext (funext fun h ↦ ?_)
        simp [F, h.2]

/-- **Exact Hochschild--Serre Index-`2` Cohomology Equivalence (`2 ≠ 0`)**: for ANY representation
`A : Rep K G` and any index-`2` `c`-normalized subgroup `H ≤ G` (`c² = 1`, `G = H ∪ c H`),
restriction `resH1 A H` induces a canonical `K`-linear isomorphism
`H¹(G, A) ≃ₗ[K] H¹(H, Res_H A)^{c=+1}`. -/
def resH1IndexTwoEquiv (h2 : (2 : K) ≠ 0) (A : Rep.{u} K G) (H : Subgroup G) (c : G)
    (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H) :
    groupCohomology.H1 A ≃ₗ[K]
      SelmerParityBound.involutionSignSubmodule (indexTwoConjOp A H c hc hcH) 1 :=
  LinearEquiv.ofBijective (resH1IndexTwoHom A H c hc hcH)
    (resH1IndexTwoHom_bijective h2 A H c hc hcH hcov)

/-- Explicit underlying value of `resH1IndexTwoEquiv`. -/
@[simp]
lemma resH1IndexTwoEquiv_apply (h2 : (2 : K) ≠ 0) (A : Rep.{u} K G) (H : Subgroup G) (c : G)
    (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    (x : groupCohomology.H1 A) :
    (resH1IndexTwoEquiv h2 A H c hc hcH hcov x : groupCohomology.H1 (Rep.res H.subtype A)) =
      resH1 A H x := by
  rw [resH1IndexTwoEquiv, LinearEquiv.ofBijective_apply]
  rfl

/-- **Exact Dimension Equality for Index-`2` Supergroup Cohomology (`2 ≠ 0`)**:
`dim H¹(G, A) = dim H¹(H, Res_H A)^{c=+1}` and
`dim H¹(H, Res_H A) = dim H¹(G, A) + dim H¹(H, Res_H A)^{c=-1}`. -/
theorem finrank_H1_indexTwo_eq_plus (h2 : (2 : K) ≠ 0) (A : Rep.{u} K G) (H : Subgroup G) (c : G)
    (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    [Module.Finite K (groupCohomology.H1 (Rep.res H.subtype A))] :
    Module.finrank K (groupCohomology.H1 A) =
        Module.finrank K
          (SelmerParityBound.involutionSignSubmodule (indexTwoConjOp A H c hc hcH) 1) ∧
      Module.finrank K (groupCohomology.H1 (Rep.res H.subtype A)) =
        Module.finrank K (groupCohomology.H1 A) +
        Module.finrank K
          (SelmerParityBound.involutionSignSubmodule (indexTwoConjOp A H c hc hcH) (-1)) := by
  have heq : Module.finrank K (groupCohomology.H1 A) =
      Module.finrank K
        (SelmerParityBound.involutionSignSubmodule (indexTwoConjOp A H c hc hcH) 1) :=
    (resH1IndexTwoEquiv h2 A H c hc hcH hcov).finrank_eq
  have hsplit := SelmerParityBound.finrank_eq_involutionSign_add h2
    (indexTwoConjOp_comp_self A H c hc hcH)
  exact ⟨heq, by omega⟩

/-- **Clozel--Harris--Taylor `c`-Twisted Adjoint Cohomology Splitting**: for the `c`-twisted
supergroup adjoint representation `Afull = polarizedAdjointFullRep`, `dim H¹(G, Afull)` equals
the `+1` `c`-eigenspace dimension inside `H¹(H, Res_H Afull)` and complements the `-1`
eigenspace. -/
theorem finrank_H1_polarizedAdjointFullRep_eq_plus {ι : Type u} [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    {χ : H →* Kˣ} {ρ : H →* GL ι K} {J : GL ι K} {ε : K} (hε2 : ε * ε = 1)
    (hJ : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K))
    (hcsd : IsConjugateSelfDual (subgroupConjEquiv H c hc hcH) χ ρ J)
    [Module.Finite K (groupCohomology.H1
      (Rep.res H.subtype (Rep.of (polarizedAdjointFullRep H c hc hcH hcov hε2 hJ hcsd))))] :
    let Afull := Rep.of (polarizedAdjointFullRep H c hc hcH hcov hε2 hJ hcsd)
    Module.finrank K (groupCohomology.H1 Afull) =
        Module.finrank K
          (SelmerParityBound.involutionSignSubmodule (indexTwoConjOp Afull H c hc hcH) 1) ∧
      Module.finrank K (groupCohomology.H1 (Rep.res H.subtype Afull)) =
        Module.finrank K (groupCohomology.H1 Afull) +
        Module.finrank K
          (SelmerParityBound.involutionSignSubmodule (indexTwoConjOp Afull H c hc hcH) (-1)) :=
  finrank_H1_indexTwo_eq_plus h2
    (Rep.of (polarizedAdjointFullRep H c hc hcH hcov hε2 hJ hcsd)) H c hc hcH hcov

/-- Canonical `K`-linear equivalence `H¹(D.map H.subtype, A) ≃ₗ[K] H¹(D, Res_H A)` for `D ≤ H ≤ G`.
-/
def resSubgroupMapH1Equiv (A : Rep.{u} K G) (H : Subgroup G) (D : Subgroup H) :
    groupCohomology.H1 (Rep.res (D.map H.subtype).subtype A) ≃ₗ[K]
      groupCohomology.H1 (Rep.res D.subtype (Rep.res H.subtype A)) :=
  let e : D ≃* D.map H.subtype :=
    { toFun := fun d ↦ ⟨d.1.1, ⟨d.1, d.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, by rcases y.2 with ⟨h, _, heq⟩; exact heq ▸ h.2⟩, by
        rcases y.2 with ⟨h, hh, heq⟩
        have hsub : (⟨y.1, by rcases y.2 with ⟨h', _, heq'⟩; exact heq' ▸ h'.2⟩ : H) = h :=
          Subtype.ext heq.symm
        rw [hsub]; exact hh⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let fwdHom : Rep.res e.toMonoidHom (Rep.res (D.map H.subtype).subtype A) ⟶
      Rep.res D.subtype (Rep.res H.subtype A) :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let bwdHom : Rep.res e.symm.toMonoidHom (Rep.res D.subtype (Rep.res H.subtype A)) ⟶
      Rep.res (D.map H.subtype).subtype A :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let fwd := groupCohomology.map e.toMonoidHom fwdHom 1
  let bwd := groupCohomology.map e.symm.toMonoidHom bwdHom 1
  have hfb : fwd ≫ bwd = 𝟙 _ := by
    rw [← groupCohomology.map_comp,
      ← groupCohomology.map_id (B := Rep.res (D.map H.subtype).subtype A) 1]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl) 1
  have hbf : bwd ≫ fwd = 𝟙 _ := by
    rw [← groupCohomology.map_comp,
      ← groupCohomology.map_id (B := Rep.res D.subtype (Rep.res H.subtype A)) 1]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl) 1
  { toFun := fwd.hom
    map_add' := map_add fwd.hom
    map_smul' := map_smul fwd.hom
    invFun := bwd.hom
    left_inv := fun x ↦ congrArg (fun φ ↦ φ x) hfb
    right_inv := fun y ↦ congrArg (fun φ ↦ φ y) hbf }

private lemma resSubgroupMapH1Equiv_comp_resH1 (A : Rep.{u} K G) (H : Subgroup G) (D : Subgroup H)
    (x : groupCohomology.H1 A) :
    resSubgroupMapH1Equiv A H D (resH1 A (D.map H.subtype) x) =
      resH1 (Rep.res H.subtype A) D (resH1 A H x) := by
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    rw [resH1_H1π, resH1_H1π, resH1_H1π]
    change groupCohomology.map _ _ 1 (groupCohomology.H1π _ _) = _
    rw [groupCohomology.H1π_comp_map_apply]
    congr 1

/-- **Exact Index-`2` Selmer Space Identification (`2 ≠ 0`)**: for any family of local subgroups
`D : S → Subgroup H` and local conditions `L : ∀ v, Submodule K (H¹(D v, Res_H A))`, restriction
`resH1 A H` induces an exact linear isomorphism between the pushed-forward Selmer group on `G` and
the `c`-invariant subspace of `Sel_L(H, Res_H A)`. -/
def selmerIndexTwoEquiv (h2 : (2 : K) ≠ 0) (A : Rep.{u} K G) (H : Subgroup G) (c : G)
    (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    {S : Type*} (D : S → Subgroup H)
    (L : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype (Rep.res H.subtype A)))) :
    AdjointSelmerVanishing.selmerSubmodule A (fun v ↦ (D v).map H.subtype)
        (fun v ↦ (L v).comap (resSubgroupMapH1Equiv A H (D v)).toLinearMap) ≃ₗ[K]
      (AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L ⊓
        SelmerParityBound.involutionSignSubmodule
          (indexTwoConjOp A H c hc hcH) 1 : Submodule K _) := by
  let eFull := resH1IndexTwoEquiv h2 A H c hc hcH hcov
  let SG := AdjointSelmerVanishing.selmerSubmodule A (fun v ↦ (D v).map H.subtype)
    (fun v ↦ (L v).comap (resSubgroupMapH1Equiv A H (D v)).toLinearMap)
  let SH := AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L ⊓
    SelmerParityBound.involutionSignSubmodule (indexTwoConjOp A H c hc hcH) 1
  have hmem_iff : ∀ x : groupCohomology.H1 A, x ∈ SG ↔ (eFull x).1 ∈ SH := fun x ↦ by
    have he1 : (eFull x).1 = resH1 A H x := resH1IndexTwoEquiv_apply h2 A H c hc hcH hcov x
    constructor
    · intro hx
      refine ⟨(AdjointSelmerVanishing.mem_selmerSubmodule_iff _ D L _).mpr fun v ↦ ?_, (eFull x).2⟩
      rw [he1, ← resSubgroupMapH1Equiv_comp_resH1 A H (D v) x]
      exact (AdjointSelmerVanishing.mem_selmerSubmodule_iff _ _ _ x).mp hx v
    · rintro ⟨hxL, _⟩
      refine (AdjointSelmerVanishing.mem_selmerSubmodule_iff _ _ _ x).mpr fun v ↦ ?_
      change resSubgroupMapH1Equiv A H (D v) (resH1 A ((D v).map H.subtype) x) ∈ L v
      rw [resSubgroupMapH1Equiv_comp_resH1 A H (D v) x, ← he1]
      exact (AdjointSelmerVanishing.mem_selmerSubmodule_iff _ D L _).mp hxL v
  exact
    { toFun := fun x ↦ ⟨(eFull x.1).1, (hmem_iff x.1).mp x.2⟩
      invFun := fun y ↦ ⟨eFull.symm ⟨y.1, y.2.2⟩,
        (hmem_iff _).mpr (by rw [eFull.apply_symm_apply]; exact y.2)⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext <| by
        change (eFull (x₁.1 + x₂.1)).1 = (eFull x₁.1).1 + (eFull x₂.1).1
        rw [map_add]; rfl
      map_smul' := fun r x ↦ Subtype.ext <| by
        change (eFull (r • x.1)).1 = r • (eFull x.1).1
        rw [map_smul]; rfl
      left_inv := fun x ↦ Subtype.ext (eFull.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext
        (congrArg (Subtype.val : SelmerParityBound.involutionSignSubmodule
          (indexTwoConjOp A H c hc hcH) 1 → _) (eFull.apply_symm_apply ⟨y.1, y.2.2⟩)) }

/-- **Exact Index-`2` Selmer Dimension Equality (`2 ≠ 0`)**:
`dim Sel_{L^G}(G, A) = dim (Sel_L(H, Res_H A) ⊓ H¹(H, Res_H A)^{c=+1})`. -/
theorem finrank_selmer_indexTwo_eq_plus (h2 : (2 : K) ≠ 0) (A : Rep.{u} K G) (H : Subgroup G)
    (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    {S : Type*} (D : S → Subgroup H)
    (L : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype (Rep.res H.subtype A)))) :
    Module.finrank K
        (AdjointSelmerVanishing.selmerSubmodule A (fun v ↦ (D v).map H.subtype)
          (fun v ↦ (L v).comap (resSubgroupMapH1Equiv A H (D v)).toLinearMap)) =
      Module.finrank K
        (AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L ⊓
          SelmerParityBound.involutionSignSubmodule
            (indexTwoConjOp A H c hc hcH) 1 : Submodule K _) :=
  (selmerIndexTwoEquiv h2 A H c hc hcH hcov D L).finrank_eq

/-- **Selmer Parity Splitting Under `c`-Stability (`2 ≠ 0`)**: when `indexTwoConjOp A H c hc hcH`
preserves `Sel_L(H, Res_H A)`,
`dim Sel_L(H, Res_H A) = dim Sel_{L^G}(G, A) + dim (Sel_L(H, Res_H A) ⊓ H¹(H, Res_H A)^{c=-1})`.
-/
theorem finrank_selmer_eq_conjSign_add (h2 : (2 : K) ≠ 0) (A : Rep.{u} K G) (H : Subgroup G)
    (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    {S : Type*} (D : S → Subgroup H)
    (L : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype (Rep.res H.subtype A))))
    [Module.Finite K (groupCohomology.H1 (Rep.res H.subtype A))]
    (hstab : ∀ y ∈ AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L,
      indexTwoConjOp A H c hc hcH y ∈
        AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L) :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L) =
      Module.finrank K
        (AdjointSelmerVanishing.selmerSubmodule A (fun v ↦ (D v).map H.subtype)
          (fun v ↦ (L v).comap (resSubgroupMapH1Equiv A H (D v)).toLinearMap)) +
      Module.finrank K
        (AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L ⊓
          SelmerParityBound.involutionSignSubmodule
            (indexTwoConjOp A H c hc hcH) (-1) : Submodule K _) := by
  have hsplit := (SelmerParityBound.finrank_stableSubmodule_eq_involutionSign_add h2
    (indexTwoConjOp_comp_self A H c hc hcH)
    (AdjointSelmerVanishing.selmerSubmodule (Rep.res H.subtype A) D L) hstab).2.2
  rw [finrank_selmer_indexTwo_eq_plus h2 A H c hc hcH hcov D L]
  exact hsplit

end IndexTwoCohomologyParity

/-! ### Section 3: Auxiliary-Prime Selmer Growth, Dual Killing & Framed Tangent Control -/

section AuxiliaryPrimeControl

universe u

variable {K G : Type u} [Field K] [Group G]

/-- **Unconditional Auxiliary-Prime Selmer Growth Bound**: relaxing local conditions from `L` to
`M` (`L v ≤ M v` on `Q`, `M v = L v` outside `Q`) increases the Selmer rank by at most
`∑ v ∈ Q, (dim M v - dim L v)`. -/
theorem finrank_selmerSubmodule_relax_le {S : Type*}
    (A : Rep.{u} K G) (D : S → Subgroup G)
    (L M : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v) (hOutside : ∀ v : S, v ∉ Q → M v = L v)
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D M)]
    [∀ v : S, Module.Finite K (M v)] :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) ≤
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) ∧
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) ≤
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) +
        ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  classical
  have hle_sel : AdjointSelmerVanishing.selmerSubmodule A D L ≤
      AdjointSelmerVanishing.selmerSubmodule A D M := fun x hx ↦
    (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M x).mpr fun v ↦
      hLM v ((AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L x).mp hx v)
  have hfin_le : Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) ≤
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) :=
    Submodule.finrank_mono hle_sel
  let Lsub : ∀ v : Q, Submodule K (M v.1) := fun v ↦ (L v.1).comap (M v.1).subtype
  let Φ : AdjointSelmerVanishing.selmerSubmodule A D M →ₗ[K] (∀ v : Q, M v.1 ⧸ Lsub v) :=
    { toFun := fun x v ↦ Submodule.Quotient.mk (p := Lsub v)
        ⟨resH1 A (D v.1) x.1, (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M x.1).mp x.2 v.1⟩
      map_add' := fun x y ↦ funext fun v ↦ by
        have hadd : (⟨resH1 A (D v.1) (x + y).1,
              (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M (x + y).1).mp (x + y).2 v.1⟩ :
              M v.1) =
            ⟨resH1 A (D v.1) x.1,
              (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M x.1).mp x.2 v.1⟩ +
            ⟨resH1 A (D v.1) y.1,
              (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M y.1).mp y.2 v.1⟩ :=
          Subtype.ext (map_add (resH1 A (D v.1)) x.1 y.1)
        exact congrArg (Submodule.Quotient.mk (p := Lsub v)) hadd
      map_smul' := fun c x ↦ funext fun v ↦ by
        have hsmul : (⟨resH1 A (D v.1) (c • x).1,
              (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M (c • x).1).mp (c • x).2 v.1⟩ :
              M v.1) =
            c • ⟨resH1 A (D v.1) x.1,
              (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M x.1).mp x.2 v.1⟩ :=
          Subtype.ext (map_smul (resH1 A (D v.1)) c x.1)
        exact congrArg (Submodule.Quotient.mk (p := Lsub v)) hsmul }
  have hker_equiv : LinearMap.ker Φ ≃ₗ[K] AdjointSelmerVanishing.selmerSubmodule A D L :=
    { toFun := fun x ↦ ⟨x.1.1, (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L x.1.1).mpr
        fun v ↦ by
          by_cases hv : v ∈ Q
          · have h0 : Submodule.Quotient.mk (p := Lsub ⟨v, hv⟩)
                ⟨resH1 A (D v) x.1.1,
                  (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M x.1.1).mp x.1.2 v⟩ = 0 :=
              congrFun ((LinearMap.mem_ker).mp x.2) ⟨v, hv⟩
            exact (Submodule.Quotient.mk_eq_zero (Lsub ⟨v, hv⟩)).mp h0
          · rw [← hOutside v hv]
            exact (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M x.1.1).mp x.1.2 v⟩
      invFun := fun x ↦ ⟨⟨x.1, hle_sel x.2⟩, by
        rw [LinearMap.mem_ker]
        funext v
        exact (Submodule.Quotient.mk_eq_zero (Lsub v)).mpr
          ((AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L x.1).mp x.2 v.1)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hquot_dim : ∀ v : Q,
      Module.finrank K (M v.1 ⧸ Lsub v) = Module.finrank K (M v.1) - Module.finrank K (L v.1) := by
    intro v
    have hLsub_equiv : Lsub v ≃ₗ[K] L v.1 :=
      { toFun := fun y ↦ ⟨y.1.1, y.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hLM v.1 y.2⟩, y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hq := Submodule.finrank_quotient_add_finrank (Lsub v)
    rw [hLsub_equiv.finrank_eq] at hq
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange : Module.finrank K (LinearMap.range Φ) ≤
      ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
    calc Module.finrank K (LinearMap.range Φ)
        ≤ Module.finrank K (∀ v : Q, M v.1 ⧸ Lsub v) := Submodule.finrank_le _
      _ = ∑ v : Q, Module.finrank K (M v.1 ⧸ Lsub v) := Module.finrank_pi_fintype K
      _ = ∑ v : Q, (Module.finrank K (M v.1) - Module.finrank K (L v.1)) := by
          simp_rw [hquot_dim]
      _ = ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) :=
          Finset.sum_coe_sort Q (fun v ↦ Module.finrank K (M v) - Module.finrank K (L v))
  rw [hker_equiv.finrank_eq] at hrn
  exact ⟨hfin_le, by omega⟩

/-- **Unconditional Auxiliary-Prime Dual Selmer Drop Bound**: tightening dual conditions from
`L_v^⊥` to `M_v^⊥` on `Q` drops the dual Selmer rank by at most `∑ v ∈ Q, (dim M v - dim L v)`. -/
theorem finrank_selmerSubmodule_tighten_sub_le {S : Type*}
    (A Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype A) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (L M : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v) (hOutside : ∀ v : S, v ∉ Q → M v = L v)
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype A))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))] :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (M v))) ≤
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (L v))) ∧
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (L v))) -
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (M v))) ≤
        ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  have h := finrank_selmerSubmodule_relax_le Adual D
    (fun v ↦ rightOrthComplement (B v) (M v))
    (fun v ↦ rightOrthComplement (B v) (L v)) Q
    (fun v ↦ rightOrthComplement_antitone (B v) (hLM v))
    (fun v hv ↦ by rw [hOutside v hv])
  have hsum : ∑ v ∈ Q, (Module.finrank K (rightOrthComplement (B v) (L v)) -
        Module.finrank K (rightOrthComplement (B v) (M v))) =
      ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) :=
    Finset.sum_congr rfl fun v _ ↦
      (finrank_sub_eq_rightOrthComplement_sub (hB v) (hLM v)).2.2.symm
  rw [hsum] at h
  exact ⟨h.1, by omega⟩

/-- **Exact Greenberg--Wiles Auxiliary-Prime Shift Identity**: under Poitou--Tate global-image
orthogonality, relaxing local conditions on `Q ⊆ S` (`L v ≤ M v` on `Q`, `M v = L v` outside `Q`)
splits the total local relaxation budget `∑_{v ∈ Q} (dim M_v - dim L_v)` exactly between primal
Selmer growth and dual Selmer drop:
`(dim H¹_M - dim H¹_L) + (dim H¹_{L^⊥} - dim H¹_{M^⊥}) = ∑_{v ∈ Q} (dim M_v - dim L_v)`. -/
theorem greenbergWiles_auxiliary_primes_shift {S : Type*} [Fintype S]
    (A Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype A) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B) (LinearMap.range (globalToLocalRes A D)))
    (L M : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v) (hOutside : ∀ v : S, v ∉ Q → M v = L v)
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype A))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D M)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))] :
    (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) -
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L)) +
      (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (L v))) -
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (M v)))) =
      ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  classical
  have hle_primal : AdjointSelmerVanishing.selmerSubmodule A D L ≤
      AdjointSelmerVanishing.selmerSubmodule A D M := fun x hx ↦
    (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M x).mpr fun v ↦
      hLM v ((AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L x).mp hx v)
  have hle_dual : AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (M v)) ≤
      AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v)) := fun x hx ↦
    (AdjointSelmerVanishing.mem_selmerSubmodule_iff Adual D _ x).mpr fun v ↦
      rightOrthComplement_antitone (B v) (hLM v)
        ((AdjointSelmerVanishing.mem_selmerSubmodule_iff Adual D _ x).mp hx v)
  have hfinL : Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D L) :=
    Module.Finite.of_injective (Submodule.inclusion hle_primal)
      (Submodule.inclusion_injective hle_primal)
  have hfinMd : Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (M v))) :=
    Module.Finite.of_injective (Submodule.inclusion hle_dual)
      (Submodule.inclusion_injective hle_dual)
  have hrel := greenbergWiles_relative_comparison A Adual D B hB hPT L M
  have hsum_eq : ∑ v : S, ((Module.finrank K (M v) : ℤ) - (Module.finrank K (L v) : ℤ)) =
      (∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) : ℕ) := by
    rw [Nat.cast_sum]
    rw [← Finset.sum_subset (Finset.subset_univ Q) (fun v _ hv ↦ by rw [hOutside v hv, sub_self])]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hle : Module.finrank K (L v) ≤ Module.finrank K (M v) := Submodule.finrank_mono (hLM v)
    exact (Nat.cast_sub hle).symm
  rw [hsum_eq] at hrel
  have hp_le : Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) ≤
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) :=
    Submodule.finrank_mono hle_primal
  have hd_le : Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (M v))) ≤
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v))) :=
    Submodule.finrank_mono hle_dual
  omega

/-- **Taylor--Wiles Dual-Killing Exact Tangent Dimension Formula**: if relaxing local conditions on
auxiliary places `Q ⊆ S` annihilates the dual Selmer group (`H¹_{M^⊥}(G, A*) = ⊥`), then
`dim H¹_M(G, A) + dim H¹_{L^⊥}(G, A*) = dim H¹_L(G, A) + ∑_{v ∈ Q} (dim M_v - dim L_v)`. -/
theorem finrank_selmerSubmodule_of_dual_killed {S : Type*} [Fintype S]
    (A Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype A) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B) (LinearMap.range (globalToLocalRes A D)))
    (L M : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v) (hOutside : ∀ v : S, v ∉ Q → M v = L v)
    (hkill : AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (M v)) = ⊥)
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype A))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D M)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))] :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) +
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (L v))) =
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) +
        ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  have hshift := greenbergWiles_auxiliary_primes_shift A Adual D B hB hPT L M Q hLM hOutside
  have hp_le := (finrank_selmerSubmodule_relax_le A D L M Q hLM hOutside).1
  rw [hkill, finrank_bot, Nat.sub_zero] at hshift
  omega

/-- **Taylor--Wiles Dual-Spanning Functional Killing Theorem**: combining
`AdjointSelmerVanishing.eq_bot_of_spanning_dual_evaluations` with Greenberg--Wiles, if local
functionals `ψ v` vanishing on `M_v^⊥` (`v ∈ Q`) pull back to a spanning set of `(H¹_{L^⊥})*`,
then `H¹_{M^⊥}(G, A*) = ⊥` and
`dim H¹_M(G, A) + dim H¹_{L^⊥}(G, A*) = dim H¹_L(G, A) + ∑_{v ∈ Q} (dim M_v - dim L_v)`. -/
theorem finrank_selmerSubmodule_of_dual_spanning_functionals {S : Type*} [Fintype S]
    (A Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype A) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B) (LinearMap.range (globalToLocalRes A D)))
    (L M : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v) (hOutside : ∀ v : S, v ∉ Q → M v = L v)
    (ψ : ∀ v : Q, groupCohomology.H1 (Rep.res (D v.1).subtype Adual) →ₗ[K] K)
    (hψ_orth : ∀ v : Q, rightOrthComplement (B v.1) (M v.1) ≤ LinearMap.ker (ψ v))
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype A))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D M)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))]
    (hspan : Submodule.span K (Set.range fun v : Q ↦
        ((ψ v).comp (resH1 Adual (D v.1))).comp
          (AdjointSelmerVanishing.selmerSubmodule Adual D
            (fun u ↦ rightOrthComplement (B u) (L u))).subtype) = ⊤) :
    AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (M v)) = ⊥ ∧
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) +
          Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
            (fun v ↦ rightOrthComplement (B v) (L v))) =
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) +
          ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  let Wdual := AdjointSelmerVanishing.selmerSubmodule Adual D
    (fun v ↦ rightOrthComplement (B v) (L v))
  have hbot_inter : Wdual ⊓ ⨅ v : Q, LinearMap.ker ((ψ v).comp (resH1 Adual (D v.1))) = ⊥ :=
    (eq_bot_of_spanning_dual_evaluations Wdual (fun v : Q ↦ (ψ v).comp (resH1 Adual (D v.1)))).mp
      hspan
  have hkill : AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (M v)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxW : x ∈ Wdual :=
      (AdjointSelmerVanishing.mem_selmerSubmodule_iff Adual D _ x).mpr fun v ↦
        rightOrthComplement_antitone (B v) (hLM v)
          ((AdjointSelmerVanishing.mem_selmerSubmodule_iff Adual D _ x).mp hx v)
    have hxK : x ∈ ⨅ v : Q, LinearMap.ker ((ψ v).comp (resH1 Adual (D v.1))) :=
      (Submodule.mem_iInf _).mpr fun v ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        exact (LinearMap.mem_ker).mp (hψ_orth v
          ((AdjointSelmerVanishing.mem_selmerSubmodule_iff Adual D _ x).mp hx v.1))
    exact hbot_inter ▸ (⟨hxW, hxK⟩ : x ∈ Wdual ⊓ _)
  exact ⟨hkill, finrank_selmerSubmodule_of_dual_killed A Adual D B hB hPT L M Q hLM hOutside hkill⟩

/-- **Two-Sided Auxiliary-Prime Dimension Sandwich via Separating Subgroups**: combining
`SelmerParityBound.linearIndependent_of_separating_subgroups` with the unconditional upper bound,
if classes `α : Q → H¹_M(G, A)` are separated by auxiliary subgroups `H v` on which `H¹_L(G, A)`
vanishes, then `dim H¹_L + |Q| ≤ dim H¹_M ≤ dim H¹_L + ∑_{v ∈ Q} (dim M_v - dim L_v)`. -/
theorem card_le_finrank_selmerSubmodule_relax_of_separating_subgroups {S : Type*}
    (A : Rep.{u} K G) (D : S → Subgroup G)
    (L M : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v) (hOutside : ∀ v : S, v ∉ Q → M v = L v)
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D M)]
    [∀ v : S, Module.Finite K (M v)]
    (α : Q → groupCohomology.H1 A) (H : Q → Subgroup G)
    (hαM : ∀ v : Q, α v ∈ AdjointSelmerVanishing.selmerSubmodule A D M)
    (hL0 : ∀ v : Q, ∀ x ∈ AdjointSelmerVanishing.selmerSubmodule A D L, resH1 A (H v) x = 0)
    (hdiag : ∀ v : Q, resH1 A (H v) (α v) ≠ 0)
    (hoff : ∀ v w : Q, w ≠ v → resH1 A (H v) (α w) = 0) :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) + Q.card ≤
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) ∧
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) ≤
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) +
        ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  classical
  have hup := (finrank_selmerSubmodule_relax_le A D L M Q hLM hOutside).2
  have hdiag' : ∀ v : Q,
      groupCohomology.map (H v).subtype (𝟙 (Rep.res (H v).subtype A)) 1 (α v) ≠ 0 := fun v ↦ by
    rw [← resH1_eq_map]; exact hdiag v
  have hoff' : ∀ v w : Q, w ≠ v →
      groupCohomology.map (H v).subtype (𝟙 (Rep.res (H v).subtype A)) 1 (α w) = 0 := fun v w h ↦ by
    rw [← resH1_eq_map]; exact hoff v w h
  have hli := SelmerParityBound.linearIndependent_of_separating_subgroups α H hdiag' hoff'
  have hspan_le : Submodule.span K (Set.range α) ≤ AdjointSelmerVanishing.selmerSubmodule A D M :=
    Submodule.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hαM v)
  have hL_le : AdjointSelmerVanishing.selmerSubmodule A D L ≤
      AdjointSelmerVanishing.selmerSubmodule A D M := fun x hx ↦
    (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D M x).mpr fun v ↦
      hLM v ((AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L x).mp hx v)
  have hfinL : Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D L) :=
    Module.Finite.of_injective (Submodule.inclusion hL_le) (Submodule.inclusion_injective hL_le)
  have hfinSpan : Module.Finite K (Submodule.span K (Set.range α)) :=
    Module.Finite.of_injective (Submodule.inclusion hspan_le)
      (Submodule.inclusion_injective hspan_le)
  have hdisj : Disjoint (AdjointSelmerVanishing.selmerSubmodule A D L)
      (Submodule.span K (Set.range α)) := by
    rw [Submodule.disjoint_def]
    intro x hxL hxS
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hxS
    have hsum_eq : (c.sum fun i a ↦ a • α i) = ∑ i : Q, c i • α i :=
      Finsupp.sum_fintype c (fun i a ↦ a • α i) (fun i ↦ zero_smul K (α i))
    have hc0 : ∀ v : Q, c v = 0 := fun v ↦ by
      have hres := hL0 v _ hxL
      rw [hsum_eq, map_sum, Finset.sum_eq_single v
        (fun w _ hwv ↦ by rw [map_smul, hoff v w hwv, smul_zero]) (by simp), map_smul] at hres
      exact (smul_eq_zero.mp hres).resolve_right (hdiag v)
    rw [hsum_eq]
    exact Finset.sum_eq_zero fun v _ ↦ by rw [hc0 v, zero_smul]
  have hsum_le := Submodule.finrank_mono (sup_le hL_le hspan_le)
  have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
    (AdjointSelmerVanishing.selmerSubmodule A D L) (Submodule.span K (Set.range α))
  rw [hdisj.eq_bot, finrank_bot, add_zero, hli.2, Fintype.card_coe] at hsup_eq
  exact ⟨by omega, hup⟩

/-- **Framed Polarized Deformation Tangent Formula Under Taylor--Wiles Dual Killing**: combining
the framed-vs-unframed cocycle identity with dual killing yields
`dim Z¹_M + dim H¹_{L^⊥} = dim ad⁺(J) + dim H¹_L + ∑_{v ∈ Q} (dim M_v - dim L_v)`. -/
theorem finrank_localConditionCocycles₁_polarizedAdjointPlus_of_dual_killed {ι : Type u}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (h2 : (2 : K) ≠ 0)
    {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (hschur : HasScalarCentralizer ρ)
    {S : Type*} [Fintype S] (Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B)
        (LinearMap.range (globalToLocalRes (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D)))
    (L M : ∀ v : S, Submodule K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    (Q : Finset S) (hLM : ∀ v : S, L v ≤ M v) (hOutside : ∀ v : S, v ∉ Q → M v = L v)
    (hkill : AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (M v)) = ⊥)
    [∀ v : S, Module.Finite K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D M)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))] :
    Module.finrank K (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D M) +
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (L v))) =
      Module.finrank K (polarizedAdjointPlus J) +
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
          (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) +
        ∑ v ∈ Q, (Module.finrank K (M v) - Module.finrank K (L v)) := by
  have hsurj : Function.Surjective
      (((groupCohomology.H1π (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))).hom.comp
          (localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D M).subtype
        ).codRestrict
        (AdjointSelmerVanishing.selmerSubmodule (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D M)
        (fun f ↦ f.2)) := fun ⟨x, hx⟩ ↦ by
    induction x using groupCohomology.H1_induction_on with
    | h f => exact ⟨⟨f, hx⟩, rfl⟩
  have hfinM : Module.Finite K
      (AdjointSelmerVanishing.selmerSubmodule (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D M) :=
    Module.Finite.of_surjective _ hsurj
  have hframed := finrank_localConditionCocycles₁_polarizedAdjointPlus h2 hsd hschur D M
  have hkill_dim := finrank_selmerSubmodule_of_dual_killed
    (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) Adual D B hB hPT L M Q hLM hOutside hkill
  omega

end AuxiliaryPrimeControl

/-! ### Section 4: Explicit Non-Degenerate Witness -/

section NonDegenerateWitness

/-- Non-vacuity witness: concrete `Sp₂(ℚ)` polarized deformation tangent space (`dim ad⁺(J) = 3`),
explicit nonzero constrained polarized first-order deformation, and nonvanishing cohomology class
under `constrainedPolarizedDeformationQuotEquivSelmer`. -/
private example :
    ∃ (G : Type) (_ : Group G) (ρ : G →* GL (Fin 2) ℚ) (χ : G →* ℚˣ) (J : GL (Fin 2) ℚ)
      (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
      (d : ConstrainedPolarizedDeformation ρ χ J hsd (fun _ : Unit ↦ (⊥ : Subgroup G))
        (fun _ ↦ ⊤)),
      (J : Matrix (Fin 2) (Fin 2) ℚ)ᵀ = -(J : Matrix (Fin 2) (Fin 2) ℚ) ∧
      Module.finrank ℚ (polarizedAdjointPlus J) = 3 ∧
      (constrainedPolarizedDeformationQuotEquivSelmer ρ χ J hsd
        (fun _ : Unit ↦ (⊥ : Subgroup G)) (fun _ ↦ ⊤) (Quot.mk _ d)).1 ≠ 0 := by
  let Jmat : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
  let J : GL (Fin 2) ℚ :=
    { val := Jmat
      inv := -Jmat
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Jmat, Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Jmat, Matrix.mul_apply, Fin.sum_univ_two] }
  have hJT : (J : Matrix (Fin 2) (Fin 2) ℚ)ᵀ = -(J : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Jmat]
  let G := Multiplicative ℤ
  let ρ : G →* GL (Fin 2) ℚ := 1
  let χ : G →* ℚˣ := 1
  have hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J := by
    rw [isConjugateSelfDual_iff_pairing]
    intro _
    simp [ρ, χ]
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hdim : Module.finrank ℚ (polarizedAdjointPlus J) = 3 := by
    have h := finrank_polarizedAdjointPlus_symplectic (K := ℚ) (ι := Fin 2) h2 hJT
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    rw [hcard] at h
    omega
  let Xmat : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
  have hXmem : Xmat ∈ polarizedAdjointPlus J := by
    rw [mem_polarizedAdjointPlus_iff_pairing]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Jmat, Xmat, Matrix.mul_apply, Fin.sum_univ_two]
  let X : polarizedAdjointPlus J := ⟨Xmat, hXmem⟩
  let A := Rep.of (polarizedAdjointPlusRep ρ χ J hsd)
  let φ : groupCohomology.cocycles₁ A :=
    ⟨fun g ↦ ((Multiplicative.toAdd (α := ℤ) g : ℤ) : ℚ) • X, by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro g₁ g₂
      change ((Multiplicative.toAdd (α := ℤ) (g₁ * g₂) : ℤ) : ℚ) • X =
        polarizedAdjointPlusRep ρ χ J hsd g₁
            (((Multiplicative.toAdd (α := ℤ) g₂ : ℤ) : ℚ) • X) +
          ((Multiplicative.toAdd (α := ℤ) g₁ : ℤ) : ℚ) • X
      have hact : polarizedAdjointPlusRep ρ χ J hsd g₁
            (((Multiplicative.toAdd (α := ℤ) g₂ : ℤ) : ℚ) • X) =
          ((Multiplicative.toAdd (α := ℤ) g₂ : ℤ) : ℚ) • X := by
        apply Subtype.ext
        rw [polarizedAdjointPlusRep_apply, adjointRep_apply]
        simp [ρ]
      rw [hact, toAdd_mul, Int.cast_add, add_smul, add_comm]⟩
  let f : localConditionCocycles₁ A (fun _ : Unit ↦ (⊥ : Subgroup G)) (fun _ ↦ ⊤) :=
    ⟨φ, (mem_localConditionCocycles₁_iff A _ _ φ).mpr fun _ ↦ Submodule.mem_top⟩
  let d := (constrainedPolarizedDeformationEquivCocycles₁ ρ χ J hsd
    (fun _ : Unit ↦ (⊥ : Subgroup G)) (fun _ ↦ ⊤)).symm f
  refine ⟨G, inferInstance, ρ, χ, J, hsd, d, hJT, hdim, ?_⟩
  intro h0
  have hφ0 : groupCohomology.H1π A φ = 0 := by
    have heq := (constrainedPolarizedDeformationEquivCocycles₁ ρ χ J hsd
      (fun _ : Unit ↦ (⊥ : Subgroup G)) (fun _ ↦ ⊤)).apply_symm_apply f
    have hval : polarizedDeformationEquivCocycles₁ ρ χ J hsd d.toPolarizedDeformation = φ :=
      congrArg Subtype.val heq
    rw [← hval]
    exact h0
  obtain ⟨Y, hY⟩ := (groupCohomology.H1π_eq_zero_iff φ).mp hφ0
  have hY1 : A.ρ (Multiplicative.ofAdd (1 : ℤ)) Y - Y = φ.1 (Multiplicative.ofAdd (1 : ℤ)) :=
    congrFun hY (Multiplicative.ofAdd (1 : ℤ))
  have h1 := congrArg (fun M : polarizedAdjointPlus J ↦ M.1 0 0) hY1
  have hactY : (polarizedAdjointPlusRep ρ χ J hsd (Multiplicative.ofAdd (1 : ℤ)) Y).1 = Y.1 := by
    rw [polarizedAdjointPlusRep_apply, adjointRep_apply]
    simp [ρ]
  change (polarizedAdjointPlusRep ρ χ J hsd (Multiplicative.ofAdd (1 : ℤ)) Y).1 0 0 - Y.1 0 0 =
    ((1 : ℚ) • Xmat) 0 0 at h1
  rw [hactY, sub_self] at h1
  norm_num [Xmat] at h1

end NonDegenerateWitness

end PaperLib.PolarizedDeformationTangent
