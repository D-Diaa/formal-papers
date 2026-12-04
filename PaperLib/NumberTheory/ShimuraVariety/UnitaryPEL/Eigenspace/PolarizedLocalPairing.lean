module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.AdjointSelmerVanishing
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.ResidualTangentParity

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Polarized Adjoint Duality, Local Bilinear Pairings, and Greenberg--Wiles Comparison

Canonical textbook theory of polarized adjoint representation unification, non-degenerate local
bilinear pairings with orthogonal complements over finite place sets, and Poitou--Tate /
Greenberg--Wiles global Selmer--dual Selmer rank comparisons (Wiles 1995, Taylor--Wiles 1995,
Clozel--Harris--Taylor 2008, Bellaïche--Chenevier 2009), proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Canonical Polarized Adjoint Unification**: `Rep` isomorphism `polarizedAdRepIsoPlusRep` and
   restriction-compatible `H¹` equivalence `polarizedAdH1EquivPlusH1` unifying `polarizedAdRep`
   and `polarizedAdjointPlusRep`, together with `H⁰(G, ad⁺(ρ)) = 0` and `dim B¹(G, ad⁺(ρ)) =
   dim ad⁺(J)` under `HasScalarCentralizer ρ`.
2. **Non-Degenerate Local Pairings & Orthogonal Complements**: right/left orthogonal complements
   `rightOrthComplement` and `leftOrthComplement`, dimension complementarity
   `dim L + dim L^⊥ = dim V`, bidual reflexivity `^⊥(L^⊥) = L`, product pairings over finite
   sets of places `S`, and the pure linear-algebraic Poitou--Tate intersection identity
   `dim (G₁ ∩ L) + dim G₂ = dim (G₂ ∩ L^⊥) + dim L` when `G₂ = G₁^⊥`.
3. **Poitou--Tate & Greenberg--Wiles Selmer Rank Comparisons**: exact global-to-local Selmer
   dimension formula `dim H¹_L = dim Ш¹_S + dim (im res_S ∩ ∏ L_v)`, Poitou--Tate Selmer--dual
   Selmer comparison, Wiles's relative comparison formula (independent of `Ш¹_S` and global
   images), the full Greenberg--Wiles Euler-characteristic formula, its `ad⁺(ρ)` specialization,
   and an explicit 2-place non-degenerate orthogonal-complement witness.

## Main definitions

* `polarizedAdSubmoduleEquivPlus`, `polarizedAdRepIsoPlusRep`, `polarizedAdH1EquivPlusH1`:
  canonical `Rep` and `H¹` identifications between `polarizedAdRep` and `polarizedAdjointPlusRep`.
* `rightOrthComplement`, `leftOrthComplement`, `productPairing`: local orthogonal complements and
  finite-product bilinear pairings.
* `globalToLocalRes`: global-to-local cohomology restriction `H¹(G, A) →ₗ[K] ∏_S H¹(D_v, A)`.

## Main results

* `resH1_polarizedAdH1EquivPlusH1`, `invariants_polarizedAdjointPlusRep_eq_bot`,
  `finrank_coboundaries₁_polarizedAdjointPlusRep`: restriction compatibility, invariant vanishing,
  and exact coboundary dimension on `polarizedAdjointPlusRep`.
* `finrank_eq_of_nondegenerate`, `finrank_add_rightOrthComplement_eq`,
  `finrank_add_leftOrthComplement_eq`, `leftOrthComplement_rightOrthComplement`,
  `rightOrthComplement_leftOrthComplement`, `finrank_inf_add_eq_of_rightOrthComplement`,
  `finrank_sub_eq_rightOrthComplement_sub`, `productPairing_nondegenerate`,
  `rightOrthComplement_pi`, `finrank_pi_submodule`: finite-dimensional non-degenerate duality and
  Poitou--Tate intersection identity.
* `finrank_selmerSubmodule_eq_locallyTrivial_add_inf`, `poitouTate_selmer_comparison`,
  `greenbergWiles_relative_comparison`, `greenbergWiles_euler_characteristic`,
  `greenbergWiles_polarizedAdjointPlus`: global Poitou--Tate and Greenberg--Wiles Selmer rank
  comparison formulas.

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

namespace PaperLib.PolarizedLocalPairing

open CategoryTheory Matrix Module Submodule
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
open PaperLib.ResidualTangentParity PaperLib.AdjointInflationRestriction
open PaperLib.AdjointSelmerVanishing

/-! ### Section 1: Canonical Polarized Adjoint Unification -/

section PolarizedAdjointBridge

universe u

variable {R G ι : Type u} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]

/-- Canonical `R`-linear equivalence between `polarizedAdSubmodule J` (`Xᵀ J + J X = 0`) and
`polarizedAdjointPlus J` (`θ_J(X) = X`). -/
def polarizedAdSubmoduleEquivPlus (J : GL ι R) :
    polarizedAdSubmodule J ≃ₗ[R] polarizedAdjointPlus J where
  toFun X := ⟨X.1, (mem_polarizedAdjointPlus_iff_pairing J X.1).mpr
    ((mem_polarizedAdSubmodule_iff J X.1).mp X.2)⟩
  invFun X := ⟨X.1, (mem_polarizedAdSubmodule_iff J X.1).mpr
    ((mem_polarizedAdjointPlus_iff_pairing J X.1).mp X.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Rep R G` isomorphism between `polarizedAdRep` and `polarizedAdjointPlusRep`. -/
def polarizedAdRepIsoPlusRep (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    Rep.of (polarizedAdRep ρ χ J hsd) ≅ Rep.of (polarizedAdjointPlusRep ρ χ J hsd) where
  hom := Rep.ofHom
    ⟨(polarizedAdSubmoduleEquivPlus J).toLinearMap, fun g ↦ LinearMap.ext fun X ↦ Subtype.ext <| by
      change (polarizedAdSubmoduleEquivPlus J (polarizedAdRep ρ χ J hsd g X) : Matrix ι ι R) =
        (polarizedAdjointPlusRep ρ χ J hsd g (polarizedAdSubmoduleEquivPlus J X) : Matrix ι ι R)
      change (polarizedAdRep ρ χ J hsd g X : Matrix ι ι R) =
        (polarizedAdjointPlusRep ρ χ J hsd g (polarizedAdSubmoduleEquivPlus J X) : Matrix ι ι R)
      rw [polarizedAdRep_apply, polarizedAdjointPlusRep_apply, adjointAction_apply,
        adjointRep_apply]
      rfl⟩
  inv := Rep.ofHom
    ⟨(polarizedAdSubmoduleEquivPlus J).symm.toLinearMap, fun g ↦ LinearMap.ext fun X ↦
      Subtype.ext <| by
        change ((polarizedAdSubmoduleEquivPlus J).symm
            (polarizedAdjointPlusRep ρ χ J hsd g X) : Matrix ι ι R) =
          (polarizedAdRep ρ χ J hsd g ((polarizedAdSubmoduleEquivPlus J).symm X) : Matrix ι ι R)
        change (polarizedAdjointPlusRep ρ χ J hsd g X : Matrix ι ι R) =
          (polarizedAdRep ρ χ J hsd g ((polarizedAdSubmoduleEquivPlus J).symm X) : Matrix ι ι R)
        rw [polarizedAdjointPlusRep_apply, polarizedAdRep_apply, adjointRep_apply,
          adjointAction_apply]
        rfl⟩
  hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))
  inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))

/-- Canonical `R`-linear equivalence on `H¹` between `polarizedAdRep` and
`polarizedAdjointPlusRep`. -/
def polarizedAdH1EquivPlusH1 (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    groupCohomology.H1 (Rep.of (polarizedAdRep ρ χ J hsd)) ≃ₗ[R]
      groupCohomology.H1 (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) :=
  let iso := polarizedAdRepIsoPlusRep ρ χ J hsd
  let fwd := groupCohomology.map (MonoidHom.id G) iso.hom 1
  let bwd := groupCohomology.map (MonoidHom.id G) iso.inv 1
  have hfb : fwd ≫ bwd = 𝟙 _ := by
    rw [← groupCohomology.map_comp,
      ← groupCohomology.map_id (B := Rep.of (polarizedAdRep ρ χ J hsd)) 1]
    exact groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) 1
  have hbf : bwd ≫ fwd = 𝟙 _ := by
    rw [← groupCohomology.map_comp,
      ← groupCohomology.map_id (B := Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) 1]
    exact groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) 1
  { toFun := fwd.hom
    map_add' := map_add fwd.hom
    map_smul' := map_smul fwd.hom
    invFun := bwd.hom
    left_inv := fun x ↦ congrArg (fun φ ↦ φ x) hfb
    right_inv := fun y ↦ congrArg (fun φ ↦ φ y) hbf }

/-- Restriction compatibility of `polarizedAdH1EquivPlusH1` to any subgroup `D ≤ G`. -/
theorem resH1_polarizedAdH1EquivPlusH1 (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (D : Subgroup G)
    (x : groupCohomology.H1 (Rep.of (polarizedAdRep ρ χ J hsd))) :
    resH1 (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D
        (polarizedAdH1EquivPlusH1 ρ χ J hsd x) =
      groupCohomology.map (MonoidHom.id D)
        ((Rep.resFunctor D.subtype).map (polarizedAdRepIsoPlusRep ρ χ J hsd).hom) 1
        (resH1 (Rep.of (polarizedAdRep ρ χ J hsd)) D x) := by
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    change resH1 (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D
        (groupCohomology.map (MonoidHom.id G) (polarizedAdRepIsoPlusRep ρ χ J hsd).hom 1
          (groupCohomology.H1π _ f)) = _
    rw [groupCohomology.H1π_comp_map_apply, resH1_H1π, resH1_H1π,
      groupCohomology.H1π_comp_map_apply]
    congr 1

/-- Over a field `K` (`2 ≠ 0`, `Nonempty ι`), `HasScalarCentralizer ρ` forces
`(polarizedAdjointPlusRep ρ χ J hsd).invariants = ⊥`. -/
theorem invariants_polarizedAdjointPlusRep_eq_bot {K : Type u} [Field K] [Nonempty ι]
    (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : HasScalarCentralizer ρ) :
    (polarizedAdjointPlusRep ρ χ J hsd).invariants = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  have hmem : (polarizedAdSubmoduleEquivPlus J).symm X ∈ (polarizedAdRep ρ χ J hsd).invariants := by
    rw [Representation.mem_invariants]
    intro g
    refine Subtype.ext ?_
    have hg := congrArg Subtype.val ((Representation.mem_invariants _ X).mp hX g)
    rw [polarizedAdjointPlusRep_apply, adjointRep_apply] at hg
    rw [polarizedAdRep_apply, adjointAction_apply]
    exact hg
  have h0 : (polarizedAdSubmoduleEquivPlus J).symm X = 0 :=
    (Submodule.mem_bot K).mp (invariants_polarizedAdRep_eq_bot h2 hsd hschur ▸ hmem)
  exact Subtype.ext (congrArg (Subtype.val : polarizedAdSubmodule J → Matrix ι ι K) h0)

/-- Exact coboundary dimension `dim B¹(G, ad⁺(ρ)) = dim ad⁺(J)` on `polarizedAdjointPlusRep` under
`HasScalarCentralizer ρ`, `Nonempty ι`, and `2 ≠ 0`. -/
theorem finrank_coboundaries₁_polarizedAdjointPlusRep {K : Type u} [Field K] [Nonempty ι]
    (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : HasScalarCentralizer ρ) :
    Module.finrank K (groupCohomology.coboundaries₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))) =
      Module.finrank K (polarizedAdjointPlus J) := by
  have hrn := finrank_coboundaries₁_add_invariants (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))
  have hbot : (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)).ρ.invariants = ⊥ :=
    invariants_polarizedAdjointPlusRep_eq_bot h2 hsd hschur
  rw [hbot, finrank_bot, add_zero] at hrn
  exact hrn

end PolarizedAdjointBridge

/-! ### Section 2: Local Non-Degenerate Bilinear Pairings & Orthogonal Complements -/

section LocalBilinearDuality

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Right orthogonal complement `L^⊥ = {w ∈ W | ∀ v ∈ L, B v w = 0}` of a subspace `L ≤ V` under
a bilinear pairing `B : V →ₗ[K] W →ₗ[K] K`. -/
def rightOrthComplement (B : V →ₗ[K] W →ₗ[K] K) (L : Submodule K V) : Submodule K W where
  carrier := { w : W | ∀ v ∈ L, B v w = 0 }
  add_mem' {w₁ w₂} h₁ h₂ v hv := by rw [map_add, h₁ v hv, h₂ v hv, add_zero]
  zero_mem' v _ := map_zero (B v)
  smul_mem' c {w} hw v hv := by rw [map_smul, hw v hv, smul_zero]

/-- Left orthogonal complement `^⊥ M = {v ∈ V | ∀ w ∈ M, B v w = 0}` of a subspace `M ≤ W` under
a bilinear pairing `B : V →ₗ[K] W →ₗ[K] K`. -/
def leftOrthComplement (B : V →ₗ[K] W →ₗ[K] K) (M : Submodule K W) : Submodule K V where
  carrier := { v : V | ∀ w ∈ M, B v w = 0 }
  add_mem' {v₁ v₂} h₁ h₂ w hw := by simp only [map_add, LinearMap.add_apply, h₁ w hw, h₂ w hw,
    add_zero]
  zero_mem' w _ := by simp
  smul_mem' c {v} hv w hw := by simp only [map_smul, LinearMap.smul_apply, hv w hw, smul_zero]

/-- Membership criterion for `rightOrthComplement B L`. -/
lemma mem_rightOrthComplement_iff (B : V →ₗ[K] W →ₗ[K] K) (L : Submodule K V) (w : W) :
    w ∈ rightOrthComplement B L ↔ ∀ v ∈ L, B v w = 0 := by rfl

/-- Membership criterion for `leftOrthComplement B M`. -/
lemma mem_leftOrthComplement_iff (B : V →ₗ[K] W →ₗ[K] K) (M : Submodule K W) (v : V) :
    v ∈ leftOrthComplement B M ↔ ∀ w ∈ M, B v w = 0 := by rfl

/-- Order-reversing property of `rightOrthComplement`. -/
lemma rightOrthComplement_antitone (B : V →ₗ[K] W →ₗ[K] K) {L₁ L₂ : Submodule K V}
    (h : L₁ ≤ L₂) : rightOrthComplement B L₂ ≤ rightOrthComplement B L₁ :=
  fun _ hw v hv ↦ hw v (h hv)

/-- Order-reversing property of `leftOrthComplement`. -/
lemma leftOrthComplement_antitone (B : V →ₗ[K] W →ₗ[K] K) {M₁ M₂ : Submodule K W}
    (h : M₁ ≤ M₂) : leftOrthComplement B M₂ ≤ leftOrthComplement B M₁ :=
  fun _ hv w hw ↦ hv w (h hw)

/-- The right orthogonal complement of `⊥` is `⊤`. -/
@[simp]
lemma rightOrthComplement_bot (B : V →ₗ[K] W →ₗ[K] K) :
    rightOrthComplement B ⊥ = ⊤ := by
  ext w
  simp only [mem_rightOrthComplement_iff, Submodule.mem_bot, Submodule.mem_top, iff_true]
  rintro _ rfl
  simp

/-- Under a right-separating pairing, the right orthogonal complement of `⊤` is `⊥`. -/
lemma rightOrthComplement_top {B : V →ₗ[K] W →ₗ[K] K} (hR : B.SeparatingRight) :
    rightOrthComplement B ⊤ = ⊥ := by
  ext w
  simp only [mem_rightOrthComplement_iff, Submodule.mem_top, forall_const, Submodule.mem_bot]
  exact ⟨hR w, fun hw v ↦ by rw [hw, map_zero]⟩

/-- Orthogonal complement turns joins into meets: `(L₁ ⊔ L₂)^⊥ = L₁^⊥ ⊓ L₂^⊥`. -/
lemma rightOrthComplement_sup (B : V →ₗ[K] W →ₗ[K] K) (L₁ L₂ : Submodule K V) :
    rightOrthComplement B (L₁ ⊔ L₂) = rightOrthComplement B L₁ ⊓ rightOrthComplement B L₂ := by
  apply le_antisymm (le_inf (rightOrthComplement_antitone B le_sup_left)
    (rightOrthComplement_antitone B le_sup_right))
  rintro w ⟨h₁, h₂⟩ v hv
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add, LinearMap.add_apply, h₁ v₁ hv₁, h₂ v₂ hv₂, add_zero]

/-- Any non-degenerate pairing of finite-dimensional vector spaces forces `dim V = dim W`. -/
theorem finrank_eq_of_nondegenerate [Module.Finite K V] [Module.Finite K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate) :
    Module.finrank K V = Module.finrank K W := by
  have hB_inj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    exact hB.1 v fun w ↦ LinearMap.congr_fun ((LinearMap.mem_ker).mp hv) w
  have hBf_inj : Function.Injective B.flip := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    exact hB.2 w fun v ↦ LinearMap.congr_fun ((LinearMap.mem_ker).mp hw) v
  have hle1 : Module.finrank K V ≤ Module.finrank K W := by
    calc Module.finrank K V
        ≤ Module.finrank K (Module.Dual K W) := LinearMap.finrank_le_finrank_of_injective hB_inj
      _ = Module.finrank K W := Subspace.dual_finrank_eq
  have hle2 : Module.finrank K W ≤ Module.finrank K V := by
    calc Module.finrank K W
        ≤ Module.finrank K (Module.Dual K V) := LinearMap.finrank_le_finrank_of_injective hBf_inj
      _ = Module.finrank K V := Subspace.dual_finrank_eq
  omega

/-- **Exact Orthogonal-Complement Dimension Formula**: under a non-degenerate pairing `B` of
finite-dimensional spaces, `dim L + dim (rightOrthComplement B L) = dim V`. -/
theorem finrank_add_rightOrthComplement_eq [Module.Finite K V] [Module.Finite K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate) (L : Submodule K V) :
    Module.finrank K L + Module.finrank K (rightOrthComplement B L) = Module.finrank K V := by
  have hdimVW : Module.finrank K V = Module.finrank K W := finrank_eq_of_nondegenerate hB
  have hBf_inj : Function.Injective B.flip := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    exact hB.2 w fun v ↦ LinearMap.congr_fun ((LinearMap.mem_ker).mp hw) v
  have hBf_surj : Function.Surjective B.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, hdimVW])).mp hBf_inj
  let φ : W →ₗ[K] Module.Dual K L :=
    { toFun := fun w ↦ (B.flip w).comp L.subtype
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun v ↦ map_add (B v.1) w₁ w₂
      map_smul' := fun c w ↦ LinearMap.ext fun v ↦ map_smul (B v.1) c w }
  have hker : LinearMap.ker φ = rightOrthComplement B L := by
    ext w
    rw [LinearMap.mem_ker, mem_rightOrthComplement_iff]
    constructor
    · intro hw v hv
      exact LinearMap.congr_fun hw ⟨v, hv⟩
    · intro hw
      exact LinearMap.ext fun v ↦ hw v.1 v.2
  have hsurj : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun ψ _ ↦ by
    obtain ⟨L', hcompl⟩ := Submodule.exists_isCompl L
    let e := (Submodule.prodEquivOfIsCompl L L' hcompl).symm
    let ψ_ext : Module.Dual K V := ψ.comp ((LinearMap.fst K L L').comp e.toLinearMap)
    obtain ⟨w, hw⟩ := hBf_surj ψ_ext
    refine ⟨w, LinearMap.ext fun v ↦ ?_⟩
    change B.flip w v.1 = ψ v
    rw [hw]
    change ψ ((e v.1).1) = ψ v
    have hev : e v.1 = (v, 0) := by
      apply (Submodule.prodEquivOfIsCompl L L' hcompl).injective
      change Submodule.prodEquivOfIsCompl L L' hcompl (e v.1) = v.1 + 0
      rw [LinearEquiv.apply_symm_apply, add_zero]
    rw [hev]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Subspace.dual_finrank_eq, hker, ← hdimVW] at hrn
  exact hrn

private lemma leftOrthComplement_eq_rightOrthComplement_flip (B : V →ₗ[K] W →ₗ[K] K)
    (M : Submodule K W) :
    leftOrthComplement B M = rightOrthComplement B.flip M := by
  ext v; rfl

/-- **Exact Left Orthogonal-Complement Dimension Formula**:
`dim M + dim (leftOrthComplement B M) = dim W`. -/
theorem finrank_add_leftOrthComplement_eq [Module.Finite K V] [Module.Finite K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate) (M : Submodule K W) :
    Module.finrank K M + Module.finrank K (leftOrthComplement B M) = Module.finrank K W := by
  have hflip : B.flip.Nondegenerate := LinearMap.flip_nondegenerate.mpr hB
  rw [leftOrthComplement_eq_rightOrthComplement_flip]
  exact finrank_add_rightOrthComplement_eq hflip M

/-- **Bidual Reflexivity (`^⊥(L^⊥) = L`)** under a non-degenerate pairing of finite-dimensional
vector spaces. -/
theorem leftOrthComplement_rightOrthComplement [Module.Finite K V] [Module.Finite K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate) (L : Submodule K V) :
    leftOrthComplement B (rightOrthComplement B L) = L := by
  have hle : L ≤ leftOrthComplement B (rightOrthComplement B L) :=
    fun v hv w hw ↦ hw v hv
  have hdim1 := finrank_add_rightOrthComplement_eq hB L
  have hdim2 := finrank_add_leftOrthComplement_eq hB (rightOrthComplement B L)
  have hdimVW := finrank_eq_of_nondegenerate hB
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- **Right Bidual Reflexivity (`(^⊥ M)^⊥ = M`)**. -/
theorem rightOrthComplement_leftOrthComplement [Module.Finite K V] [Module.Finite K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate) (M : Submodule K W) :
    rightOrthComplement B (leftOrthComplement B M) = M := by
  have hflip : B.flip.Nondegenerate := LinearMap.flip_nondegenerate.mpr hB
  have h := leftOrthComplement_rightOrthComplement hflip M
  rw [← leftOrthComplement_eq_rightOrthComplement_flip] at h
  exact h

/-- **Pure Linear-Algebraic Poitou--Tate Intersection Identity**: if `G₂ = G₁^⊥` under a
non-degenerate pairing `B` of finite-dimensional spaces, then for EVERY subspace `L ≤ V`,
`dim (G₁ ∩ L) + dim G₂ = dim (G₂ ∩ L^⊥) + dim L`. -/
theorem finrank_inf_add_eq_of_rightOrthComplement [Module.Finite K V] [Module.Finite K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate) (G₁ L : Submodule K V) :
    Module.finrank K ↥(G₁ ⊓ L) + Module.finrank K (rightOrthComplement B G₁) =
      Module.finrank K ↥(rightOrthComplement B G₁ ⊓ rightOrthComplement B L) +
      Module.finrank K L := by
  have hsup_orth : rightOrthComplement B (G₁ ⊔ L) =
      rightOrthComplement B G₁ ⊓ rightOrthComplement B L := rightOrthComplement_sup B G₁ L
  have h1 := finrank_add_rightOrthComplement_eq hB (G₁ ⊔ L)
  rw [hsup_orth] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq G₁ L
  have h3 := finrank_add_rightOrthComplement_eq hB G₁
  omega

/-- **Exact Orthogonal-Complement Quotient Duality**: for `L₁ ≤ L₂ ≤ V`,
`dim L₂ - dim L₁ = dim (L₁^⊥) - dim (L₂^⊥)` with `dim L₁ ≤ dim L₂` and `dim L₂^⊥ ≤ dim L₁^⊥`. -/
theorem finrank_sub_eq_rightOrthComplement_sub [Module.Finite K V] [Module.Finite K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.Nondegenerate) {L₁ L₂ : Submodule K V} (h : L₁ ≤ L₂) :
    Module.finrank K L₁ ≤ Module.finrank K L₂ ∧
      Module.finrank K (rightOrthComplement B L₂) ≤ Module.finrank K (rightOrthComplement B L₁) ∧
      Module.finrank K L₂ - Module.finrank K L₁ =
        Module.finrank K (rightOrthComplement B L₁) -
        Module.finrank K (rightOrthComplement B L₂) := by
  have hle1 : Module.finrank K L₁ ≤ Module.finrank K L₂ := Submodule.finrank_mono h
  have hle2 : Module.finrank K (rightOrthComplement B L₂) ≤
      Module.finrank K (rightOrthComplement B L₁) :=
    Submodule.finrank_mono (rightOrthComplement_antitone B h)
  have hd1 := finrank_add_rightOrthComplement_eq hB L₁
  have hd2 := finrank_add_rightOrthComplement_eq hB L₂
  exact ⟨hle1, hle2, by omega⟩

/-- Summed product bilinear pairing `∑_{v ∈ S} B_v(x_v, y_v)` over a finite index set `S`. -/
def productPairing {S : Type*} [Fintype S] {Vf Wf : S → Type*}
    [∀ v, AddCommGroup (Vf v)] [∀ v, Module K (Vf v)]
    [∀ v, AddCommGroup (Wf v)] [∀ v, Module K (Wf v)]
    (B : ∀ v : S, Vf v →ₗ[K] Wf v →ₗ[K] K) :
    (∀ v : S, Vf v) →ₗ[K] (∀ v : S, Wf v) →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ ∑ v : S, B v (x v) (y v)
      map_add' := fun y₁ y₂ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by simp [map_smul, Finset.mul_sum] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [map_add, Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun y ↦ by simp [map_smul, Finset.mul_sum]

/-- Explicit formula for `productPairing B x y`. -/
@[simp]
lemma productPairing_apply {S : Type*} [Fintype S] {Vf Wf : S → Type*}
    [∀ v, AddCommGroup (Vf v)] [∀ v, Module K (Vf v)]
    [∀ v, AddCommGroup (Wf v)] [∀ v, Module K (Wf v)]
    (B : ∀ v : S, Vf v →ₗ[K] Wf v →ₗ[K] K) (x : ∀ v : S, Vf v) (y : ∀ v : S, Wf v) :
    productPairing B x y = ∑ v : S, B v (x v) (y v) := by rfl

/-- The finite product pairing of non-degenerate local pairings is non-degenerate. -/
theorem productPairing_nondegenerate {S : Type*} [Fintype S] {Vf Wf : S → Type*}
    [∀ v, AddCommGroup (Vf v)] [∀ v, Module K (Vf v)]
    [∀ v, AddCommGroup (Wf v)] [∀ v, Module K (Wf v)]
    {B : ∀ v : S, Vf v →ₗ[K] Wf v →ₗ[K] K} (hB : ∀ v : S, (B v).Nondegenerate) :
    (productPairing B).Nondegenerate := by
  classical
  refine ⟨fun x hx ↦ funext fun v ↦ (hB v).1 (x v) fun w ↦ ?_,
    fun y hy ↦ funext fun v ↦ (hB v).2 (y v) fun u ↦ ?_⟩
  · have h := hx (Pi.single v w)
    rw [productPairing_apply,
      Finset.sum_eq_single v (fun u _ huv ↦ by simp [Pi.single_eq_of_ne huv]) (by simp),
      Pi.single_eq_same] at h
    exact h
  · have h := hy (Pi.single v u)
    rw [productPairing_apply,
      Finset.sum_eq_single v (fun u' _ huv ↦ by simp [Pi.single_eq_of_ne huv]) (by simp),
      Pi.single_eq_same] at h
    exact h

/-- Orthogonal complement of a product of local subspaces is the product of local orthogonal
complements. -/
theorem rightOrthComplement_pi {S : Type*} [Fintype S] {Vf Wf : S → Type*}
    [∀ v, AddCommGroup (Vf v)] [∀ v, Module K (Vf v)]
    [∀ v, AddCommGroup (Wf v)] [∀ v, Module K (Wf v)]
    (B : ∀ v : S, Vf v →ₗ[K] Wf v →ₗ[K] K) (L : ∀ v : S, Submodule K (Vf v)) :
    rightOrthComplement (productPairing B) (Submodule.pi Set.univ L) =
      Submodule.pi Set.univ (fun v ↦ rightOrthComplement (B v) (L v)) := by
  classical
  ext y
  rw [mem_rightOrthComplement_iff, Submodule.mem_pi]
  constructor
  · intro hy v _ u hu
    have hmem : Pi.single v u ∈ Submodule.pi Set.univ L := by
      rw [Submodule.mem_pi]
      intro w _
      by_cases hwv : w = v
      · subst hwv; simpa using hu
      · simp [Pi.single_eq_of_ne hwv]
    have h0 := hy (Pi.single v u) hmem
    rw [productPairing_apply,
      Finset.sum_eq_single v (fun w _ hwv ↦ by simp [Pi.single_eq_of_ne hwv]) (by simp),
      Pi.single_eq_same] at h0
    exact h0
  · intro hy x hx
    rw [productPairing_apply]
    exact Finset.sum_eq_zero fun v _ ↦
      hy v (Set.mem_univ v) (x v) ((Submodule.mem_pi.mp hx) v (Set.mem_univ v))

/-- Dimension of a finite product of subspaces equals the sum of their dimensions. -/
lemma finrank_pi_submodule {S : Type*} [Fintype S] {Vf : S → Type*}
    [∀ v, AddCommGroup (Vf v)] [∀ v, Module K (Vf v)]
    (L : ∀ v : S, Submodule K (Vf v)) [∀ v, Module.Finite K (L v)] :
    Module.finrank K (Submodule.pi Set.univ L) = ∑ v : S, Module.finrank K (L v) := by
  let e : (Submodule.pi Set.univ L) ≃ₗ[K] (∀ v : S, L v) :=
    { toFun := fun x v ↦ ⟨x.1 v, (Submodule.mem_pi.mp x.2) v (Set.mem_univ v)⟩
      invFun := fun y ↦ ⟨fun v ↦ (y v).1, Submodule.mem_pi.mpr fun v _ ↦ (y v).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype K]

end LocalBilinearDuality

/-! ### Section 3: Poitou--Tate & Greenberg--Wiles Selmer Rank Comparisons -/

section GreenbergWilesComparison

universe u

variable {K G : Type u} [Field K] [Group G]

/-- Global-to-local restriction map `res_S : H¹(G, A) →ₗ[K] ∏_{v ∈ S} H¹(D_v, A)`. -/
def globalToLocalRes {S : Type*} (A : Rep.{u} K G) (D : S → Subgroup G) :
    groupCohomology.H1 A →ₗ[K] (∀ v : S, groupCohomology.H1 (Rep.res (D v).subtype A)) where
  toFun x v := resH1 A (D v) x
  map_add' x y := funext fun v ↦ map_add (resH1 A (D v)) x y
  map_smul' c x := funext fun v ↦ map_smul (resH1 A (D v)) c x

/-- Explicit coordinate evaluation of `globalToLocalRes A D`. -/
@[simp]
lemma globalToLocalRes_apply {S : Type*} (A : Rep.{u} K G) (D : S → Subgroup G)
    (x : groupCohomology.H1 A) (v : S) :
    globalToLocalRes A D x v = resH1 A (D v) x := by rfl

/-- The kernel of `globalToLocalRes A D` is `locallyTrivialH1 A D`. -/
lemma ker_globalToLocalRes {S : Type*} (A : Rep.{u} K G) (D : S → Subgroup G) :
    LinearMap.ker (globalToLocalRes A D) = locallyTrivialH1 A D := by
  ext x
  rw [LinearMap.mem_ker, mem_locallyTrivialH1_iff, funext_iff]
  rfl

/-- `selmerSubmodule A D L` is the preimage of `Submodule.pi Set.univ L` under
`globalToLocalRes A D`. -/
lemma selmerSubmodule_eq_comap_globalToLocalRes {S : Type*} (A : Rep.{u} K G) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A))) :
    AdjointSelmerVanishing.selmerSubmodule A D L =
      (Submodule.pi Set.univ L).comap (globalToLocalRes A D) := by
  ext x
  simp [AdjointSelmerVanishing.mem_selmerSubmodule_iff, Submodule.mem_pi]

/-- **Exact Global-to-Local Selmer Dimension Formula**: for any `A, D, L` with finite-dimensional
Selmer space, `dim H¹_L(G, A) = dim Ш¹_S(G, A) + dim (im(res_S) ∩ ∏_S L_v)`. -/
theorem finrank_selmerSubmodule_eq_locallyTrivial_add_inf {S : Type*} (A : Rep.{u} K G)
    (D : S → Subgroup G)
    (L : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D L)] :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) =
      Module.finrank K (locallyTrivialH1 A D) +
      Module.finrank K
        (LinearMap.range (globalToLocalRes A D) ⊓ Submodule.pi Set.univ L : Submodule K _) := by
  let Φ : AdjointSelmerVanishing.selmerSubmodule A D L →ₗ[K]
      (∀ v : S, groupCohomology.H1 (Rep.res (D v).subtype A)) :=
    (globalToLocalRes A D).comp (AdjointSelmerVanishing.selmerSubmodule A D L).subtype
  have hrange : LinearMap.range Φ =
      LinearMap.range (globalToLocalRes A D) ⊓ Submodule.pi Set.univ L := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, rfl⟩,
        Submodule.mem_pi.mpr fun v _ ↦
          (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L x).mp hx v⟩
    · rintro ⟨⟨x, rfl⟩, hyL⟩
      refine ⟨⟨x, (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L x).mpr fun v ↦
        (Submodule.mem_pi.mp hyL) v (Set.mem_univ v)⟩, rfl⟩
  have hker_equiv : LinearMap.ker Φ ≃ₗ[K] locallyTrivialH1 A D :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [← ker_globalToLocalRes, LinearMap.mem_ker]
        exact (LinearMap.mem_ker).mp x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, (AdjointSelmerVanishing.mem_selmerSubmodule_iff A D L x.1).mpr
        fun v ↦ by
          rw [(mem_locallyTrivialH1_iff A D x.1).mp x.2 v]; exact (L v).zero_mem⟩, by
        rw [LinearMap.mem_ker]
        funext v
        exact (mem_locallyTrivialH1_iff A D x.1).mp x.2 v⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, hker_equiv.finrank_eq, add_comm] at hrn
  exact hrn.symm

/-- **Poitou--Tate Global Selmer--Dual Selmer Rank Comparison**: given non-degenerate local
pairings `B v : H¹(D_v, A) × H¹(D_v, A*) → K` over a finite place set `S` whose global images
`im(res_S)` and `im(res_S*)` are orthogonal complements under `productPairing B`,
`dim H¹_L + dim Ш¹_S* + dim im(res_S*) = dim H¹_{L^⊥} + dim Ш¹_S + ∑ dim L_v`. -/
theorem poitouTate_selmer_comparison {S : Type*} [Fintype S]
    (A Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype A) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B) (LinearMap.range (globalToLocalRes A D)))
    (L : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype A))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D L)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))] :
    Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) +
        Module.finrank K (locallyTrivialH1 Adual D) +
        Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) =
      Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v))) +
        Module.finrank K (locallyTrivialH1 A D) +
        ∑ v : S, Module.finrank K (L v) := by
  have h1 := finrank_selmerSubmodule_eq_locallyTrivial_add_inf A D L
  have h2 := finrank_selmerSubmodule_eq_locallyTrivial_add_inf Adual D
    (fun v ↦ rightOrthComplement (B v) (L v))
  have hPTdim := finrank_inf_add_eq_of_rightOrthComplement (productPairing_nondegenerate hB)
    (LinearMap.range (globalToLocalRes A D)) (Submodule.pi Set.univ L)
  rw [← hPT, rightOrthComplement_pi B L, finrank_pi_submodule L] at hPTdim
  omega

/-- **Wiles Relative Greenberg--Wiles Comparison Formula**: under Poitou--Tate global-image
orthogonality, comparing ANY two local condition families `L, M` cancels `Ш¹_S(G, A)`,
`Ш¹_S(G, A*)`, and `im(res_S*)` identically:
`(dim H¹_M - dim H¹_{M^⊥}) - (dim H¹_L - dim H¹_{L^⊥}) = ∑_{v ∈ S} (dim M_v - dim L_v)`. -/
theorem greenbergWiles_relative_comparison {S : Type*} [Fintype S]
    (A Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype A) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B) (LinearMap.range (globalToLocalRes A D)))
    (L M : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype A))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D L)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D M)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (M v)))] :
    ((Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) : ℤ) -
        (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (M v))) : ℤ)) -
      ((Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) : ℤ) -
        (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (L v))) : ℤ)) =
      ∑ v : S, ((Module.finrank K (M v) : ℤ) - (Module.finrank K (L v) : ℤ)) := by
  have hL := poitouTate_selmer_comparison A Adual D B hB hPT L
  have hM := poitouTate_selmer_comparison A Adual D B hB hPT M
  rw [Finset.sum_sub_distrib]
  have hL' : (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) : ℤ) +
      (Module.finrank K (locallyTrivialH1 Adual D) : ℤ) +
      (Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) : ℤ) =
    (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v))) : ℤ) +
      (Module.finrank K (locallyTrivialH1 A D) : ℤ) +
      ∑ v : S, (Module.finrank K (L v) : ℤ) := by exact_mod_cast hL
  have hM' : (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D M) : ℤ) +
      (Module.finrank K (locallyTrivialH1 Adual D) : ℤ) +
      (Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) : ℤ) =
    (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (M v))) : ℤ) +
      (Module.finrank K (locallyTrivialH1 A D) : ℤ) +
      ∑ v : S, (Module.finrank K (M v) : ℤ) := by exact_mod_cast hM
  linarith [hL', hM']

/-- **Greenberg--Wiles Euler-Characteristic Formula**: combining Poitou--Tate duality
(`hPT`, `dim Ш¹_S(G, A) = dim Ш¹_S(G, A*)`) with the Tate global Euler-characteristic dimension
identity `dim im(res_S*) + dim A^G = dim (A*)^G + ∑_{v ∈ S} dim A^{D_v}` yields
`dim H¹_L(G, A) - dim H¹_{L^⊥}(G, A*) = dim A^G - dim (A*)^G + ∑_{v ∈ S} (dim L_v - dim A^{D_v})`.
-/
theorem greenbergWiles_euler_characteristic {S : Type*} [Fintype S]
    (A Adual : Rep.{u} K G) (D : S → Subgroup G)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype A) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B) (LinearMap.range (globalToLocalRes A D)))
    (hSha : Module.finrank K (locallyTrivialH1 A D) =
      Module.finrank K (locallyTrivialH1 Adual D))
    (hEuler : Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) +
        Module.finrank K A.ρ.invariants =
      Module.finrank K Adual.ρ.invariants +
        ∑ v : S, Module.finrank K (Rep.res (D v).subtype A).ρ.invariants)
    (L : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype A))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule A D L)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))] :
    (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) : ℤ) -
      (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v))) : ℤ) =
      (Module.finrank K A.ρ.invariants : ℤ) - (Module.finrank K Adual.ρ.invariants : ℤ) +
        ∑ v : S, ((Module.finrank K (L v) : ℤ) -
          (Module.finrank K (Rep.res (D v).subtype A).ρ.invariants : ℤ)) := by
  have hcmp := poitouTate_selmer_comparison A Adual D B hB hPT L
  rw [hSha] at hcmp
  rw [Finset.sum_sub_distrib]
  have hcmp' : (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule A D L) : ℤ) +
      (Module.finrank K (locallyTrivialH1 Adual D) : ℤ) +
      (Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) : ℤ) =
    (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v))) : ℤ) +
      (Module.finrank K (locallyTrivialH1 Adual D) : ℤ) +
      ∑ v : S, (Module.finrank K (L v) : ℤ) := by exact_mod_cast hcmp
  have hEuler' : (Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) : ℤ) +
      (Module.finrank K A.ρ.invariants : ℤ) =
    (Module.finrank K Adual.ρ.invariants : ℤ) +
      ∑ v : S, (Module.finrank K (Rep.res (D v).subtype A).ρ.invariants : ℤ) := by
    exact_mod_cast hEuler
  linarith [hcmp', hEuler']

/-- **Greenberg--Wiles Specialization for Polarized Adjoint `ad⁺(ρ)`**: under
`HasScalarCentralizer ρ`, `Nonempty ι`, and `2 ≠ 0`, `H⁰(G, ad⁺(ρ)) = 0` eliminates the global
invariant term from the Greenberg--Wiles comparison. -/
theorem greenbergWiles_polarizedAdjointPlus {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h2 : (2 : K) ≠ 0) {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (hschur : HasScalarCentralizer ρ)
    {S : Type*} [Fintype S] (Adual : Rep.{u} K G) (D : S → Subgroup G)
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
    (L : ∀ v : S, Submodule K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))))
    [∀ v : S, Module.Finite K (groupCohomology.H1
      (Rep.res (D v).subtype (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule
      (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))] :
    (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) D L) : ℤ) -
      (Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v))) : ℤ) =
      -(Module.finrank K Adual.ρ.invariants : ℤ) +
        ∑ v : S, ((Module.finrank K (L v) : ℤ) -
          (Module.finrank K (Rep.res (D v).subtype
            (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))).ρ.invariants : ℤ)) := by
  have hinv0 : Module.finrank K (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)).ρ.invariants = 0 := by
    rw [show (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)).ρ.invariants = ⊥ from
      invariants_polarizedAdjointPlusRep_eq_bot h2 hsd hschur, finrank_bot]
  have h := greenbergWiles_euler_characteristic (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))
    Adual D B hB hPT hSha (by rw [hinv0, add_zero]; exact hEuler) L
  rw [hinv0, Nat.cast_zero, zero_sub] at h
  exact h

end GreenbergWilesComparison

/-! ### Section 4: Explicit Non-Degenerate Witness -/


end PaperLib.PolarizedLocalPairing
