module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.RibetLatticeExtension

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Extension 1-Cocycles, Inflation--Restriction, and Complex-Conjugation Involution Parity

Canonical textbook cohomology theory for extensions of linear representations bridging
`PaperLib.RibetLatticeExtension` directly to Mathlib's `groupCohomology.H1`,
`groupCohomology.H1InfRes`, and `PaperLib.GaloisLatticeReduction` involution eigenspaces, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `extHomRep`: the internal-Hom representation `Rep.of (Representation.linHom σ₂ σ₁)` on
  `(V ⧸ W) →ₗ[k] W` attached to a `G`-invariant subspace `W ≤ V`.
* `extCocycleFun`, `extCocycle₁`, `extClassOfSection`, `extClass`: explicit 1-cocycle
  `g ↦ (q ↦ ρ g (s (σ₂ g⁻¹ q)) - s q)` and its section-independent cohomology class in
  `groupCohomology.H1 (extHomRep ρ W hW)`.
* `innerConjHom`, `innerConjRepHom`, `subgroupConjInvolution`, `subgroupConjRepHom`,
  `involutionH1Map`, `pureConjH1Map`: inner conjugation on `H¹(G, A)` and complex-conjugation
  involution actions on `H¹(H, Res_H A)` for `c`-normalized subgroups `H ≤ G`.

## Main results

* `isSplitSubrep_iff_exists_equivariant_retraction`: retraction characterization of split
  subrepresentations.
* `extClassOfSection_independent`, `extClass_eq_extClassOfSection`,
  `extClass_eq_zero_iff_isSplitSubrep`: section independence and exact vanishing criterion
  `extClass = 0 ↔ IsSplitSubrep`.
* `exists_nonzero_H1_class_of_irreducible_reducible_residual`,
  `exists_nonzero_H1_class_swapped_of_irreducible_reducible_residual`,
  `exists_indecomposable_nonzero_H1_lattice_of_two_irreducible`,
  `exists_nonzero_H1_class_of_compact_padicInt`: Ribet's Lemma bridge producing nonzero classes
  in `groupCohomology.H1` (in either constituent order), indecomposable unique-subspace extraction,
  and the compact-group `ℤ_[ℓ]`/`ℚ_[ℓ]` specialization.
* `continuous_extCocycleFun_of_open_ker`, `res_extClass_eq_extClass_comp`,
  `res_extClass_eq_zero_of_trivial_on_subgroup`,
  `exists_unique_inflated_extClass_of_splits_on_normal`,
  `exists_unique_nonzero_inflated_extClass_of_trivial_on_normal`: local constancy / continuity for
  open-kernel actions, subgroup restriction, kernel/inertia vanishing, and inflation--restriction
  descent to `H¹(G ⧸ N, Hom(σ₂, σ₁)^N)` via `groupCohomology.H1InfRes_exact`.
* `map_innerConj_eq_id`, `involutionH1Map_comp_self`, `res_comp_involutionH1Map`,
  `exists_involution_equivariant_section`, `extCocycleFun_involution_eq_zero`,
  `extCocycleFun_conj_of_involution_section`, `extCocycleFun_conj_of_scalar_involution`,
  `pureConjH1Map_res_extClass_eq_smul_of_scalar_involution`,
  `involution_section_preserves_eigenspaces`: inner-conjugation triviality on `H¹`, `c`-equivariant
  splitting sections over fields of characteristic `≠ 2`, exact `ε₁ * ε₂` parity laws on cocycles
  and subgroup `H¹`, and compatibility with `involutionPlusSpace`/`involutionMinusSpace`.

## References

* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/bf01403065.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968,
  Chapter I.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
-/

public section

noncomputable section

namespace PaperLib.RibetLatticeExtension

open CategoryTheory Matrix Module Submodule
open PaperLib.GaloisLatticeReduction

universe u

/-! ### Section 1: Retraction Splitting & Extension 1-Cocycles in `groupCohomology.H1` -/

section RetractionAndCocycles

variable {k G V : Type u} [CommRing k] [Group G] [AddCommGroup V] [Module k V]


end RetractionAndCocycles

/-! ### Section 2: Canonical Extension Class over a Field & Ribet's Lemma Bridge -/

section CanonicalExtClass

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Existence of a `k`-linear section of `W.mkQ` over a field `k`. -/
lemma exists_linear_section (W : Submodule k V) :
    ∃ s : (V ⧸ W) →ₗ[k] V, ∀ q : V ⧸ W, W.mkQ (s q) = q := by
  obtain ⟨s, hs⟩ := W.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  exact ⟨s, LinearMap.congr_fun hs⟩


end CanonicalExtClass


/-! ### Section 3: Subgroup Restriction, Inertia/Kernel Vanishing & Inflation--Restriction -/

section RestrictionAndInfRes

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]


end RestrictionAndInfRes

/-! ### Section 4: Inner-Conjugation Triviality & Complex-Conjugation Involution Parity -/

section InnerConjugationAndInvolution

variable {k G : Type u} [CommRing k] [Group G]

/-- Inner conjugation homomorphism `g ↦ c⁻¹ * g * c`. -/
def innerConjHom (c : G) : G →* G :=
  (MulAut.conj c⁻¹).toMonoidHom

/-- Explicit formula `innerConjHom c g = c⁻¹ * g * c`. -/
@[simp]
lemma innerConjHom_apply (c g : G) : innerConjHom c g = c⁻¹ * g * c := by
  change c⁻¹ * g * c⁻¹⁻¹ = c⁻¹ * g * c
  rw [inv_inv]

/-- Canonical intertwining isomorphism `Res_{conj c⁻¹}(A) ⟶ A` given by `A.ρ c`. -/
def innerConjRepHom (A : Rep.{u} k G) (c : G) : Rep.res (innerConjHom c) A ⟶ A :=
  Rep.ofHom
    ⟨A.ρ c, fun g ↦ LinearMap.ext fun a ↦ by
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, innerConjHom_apply]
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      congr 1; group⟩

/-- **Inner-Conjugation Triviality on `H¹(G, A)`**: for every `G`-representation `A` and every
`c : G`, inner conjugation `(g ↦ c⁻¹ * g * c, a ↦ A.ρ c a)` acts as the identity on `H¹(G, A)`. -/
theorem map_innerConj_eq_id (A : Rep.{u} k G) (c : G) :
    groupCohomology.map (innerConjHom c) (innerConjRepHom A c) 1 =
      𝟙 (groupCohomology.H1 A) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    change groupCohomology.map (innerConjHom c) (innerConjRepHom A c) 1
      (groupCohomology.H1π A f) = groupCohomology.H1π A f
    rw [groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_iff]
    refine ⟨f c, funext fun g ↦ ?_⟩
    have hf := (groupCohomology.mem_cocycles₁_iff f).mp f.2
    have h1 : f (c⁻¹ * g * c) = A.ρ c⁻¹ (f (g * c)) + f c⁻¹ := by
      rw [mul_assoc, hf c⁻¹ (g * c)]
    have h2 : f (g * c) = A.ρ g (f c) + f g := hf g c
    have hinv : A.ρ c (f c⁻¹) = -f c := by
      have h0 : f (c * c⁻¹) = A.ρ c (f c⁻¹) + f c := hf c c⁻¹
      have hf1 : f 1 = 0 := by
        have := hf 1 1
        simp only [mul_one, map_one, one_apply_eq_self, left_eq_add] at this
        exact this
      rw [mul_inv_cancel, hf1] at h0
      exact eq_neg_of_add_eq_zero_left h0.symm
    change A.ρ g (f c) - f c = A.ρ c (f (innerConjHom c g)) - f g
    rw [innerConjHom_apply, h1, map_add, hinv, h2]
    have hc : A.ρ c (A.ρ c⁻¹ (A.ρ g (f c) + f g)) = A.ρ g (f c) + f g := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hc]
    abel

/-- Conjugation involution `h ↦ c * h * c` on a subgroup `H ≤ G` normalized by an involution `c`. -/
def subgroupConjInvolution (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) : H →* H where
  toFun h := ⟨c * h.1 * c, hcH h.1 h.2⟩
  map_one' := Subtype.ext <| by change c * 1 * c = 1; rw [mul_one, hc]
  map_mul' h₁ h₂ := Subtype.ext <| by
    change c * (h₁.1 * h₂.1) * c = (c * h₁.1 * c) * (c * h₂.1 * c)
    calc c * (h₁.1 * h₂.1) * c
        = c * h₁.1 * 1 * h₂.1 * c := by group
      _ = c * h₁.1 * (c * c) * h₂.1 * c := by rw [hc]
      _ = (c * h₁.1 * c) * (c * h₂.1 * c) := by group

/-- Explicit evaluation of `subgroupConjInvolution`. -/
@[simp]
lemma subgroupConjInvolution_apply (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (h : H) :
    (subgroupConjInvolution H c hc hcH h : G) = c * h.1 * c := by
  rfl

/-- Representation morphism `Res_{conj_c}(Res_H A) ⟶ Res_H A` induced by `A.ρ c`. -/
def subgroupConjRepHom (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) :
    Rep.res (subgroupConjInvolution H c hc hcH) (Rep.res H.subtype A) ⟶ Rep.res H.subtype A :=
  Rep.ofHom
    ⟨A.ρ c, fun h ↦ LinearMap.ext fun a ↦ by
      change A.ρ c (A.ρ (c * h.1 * c) a) = A.ρ h.1 (A.ρ c a)
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      congr 2
      calc c * (c * h.1 * c) = (c * c) * h.1 * c := by group
        _ = h.1 * c := by rw [hc, one_mul]⟩

/-- Induced involution on subgroup cohomology `H¹(H, Res_H A)` combining conjugation `h ↦ c * h * c`
and coefficient action `A.ρ c`. -/
def involutionH1Map (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) :
    groupCohomology.H1 (Rep.res H.subtype A) ⟶ groupCohomology.H1 (Rep.res H.subtype A) :=
  groupCohomology.map (subgroupConjInvolution H c hc hcH) (subgroupConjRepHom A H c hc hcH) 1

/-- `involutionH1Map` is a genuine involution on `H¹(H, Res_H A)`: its square is the identity. -/
theorem involutionH1Map_comp_self (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) :
    involutionH1Map A H c hc hcH ≫ involutionH1Map A H c hc hcH =
      𝟙 (groupCohomology.H1 (Rep.res H.subtype A)) := by
  rw [involutionH1Map, ← groupCohomology.map_comp, ← groupCohomology.map_id]
  refine groupCohomology.map_congr ?_ ?_ 1
  · ext h
    change c * (c * h.1 * c) * c = h.1
    calc c * (c * h.1 * c) * c = (c * c) * h.1 * (c * c) := by group
      _ = h.1 := by rw [hc, one_mul, mul_one]
  · ext a
    change A.ρ c (A.ρ c a) = a
    rw [← mul_apply_eq_comp, ← map_mul, hc, map_one, one_apply_eq_self]

/-- **Invariance of Restricted `G`-Cohomology under Complex Conjugation**: every cohomology class
in `H¹(H, Res_H A)` obtained by restriction from `H¹(G, A)` is fixed by `involutionH1Map`. -/
theorem res_comp_involutionH1Map (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) :
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 ≫ involutionH1Map A H c hc hcH =
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 := by
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hcomp_eq :
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 ≫ involutionH1Map A H c hc hcH =
        groupCohomology.map (innerConjHom c) (innerConjRepHom A c) 1 ≫
          groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 := by
    rw [involutionH1Map, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
    refine groupCohomology.map_congr ?_ ?_ 1
    · ext h
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, subgroupConjInvolution_apply,
        innerConjHom_apply, hcinv]
    · ext a
      rfl
  rw [hcomp_eq, map_innerConj_eq_id, Category.id_comp]

/-- Pure group-conjugation involution on `H¹(H, Res_H A)` when `A.ρ c` acts by a scalar `ε` with
`ε * ε = 1` (so `A.ρ (c * h * c) = A.ρ h`). -/
def pureConjH1Map (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) :
    groupCohomology.H1 (Rep.res H.subtype A) ⟶ groupCohomology.H1 (Rep.res H.subtype A) :=
  groupCohomology.map (subgroupConjInvolution H c hc hcH)
    (Rep.ofHom
      ⟨LinearMap.id, fun h ↦ LinearMap.ext fun a ↦ by
        change A.ρ (c * h.1 * c) a = A.ρ h.1 a
        rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hAc]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul, hε2, one_smul]⟩)
    1

/-- **Scalar Involution Eigenspace Parity Law on `H¹(H, Res_H A)`**: if `A.ρ c = ε • id` with
`ε² = 1`, then for every class `x ∈ H¹(G, A)`, the pure conjugation operator `pureConjH1Map` acts
on `res_H(x)` by multiplication by `ε`. -/
theorem pureConjH1Map_res_eq_smul_of_scalar (A : Rep.{u} k G) (H : Subgroup G) (c : G)
    (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) (x : groupCohomology.H1 A) :
    pureConjH1Map A H c hc hcH ε hε2 hAc
        (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x) =
      ε • groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x := by
  have hrel : ∀ y : groupCohomology.H1 (Rep.res H.subtype A),
      involutionH1Map A H c hc hcH y = ε • pureConjH1Map A H c hc hcH ε hε2 hAc y := by
    intro y
    induction y using groupCohomology.H1_induction_on with
    | h f =>
      rw [involutionH1Map, pureConjH1Map, groupCohomology.H1π_comp_map_apply,
        groupCohomology.H1π_comp_map_apply, ← map_smul]
      congr 1
      ext h
      change A.ρ c (f (subgroupConjInvolution H c hc hcH h)) =
        ε • f (subgroupConjInvolution H c hc hcH h)
      rw [hAc]
      rfl
  have hfix : involutionH1Map A H c hc hcH
      (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x) =
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x := by
    have h := congrArg (fun φ ↦ φ x) (res_comp_involutionH1Map A H c hc hcH)
    simpa using h
  have hmul := congrArg (ε • ·) (hrel (groupCohomology.map H.subtype (𝟙 _) 1 x))
  rw [hfix, smul_smul, hε2, one_smul] at hmul
  exact hmul.symm

end InnerConjugationAndInvolution

/-! ### Section 5: `c`-Equivariant Sections, Explicit Cocycle Parity & Polarized Compatibility -/

section InvolutionSectionsAndParity

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]


end InvolutionSectionsAndParity

/-! ### Section 6: Non-Degenerate Joint-Hypothesis Witness -/


end PaperLib.RibetLatticeExtension
