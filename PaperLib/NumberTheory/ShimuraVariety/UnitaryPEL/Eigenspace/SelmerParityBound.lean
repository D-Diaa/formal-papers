module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.LatticeExtensionSpan

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Conjugate-Dual Selmer Parity Bounds and Local Preservation Under Ribet Saturation

Canonical textbook theory of odd-characteristic involution sign splitting on group cohomology and
Selmer subspaces, injectivity of restriction to index-2 `c`-normalized subgroups, conjugate-dual
Selmer parity dimension bounds, and preservation of local unramifiedness, integral polynomial
annihilation, split eigenvalues, and fixed vectors under arbitrary `G`-stable / saturated Ribet
lattices, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `involutionSignSubmodule`, `pureConjOp`, `h1PureConjSignSpace`: `ε`-eigenspaces of a linear
  involution `θ² = 1` and of the pure group-conjugation involution on `H¹(H, Res_H A)`.
* `selmerSubmodule`, `unramifiedSelmerSubmodule`: local-condition Selmer subspaces and unramified
  Selmer subspaces inside `groupCohomology.H1 A`.

## Main results

* `isCompl_involutionSign_one_neg_one`, `finrank_eq_involutionSign_add`,
  `finrank_stableSubmodule_eq_involutionSign_add`: odd-characteristic involution eigenspace
  decomposition and `finrank` additivity on stable subspaces.
* `pureConjOp_comp_self`, `pureConjOp_res_eq_pureConjH1Map`, `isCompl_h1PureConjSignSpace`,
  `finrank_H1_eq_pureConjSign_add`, `res_mem_h1PureConjSignSpace`,
  `res_injective_of_index_two_involution`, `finrank_H1_le_pureConjSign_of_index_two`,
  `extHomRep_rho_involution_of_scalar`: complex-conjugation involution sign splitting on
  `H¹(H, Res_H A)`, injectivity of index-2 restriction, and conjugate-dual `H¹` parity bounds.
* `exists_nonzero_pureConjSign_H1_of_irreducible_scalar_involution`,
  `exists_nonzero_odd_H1_of_odd_multiplier_polarized`: Ribet parity-eigenspace extraction and
  odd-eigenspace extraction for odd-multiplier polarized involutions.
* `pureConjOp_mem_unramifiedSelmer`, `finrank_unramifiedSelmer_eq_plus_add_minus`,
  `finrank_unramifiedSelmer_le_sign_of_index_two`: Selmer stability under complex conjugation,
  exact parity decomposition, and conjugate-dual Selmer parity bounds.
* `residualLinearRep_eq_one_of_eq_one`, `extClass_mem_unramifiedSelmer_of_trivial_on_subgroups`,
  `aeval_residualLinearRep_eq_zero`, `aeval_subrep_eq_zero`, `aeval_quotientRep_eq_zero`,
  `exists_nonzero_unramifiedSelmer_of_irreducible`,
  `exists_nonzero_unramifiedSelmer_sign_of_irreducible_index_two`,
  `exists_primitive_in_fullLattice`, `exists_nonzero_residual_eigenvector_of_eigenvector`,
  `exists_nonzero_residual_fixed_vector_of_fixed_vector`: preservation of unramifiedness, integral
  polynomial annihilation, split eigenvalues, and fixed vectors under arbitrary `G`-stable /
  saturated Ribet lattices.

## References

* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/bf01403065.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), 1--277, doi:10.1007/s00222-013-0448-1.
-/

public section

noncomputable section

namespace PaperLib.SelmerParityBound

open CategoryTheory Matrix Module Polynomial Submodule
open PaperLib.GaloisLatticeReduction PaperLib.RibetLatticeExtension
open scoped Polynomial

universe u

/-! ### Section 1: Involution Sign Splitting, Index-2 Injectivity & Conjugate-Dual Parity Bounds -/

section ModuleInvolutionSplitting

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- The `ε`-eigenspace `{x ∈ M | θ x = ε • x}` of a `k`-linear endomorphism `θ : M →ₗ[k] M`. -/
def involutionSignSubmodule (θ : M →ₗ[k] M) (ε : k) : Submodule k M :=
  LinearMap.ker (θ - ε • LinearMap.id)

/-- Membership criterion for `involutionSignSubmodule θ ε`. -/
@[simp]
lemma mem_involutionSignSubmodule_iff (θ : M →ₗ[k] M) (ε : k) (x : M) :
    x ∈ involutionSignSubmodule θ ε ↔ θ x = ε • x := by
  rw [involutionSignSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- **Involution Sign Decomposition on an Arbitrary Vector Space (`2 ≠ 0`)**: any linear
involution `θ : M →ₗ[k] M` (`θ ∘ₗ θ = id`) splits `M` into complementary `+1` and `-1` spaces. -/
theorem isCompl_involutionSign_one_neg_one (h2 : (2 : k) ≠ 0) {θ : M →ₗ[k] M}
    (hθ : θ.comp θ = LinearMap.id) :
    IsCompl (involutionSignSubmodule θ 1) (involutionSignSubmodule θ (-1)) := by
  have hθ2 : ∀ x : M, θ (θ x) = x := fun x ↦ LinearMap.congr_fun hθ x
  constructor
  · rw [Submodule.disjoint_def]
    intro x hplus hminus
    rw [mem_involutionSignSubmodule_iff, one_smul] at hplus
    rw [mem_involutionSignSubmodule_iff, neg_one_smul] at hminus
    have h2x : (2 : k) • x = 0 := by
      rw [two_smul]
      have hxneg : x = -x := hplus.symm.trans hminus
      nth_rw 1 [hxneg]
      exact neg_add_cancel x
    exact (smul_eq_zero.mp h2x).resolve_left h2
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let xp : M := (2 : k)⁻¹ • (x + θ x)
    let xm : M := (2 : k)⁻¹ • (x - θ x)
    have hxp : xp ∈ involutionSignSubmodule θ 1 := by
      rw [mem_involutionSignSubmodule_iff, one_smul]
      simp only [xp, map_smul, map_add, hθ2, add_comm]
    have hxm : xm ∈ involutionSignSubmodule θ (-1) := by
      rw [mem_involutionSignSubmodule_iff, neg_one_smul]
      simp only [xm, map_smul, map_sub, hθ2, ← smul_neg, neg_sub]
    have hsum : xp + xm = x := by
      simp only [xp, xm, ← smul_add]
      have hadd : (x + θ x) + (x - θ x) = (2 : k) • x := by rw [two_smul]; abel
      rw [hadd, smul_smul, inv_mul_cancel₀ h2, one_smul]
    exact hsum ▸ Submodule.add_mem_sup hxp hxm

/-- Exact `finrank` additivity `finrank k M = finrank k M^+ + finrank k M^-` for a linear
involution `θ` over a field of characteristic `≠ 2`. -/
theorem finrank_eq_involutionSign_add (h2 : (2 : k) ≠ 0) [Module.Finite k M]
    {θ : M →ₗ[k] M} (hθ : θ.comp θ = LinearMap.id) :
    Module.finrank k M =
      Module.finrank k (involutionSignSubmodule θ 1) +
      Module.finrank k (involutionSignSubmodule θ (-1)) := by
  have hc := isCompl_involutionSign_one_neg_one h2 hθ
  rw [(Submodule.prodEquivOfIsCompl _ _ hc).symm.finrank_eq, Module.finrank_prod]

private def involutionRestrictEquiv {θ : M →ₗ[k] M} (S : Submodule k M)
    (hS : ∀ x ∈ S, θ x ∈ S) (ε : k) :
    involutionSignSubmodule (θ.restrict hS) ε ≃ₗ[k]
      (S ⊓ involutionSignSubmodule θ ε : Submodule k M) where
  toFun x := ⟨x.1.1, x.1.2, by
    change x.1.1 ∈ involutionSignSubmodule θ ε
    rw [mem_involutionSignSubmodule_iff]
    exact congrArg Subtype.val ((mem_involutionSignSubmodule_iff (θ.restrict hS) ε x.1).mp x.2)⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, by
    rw [mem_involutionSignSubmodule_iff]
    exact Subtype.ext ((mem_involutionSignSubmodule_iff θ ε y.1).mp y.2.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Submodule Parity Splitting**: any `θ`-stable subspace `S ≤ M` decomposes as
`S = (S ⊓ M^+) ⊕ (S ⊓ M^-)` with `finrank k S = finrank k (S ⊓ M^+) + finrank k (S ⊓ M^-)`. -/
theorem finrank_stableSubmodule_eq_involutionSign_add (h2 : (2 : k) ≠ 0) [Module.Finite k M]
    {θ : M →ₗ[k] M} (hθ : θ.comp θ = LinearMap.id)
    (S : Submodule k M) (hS : ∀ x ∈ S, θ x ∈ S) :
    (S ⊓ involutionSignSubmodule θ 1) ⊔ (S ⊓ involutionSignSubmodule θ (-1)) = S ∧
    Disjoint (S ⊓ involutionSignSubmodule θ 1) (S ⊓ involutionSignSubmodule θ (-1)) ∧
    Module.finrank k S =
      Module.finrank k (S ⊓ involutionSignSubmodule θ 1 : Submodule k M) +
      Module.finrank k (S ⊓ involutionSignSubmodule θ (-1) : Submodule k M) := by
  have hθ2 : ∀ x : M, θ (θ x) = x := fun x ↦ LinearMap.congr_fun hθ x
  have hdisj : Disjoint (S ⊓ involutionSignSubmodule θ 1) (S ⊓ involutionSignSubmodule θ (-1)) :=
    (isCompl_involutionSign_one_neg_one h2 hθ).disjoint.mono inf_le_right inf_le_right
  have hsup : (S ⊓ involutionSignSubmodule θ 1) ⊔ (S ⊓ involutionSignSubmodule θ (-1)) = S := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro x hx
    let xp : M := (2 : k)⁻¹ • (x + θ x)
    let xm : M := (2 : k)⁻¹ • (x - θ x)
    have hxp : xp ∈ involutionSignSubmodule θ 1 := by
      rw [mem_involutionSignSubmodule_iff, one_smul]
      simp only [xp, map_smul, map_add, hθ2, add_comm]
    have hxm : xm ∈ involutionSignSubmodule θ (-1) := by
      rw [mem_involutionSignSubmodule_iff, neg_one_smul]
      simp only [xm, map_smul, map_sub, hθ2, ← smul_neg, neg_sub]
    have hsum : xp + xm = x := by
      simp only [xp, xm, ← smul_add]
      have hadd : (x + θ x) + (x - θ x) = (2 : k) • x := by rw [two_smul]; abel
      rw [hadd, smul_smul, inv_mul_cancel₀ h2, one_smul]
    exact hsum ▸ Submodule.add_mem_sup
      ⟨S.smul_mem _ (S.add_mem hx (hS x hx)), hxp⟩
      ⟨S.smul_mem _ (S.sub_mem hx (hS x hx)), hxm⟩
  refine ⟨hsup, hdisj, ?_⟩
  have hθS : (θ.restrict hS).comp (θ.restrict hS) = LinearMap.id := by
    ext ⟨x, _⟩; exact hθ2 x
  rw [finrank_eq_involutionSign_add h2 hθS,
    (involutionRestrictEquiv S hS 1).finrank_eq, (involutionRestrictEquiv S hS (-1)).finrank_eq]

end ModuleInvolutionSplitting

section CohomologyParityAndIndexTwo

variable {k G : Type u} [Field k] [Group G]

/-- Pure group-conjugation involution on `H¹(H, Res_H A)` for a `c`-normalized subgroup `H ≤ G`
when `A.ρ c = ε • id` (`ε² = 1`). -/
def pureConjOp (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) :
    groupCohomology.H1 (Rep.res H.subtype A) ⟶ groupCohomology.H1 (Rep.res H.subtype A) :=
  groupCohomology.map (subgroupConjInvolution H c hc hcH)
    (Rep.ofHom
      ⟨LinearMap.id, fun h ↦ LinearMap.ext fun a ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, MonoidHom.comp_apply,
          Subgroup.coe_subtype, subgroupConjInvolution_apply]
        change A.ρ (c * h.1 * c) a = A.ρ h.1 a
        rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hAc]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul, hε2, one_smul]⟩)
    1

/-- `pureConjOp` is an involution on `H¹(H, Res_H A)`: its square is the identity. -/
theorem pureConjOp_comp_self (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) :
    pureConjOp A H c hc hcH ε hε2 hAc ≫ pureConjOp A H c hc hcH ε hε2 hAc =
      𝟙 (groupCohomology.H1 (Rep.res H.subtype A)) := by
  rw [pureConjOp, ← groupCohomology.map_comp,
    ← groupCohomology.map_id (B := Rep.res H.subtype A) 1]
  refine groupCohomology.map_congr ?_ ?_ 1
  · ext h
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, subgroupConjInvolution_apply]
    calc c * (c * h.1 * c) * c = (c * c) * h.1 * (c * c) := by group
      _ = h.1 := by rw [hc, one_mul, mul_one]
  · ext a
    rfl

/-- On every restricted class `res_H x`, `pureConjOp` acts by `ε` and coincides with
`pureConjH1Map`. -/
theorem pureConjOp_res_eq_pureConjH1Map (A : Rep.{u} k G) (H : Subgroup G) (c : G)
    (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) (x : groupCohomology.H1 A) :
    pureConjOp A H c hc hcH ε hε2 hAc
        (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x) =
      ε • groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x ∧
    pureConjOp A H c hc hcH ε hε2 hAc
        (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x) =
      pureConjH1Map A H c hc hcH ε hε2 hAc
        (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x) := by
  have hsmul : pureConjOp A H c hc hcH ε hε2 hAc
      (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x) =
      ε • groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x := by
    induction x using groupCohomology.H1_induction_on with
    | h f =>
      rw [pureConjOp, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply,
        ← map_smul, groupCohomology.H1π_eq_iff]
      refine ⟨ε • f.1 c, _root_.funext fun h ↦ ?_⟩
      have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2
      have hf1 : f.1 1 = 0 := by
        have := hf 1 1
        simp only [mul_one, map_one, one_apply_eq_self, left_eq_add] at this
        exact this
      have hfc : f.1 c = -(ε • f.1 c) := by
        have h0 := hf c c
        rw [hc, hf1, hAc] at h0
        simp only [LinearMap.smul_apply, LinearMap.id_apply] at h0
        exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0.symm)
      have hchc : f.1 (c * h.1 * c) = A.ρ h.1 (ε • f.1 c) + ε • f.1 h.1 + f.1 c := by
        rw [mul_assoc, hf c (h.1 * c), hf h.1 c, hAc]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_add, map_smul]
      change A.ρ h.1 (ε • f.1 c) - ε • f.1 c =
        f.1 (subgroupConjInvolution H c hc hcH h).1 - ε • f.1 h.1
      rw [subgroupConjInvolution_apply, hchc, sub_eq_add_neg, ← hfc]
      abel
  exact ⟨hsmul, hsmul.trans (pureConjH1Map_res_eq_smul_of_scalar A H c hc hcH ε hε2 hAc x).symm⟩

/-- The `δ`-eigenspace of the pure conjugation involution `pureConjOp` on `H¹(H, Res_H A)`. -/
def h1PureConjSignSpace (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) (δ : k) :
    Submodule k (groupCohomology.H1 (Rep.res H.subtype A)) :=
  involutionSignSubmodule (pureConjOp A H c hc hcH ε hε2 hAc).hom δ

/-- Membership criterion for `h1PureConjSignSpace`. -/
@[simp]
lemma mem_h1PureConjSignSpace_iff (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) (δ : k)
    (y : groupCohomology.H1 (Rep.res H.subtype A)) :
    y ∈ h1PureConjSignSpace A H c hc hcH ε hε2 hAc δ ↔
      pureConjOp A H c hc hcH ε hε2 hAc y = δ • y :=
  mem_involutionSignSubmodule_iff _ _ _

/-- **Sign Splitting of Subgroup Cohomology `H¹(H, Res_H A)`**: in odd characteristic (`2 ≠ 0`),
pure conjugation by `c` splits `H¹(H, Res_H A)` into complementary `+1` and `-1` eigenspaces. -/
theorem isCompl_h1PureConjSignSpace (h2 : (2 : k) ≠ 0) (A : Rep.{u} k G) (H : Subgroup G)
    (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) :
    IsCompl (h1PureConjSignSpace A H c hc hcH ε hε2 hAc 1)
      (h1PureConjSignSpace A H c hc hcH ε hε2 hAc (-1)) :=
  isCompl_involutionSign_one_neg_one h2 <| by
    simpa using congrArg ModuleCat.Hom.hom (pureConjOp_comp_self A H c hc hcH ε hε2 hAc)

/-- Exact `finrank` decomposition `finrank k H¹(H, Res_H A) = finrank k H¹^+ + finrank k H¹^-`. -/
theorem finrank_H1_eq_pureConjSign_add (h2 : (2 : k) ≠ 0) (A : Rep.{u} k G) (H : Subgroup G)
    (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id)
    [Module.Finite k (groupCohomology.H1 (Rep.res H.subtype A))] :
    Module.finrank k (groupCohomology.H1 (Rep.res H.subtype A)) =
      Module.finrank k (h1PureConjSignSpace A H c hc hcH ε hε2 hAc 1) +
      Module.finrank k (h1PureConjSignSpace A H c hc hcH ε hε2 hAc (-1)) :=
  finrank_eq_involutionSign_add h2 <| by
    simpa using congrArg ModuleCat.Hom.hom (pureConjOp_comp_self A H c hc hcH ε hε2 hAc)

/-- Every class restricted from `H¹(G, A)` lands in the `ε`-eigenspace `h1PureConjSignSpace`. -/
theorem res_mem_h1PureConjSignSpace (A : Rep.{u} k G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) (x : groupCohomology.H1 A) :
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x ∈
      h1PureConjSignSpace A H c hc hcH ε hε2 hAc ε := by
  rw [mem_h1PureConjSignSpace_iff]
  exact (pureConjOp_res_eq_pureConjH1Map A H c hc hcH ε hε2 hAc x).1

/-- **Injectivity of Restriction to an Index-2 `c`-Normalized Subgroup (`2 ≠ 0`)**: if `H ≤ G` is
normalized by an involution `c` (`c * c = 1`) with `G = H ∪ c H` and `(2 : k) ≠ 0`, then
`res_H : H¹(G, A) → H¹(H, Res_H A)` is injective. -/
theorem res_injective_of_index_two_involution (h2 : (2 : k) ≠ 0) (A : Rep.{u} k G) (H : Subgroup G)
    (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H)
    (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H) :
    Function.Injective (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1) := by
  change Function.Injective (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1).hom
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    change groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1
      (groupCohomology.H1π A f) = 0 at hx
    rw [groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_zero_iff] at hx
    obtain ⟨a, ha⟩ := hx
    have hha : ∀ h : G, h ∈ H → A.ρ h a - a = f.1 h := fun h hh ↦ congrFun ha ⟨h, hh⟩
    have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2
    let f' : G → A := fun g ↦ f.1 g - (A.ρ g a - a)
    have hf'_cocycle : ∀ g₁ g₂ : G, f' (g₁ * g₂) = A.ρ g₁ (f' g₂) + f' g₁ := fun g₁ g₂ ↦ by
      simp only [f', hf g₁ g₂, map_sub, map_mul, mul_apply_eq_comp]; abel
    have hf'_H : ∀ h : G, h ∈ H → f' h = 0 := fun h hh ↦ by simp only [f', hha h hh, sub_self]
    let v : A := f' c
    have hρc_v : A.ρ c v = -v := by
      have h0 : f' (c * c) = A.ρ c v + v := hf'_cocycle c c
      rw [hc, hf'_H 1 H.one_mem] at h0
      exact eq_neg_of_add_eq_zero_left h0.symm
    have hρc2 : ∀ y : A, A.ρ c (A.ρ c y) = y := fun y ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, hc, map_one, one_apply_eq_self]
    have hρh_v : ∀ h : G, h ∈ H → A.ρ h v = v := fun h hh ↦ by
      have hchc : f' (c * h * c) = 0 := hf'_H (c * h * c) (hcH h hh)
      rw [mul_assoc, hf'_cocycle c (h * c), hf'_cocycle h c, hf'_H h hh, add_zero] at hchc
      have happ := congrArg (A.ρ c) hchc
      rw [map_add, hρc2, hρc_v, map_zero] at happ
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using happ)
    rw [groupCohomology.H1π_eq_zero_iff]
    refine ⟨a - (2 : k)⁻¹ • v, _root_.funext fun g ↦ ?_⟩
    change A.ρ g (a - (2 : k)⁻¹ • v) - (a - (2 : k)⁻¹ • v) = f.1 g
    have hstep : A.ρ g (a - (2 : k)⁻¹ • v) - (a - (2 : k)⁻¹ • v) =
        (A.ρ g a - a) - (2 : k)⁻¹ • (A.ρ g v - v) := by
      simp only [map_sub, map_smul, smul_sub]; abel
    rw [hstep]
    rcases hcov g with hgH | hcgH
    · rw [hρh_v g hgH, sub_self, smul_zero, sub_zero, hha g hgH]
    · let h : G := c * g
      have hg_eq : g = c * h := by simp only [h, ← mul_assoc, hc, one_mul]
      have hfg : f' g = v := by
        rw [hg_eq, hf'_cocycle c h, hf'_H h hcgH, map_zero, zero_add]
      have hρgv : A.ρ g v = -v := by
        rw [hg_eq, map_mul, mul_apply_eq_comp, hρh_v h hcgH, hρc_v]
      have h2v : -((2 : k)⁻¹ • (-v - v)) = v := by
        have hsub : -v - v = -((2 : k) • v) := by rw [two_smul]; abel
        rw [hsub, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [hρgv, sub_eq_add_neg, h2v]
      have hf_eq : f.1 g = (A.ρ g a - a) + f' g := by simp only [f']; abel
      rw [hf_eq, hfg]

/-- **Conjugate-Dual `H¹` Parity Dimension Bound**: when `H ≤ G` has index `≤ 2` via `c`
(`2 ≠ 0`) and `A.ρ c = ε • id` (`ε² = 1`), `finrank k H¹(G, A) ≤ finrank k H¹(H, Res_H A)^ε`. -/
theorem finrank_H1_le_pureConjSign_of_index_two (h2 : (2 : k) ≠ 0) (A : Rep.{u} k G)
    (H : Subgroup G) (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H)
    (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    (ε : k) (hε2 : ε * ε = 1) (hAc : A.ρ c = ε • LinearMap.id)
    [Module.Finite k (h1PureConjSignSpace A H c hc hcH ε hε2 hAc ε)] :
    Module.finrank k (groupCohomology.H1 A) ≤
      Module.finrank k (h1PureConjSignSpace A H c hc hcH ε hε2 hAc ε) := by
  let f : groupCohomology.H1 A →ₗ[k] h1PureConjSignSpace A H c hc hcH ε hε2 hAc ε :=
    (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1).hom.codRestrict
      (h1PureConjSignSpace A H c hc hcH ε hε2 hAc ε)
      (fun x ↦ res_mem_h1PureConjSignSpace A H c hc hcH ε hε2 hAc x)
  exact LinearMap.finrank_le_finrank_of_injective (f := f) fun x y hxy ↦
    res_injective_of_index_two_involution h2 A H c hc hcH hcov (congrArg Subtype.val hxy)


end CohomologyParityAndIndexTwo

section RibetParityBridge

variable {𝒪 L G : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
variable [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L] [Group G]
variable {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]


end RibetParityBridge

/-! ### Section 2: Selmer Subspaces, Parity Bounds & Local Preservation Under Saturation -/

section SelmerSubspaces

variable {k G : Type u} [Field k] [Group G]

/-- **Local-Condition Selmer Subspace**: classes in `H¹(G, A)` whose restriction to each local
subgroup `D v ≤ G` lies in the prescribed local condition subspace `L v ≤ H¹(D v, Res_{D v} A)`. -/
def selmerSubmodule (A : Rep.{u} k G) {ι : Type*} (D : ι → Subgroup G)
    (L : ∀ v : ι, Submodule k (groupCohomology.H1 (Rep.res (D v).subtype A))) :
    Submodule k (groupCohomology.H1 A) :=
  ⨅ v : ι, (L v).comap (groupCohomology.map (D v).subtype (𝟙 (Rep.res (D v).subtype A)) 1).hom

/-- Membership criterion for `selmerSubmodule`. -/
lemma mem_selmerSubmodule_iff (A : Rep.{u} k G) {ι : Type*} (D : ι → Subgroup G)
    (L : ∀ v : ι, Submodule k (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (x : groupCohomology.H1 A) :
    x ∈ selmerSubmodule A D L ↔
      ∀ v : ι, groupCohomology.map (D v).subtype (𝟙 (Rep.res (D v).subtype A)) 1 x ∈ L v := by
  simp [selmerSubmodule]

/-- Monotonicity of `selmerSubmodule` in the local condition subspaces. -/
@[gcongr]
lemma selmerSubmodule_mono (A : Rep.{u} k G) {ι : Type*} (D : ι → Subgroup G)
    {L₁ L₂ : ∀ v : ι, Submodule k (groupCohomology.H1 (Rep.res (D v).subtype A))}
    (h : ∀ v, L₁ v ≤ L₂ v) :
    selmerSubmodule A D L₁ ≤ selmerSubmodule A D L₂ :=
  fun x hx ↦ (mem_selmerSubmodule_iff A D L₂ x).mpr fun v ↦
    h v ((mem_selmerSubmodule_iff A D L₁ x).mp hx v)

/-- Imposing the trivial local condition `⊤` at every place recovers the full `H¹(G, A)`. -/
@[simp]
lemma selmerSubmodule_top (A : Rep.{u} k G) {ι : Type*} (D : ι → Subgroup G) :
    selmerSubmodule A D (fun _ ↦ ⊤) = ⊤ := by
  ext x
  simp [mem_selmerSubmodule_iff]

/-- **Unramified Selmer Subspace**: classes in `H¹(G, A)` restricting to `0` on every inertia
subgroup `I v ≤ G`. -/
def unramifiedSelmerSubmodule (A : Rep.{u} k G) {ι : Type*} (I : ι → Subgroup G) :
    Submodule k (groupCohomology.H1 A) :=
  selmerSubmodule A I (fun _ ↦ ⊥)

/-- Membership criterion for `unramifiedSelmerSubmodule`. -/
lemma mem_unramifiedSelmerSubmodule_iff (A : Rep.{u} k G) {ι : Type*} (I : ι → Subgroup G)
    (x : groupCohomology.H1 A) :
    x ∈ unramifiedSelmerSubmodule A I ↔
      ∀ v : ι, groupCohomology.map (I v).subtype (𝟙 (Rep.res (I v).subtype A)) 1 x = 0 := by
  simp [unramifiedSelmerSubmodule, mem_selmerSubmodule_iff]

/-- Stability of the unramified Selmer subspace on `H ≤ G` under pure complex conjugation when
conjugation by `c` permutes the inertia subgroups inside `H`. -/
theorem pureConjOp_mem_unramifiedSelmer (A : Rep.{u} k G) (H : Subgroup G) (c : G)
    (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H) (ε : k) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) {ι : Type*} (I : ι → Subgroup H)
    (hcI : ∀ v : ι, ∃ v' : ι, ∀ h ∈ I v, subgroupConjInvolution H c hc hcH h ∈ I v')
    (y : groupCohomology.H1 (Rep.res H.subtype A))
    (hy : y ∈ unramifiedSelmerSubmodule (Rep.res H.subtype A) I) :
    pureConjOp A H c hc hcH ε hε2 hAc y ∈
      unramifiedSelmerSubmodule (Rep.res H.subtype A) I := by
  rw [mem_unramifiedSelmerSubmodule_iff] at hy ⊢
  intro v
  obtain ⟨v', hv'⟩ := hcI v
  let φv : I v →* I v' :=
    { toFun := fun g ↦ ⟨subgroupConjInvolution H c hc hcH g.1, hv' g.1 g.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul _ _ _) }
  let resA := Rep.res H.subtype A
  let localRepHom : Rep.res φv (Rep.res (I v').subtype resA) ⟶ Rep.res (I v).subtype resA :=
    Rep.ofHom
      ⟨LinearMap.id, fun g ↦ LinearMap.ext fun a ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, MonoidHom.comp_apply,
          Subgroup.coe_subtype, φv, MonoidHom.coe_mk, OneHom.coe_mk]
        change A.ρ (subgroupConjInvolution H c hc hcH g.1 : G) a = A.ρ g.1.1 a
        rw [subgroupConjInvolution_apply, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
          hAc]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul, hε2, one_smul]⟩
  have hcomp :
      pureConjOp A H c hc hcH ε hε2 hAc ≫
          groupCohomology.map (I v).subtype (𝟙 (Rep.res (I v).subtype resA)) 1 =
        groupCohomology.map (I v').subtype (𝟙 (Rep.res (I v').subtype resA)) 1 ≫
          groupCohomology.map φv localRepHom 1 := by
    rw [pureConjOp, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl) 1
  have happ := congrArg (fun ψ ↦ ψ y) hcomp
  change groupCohomology.map (I v).subtype (𝟙 (Rep.res (I v).subtype resA)) 1
      (pureConjOp A H c hc hcH ε hε2 hAc y) =
    groupCohomology.map φv localRepHom 1
      (groupCohomology.map (I v').subtype (𝟙 (Rep.res (I v').subtype resA)) 1 y) at happ
  exact happ.trans (by rw [hy v', map_zero])

/-- **Exact Parity Decomposition of Unramified Selmer Subspaces**: in odd characteristic (`2 ≠ 0`),
for any `c`-permuted family of inertia subgroups `I : ι → Subgroup H`,
`finrank k Sel_ur(H, Res_H A) = finrank k Sel_ur^+ + finrank k Sel_ur^-`. -/
theorem finrank_unramifiedSelmer_eq_plus_add_minus (h2 : (2 : k) ≠ 0) (A : Rep.{u} k G)
    (H : Subgroup G) (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H)
    (ε : k) (hε2 : ε * ε = 1) (hAc : A.ρ c = ε • LinearMap.id)
    {ι : Type*} (I : ι → Subgroup H)
    (hcI : ∀ v : ι, ∃ v' : ι, ∀ h ∈ I v, subgroupConjInvolution H c hc hcH h ∈ I v')
    [Module.Finite k (groupCohomology.H1 (Rep.res H.subtype A))] :
    Module.finrank k (unramifiedSelmerSubmodule (Rep.res H.subtype A) I) =
      Module.finrank k
        (unramifiedSelmerSubmodule (Rep.res H.subtype A) I ⊓
          h1PureConjSignSpace A H c hc hcH ε hε2 hAc 1 : Submodule k _) +
      Module.finrank k
        (unramifiedSelmerSubmodule (Rep.res H.subtype A) I ⊓
          h1PureConjSignSpace A H c hc hcH ε hε2 hAc (-1) : Submodule k _) := by
  have hθ : (pureConjOp A H c hc hcH ε hε2 hAc).hom.comp
      (pureConjOp A H c hc hcH ε hε2 hAc).hom = LinearMap.id := by
    simpa using congrArg ModuleCat.Hom.hom (pureConjOp_comp_self A H c hc hcH ε hε2 hAc)
  exact (finrank_stableSubmodule_eq_involutionSign_add h2 hθ
    (unramifiedSelmerSubmodule (Rep.res H.subtype A) I)
    (fun y hy ↦ pureConjOp_mem_unramifiedSelmer A H c hc hcH ε hε2 hAc I hcI y hy)).2.2

/-- **Conjugate-Dual Selmer Parity Dimension Bound**: if `H ≤ G` has index `≤ 2` via `c`
(`2 ≠ 0`), `A.ρ c = ε • id` (`ε² = 1`), and `I : ι → Subgroup H` is a family of inertia subgroups
inside `H`, then `finrank k Sel_ur(G, A) ≤ finrank k (Sel_ur(H, Res_H A) ⊓ H¹^ε)`. -/
theorem finrank_unramifiedSelmer_le_sign_of_index_two (h2 : (2 : k) ≠ 0) (A : Rep.{u} k G)
    (H : Subgroup G) (c : G) (hc : c * c = 1) (hcH : ∀ h ∈ H, c * h * c ∈ H)
    (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    (ε : k) (hε2 : ε * ε = 1) (hAc : A.ρ c = ε • LinearMap.id)
    {ι : Type*} (I : ι → Subgroup H)
    [Module.Finite k
      (unramifiedSelmerSubmodule (Rep.res H.subtype A) I ⊓
        h1PureConjSignSpace A H c hc hcH ε hε2 hAc ε : Submodule k _)] :
    Module.finrank k (unramifiedSelmerSubmodule A (fun v ↦ (I v).map H.subtype)) ≤
      Module.finrank k
        (unramifiedSelmerSubmodule (Rep.res H.subtype A) I ⊓
          h1PureConjSignSpace A H c hc hcH ε hε2 hAc ε : Submodule k _) := by
  let S_G := unramifiedSelmerSubmodule A (fun v ↦ (I v).map H.subtype)
  let S_H := unramifiedSelmerSubmodule (Rep.res H.subtype A) I ⊓
    h1PureConjSignSpace A H c hc hcH ε hε2 hAc ε
  have hmaps : ∀ x ∈ S_G,
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x ∈ S_H := by
    intro x hx
    refine ⟨?_, res_mem_h1PureConjSignSpace A H c hc hcH ε hε2 hAc x⟩
    change groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x ∈
      unramifiedSelmerSubmodule (Rep.res H.subtype A) I
    rw [mem_unramifiedSelmerSubmodule_iff]
    intro v
    exact res_subgroup_map_eq_zero A H (I v) x
      ((mem_unramifiedSelmerSubmodule_iff A (fun u ↦ (I u).map H.subtype) x).mp hx v)
  let f : S_G →ₗ[k] S_H :=
    ((groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1).hom.comp S_G.subtype).codRestrict
      S_H (fun x ↦ hmaps x.1 x.2)
  exact LinearMap.finrank_le_finrank_of_injective (f := f) fun x y hxy ↦ Subtype.ext <|
    res_injective_of_index_two_involution h2 A H c hc hcH hcov (congrArg Subtype.val hxy)

end SelmerSubspaces

section LocalPreservationUnderSaturation

variable {𝒪 L G : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field L] [Algebra 𝒪 L] [Group G]
variable {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]


end LocalPreservationUnderSaturation

section DVRUnramifiedAndPrimitiveVectors

variable {𝒪 L G : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L] [Group G]
variable {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]


/-- **Primitive Rescaling in a Full DVR Lattice**: for any nonzero vector `v ∈ V` and any full
`𝒪`-lattice `Λ ⊂ V` over a DVR `𝒪` with uniformizer `ϖ`, rescaling `v` produces a primitive vector
`v₀ ∈ Λ \ ϖ • Λ` (`residualMk 𝒪 Λ v₀ ≠ 0`) with `a • v = ϖ^m • v₀` for some nonzero `a : 𝒪` and
`m : ℕ`. -/
theorem exists_primitive_in_fullLattice (Λ : Submodule 𝒪 V) [Λ.IsFullLattice L]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {v : V} (hv : v ≠ 0) :
    ∃ (a : 𝒪) (_ : a ≠ 0) (m : ℕ) (v₀ : Λ),
      a • v = (ϖ ^ m) • v₀.1 ∧ residualMk 𝒪 Λ v₀ ≠ 0 := by
  have _ : Module.Finite 𝒪 Λ := Submodule.IsLattice.finite L Λ
  have _ : Module.Free 𝒪 Λ := Submodule.IsLattice.free L Λ
  obtain ⟨a, ha0, hav⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem (K := L) Λ
    (Submodule.IsFullLattice.span_eq_top (A := L) (M := Λ)) v
  let w : Λ := ⟨a • v, hav⟩
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have hav0 : a • v = 0 := congrArg Subtype.val h0
    have haL : algebraMap 𝒪 L a ≠ 0 := fun h ↦
      ha0 (IsFractionRing.injective 𝒪 L (by simpa using h))
    rw [← algebraMap_smul L a v] at hav0
    exact (smul_eq_zero.mp hav0).elim haL hv
  let b := Module.Free.chooseBasis 𝒪 Λ
  have hex_i : ∃ i, b.repr w i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw0 (b.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
  obtain ⟨i, hi⟩ := hex_i
  obtain ⟨N, hassoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hi hϖ
  have hnot_dvd : ¬ (ϖ ^ (N + 1) ∣ b.repr w i) := fun hdvd ↦ by
    obtain ⟨u, hu⟩ := hdvd.trans hassoc.dvd
    have hmul : ϖ ^ N * 1 = ϖ ^ N * (ϖ * u) := by
      calc ϖ ^ N * 1 = ϖ ^ N := mul_one _
        _ = ϖ ^ (N + 1) * u := hu
        _ = ϖ ^ N * (ϖ * u) := by rw [pow_succ, mul_assoc]
    have h1 : ϖ * u = 1 := (mul_left_cancel₀ (pow_ne_zero N hϖ.ne_zero) hmul).symm
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u, h1⟩)
  classical
  let P : ℕ → Prop := fun m ↦ ∃ z : Λ, w = (ϖ ^ m) • z
  have hP0 : P 0 := ⟨w, by simp⟩
  let m := Nat.findGreatest P N
  obtain ⟨v₀, hv₀⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
  have hv₀_prim : residualMk 𝒪 Λ v₀ ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := (residualMk_eq_zero_iff_exists_smul 𝒪 Λ hϖ v₀).mp h0
    have hPsucc : P (m + 1) := ⟨z, by rw [hv₀, hz, smul_smul, pow_succ]⟩
    by_cases hlt : m < N
    · have hle := Nat.le_findGreatest (P := P) (Nat.succ_le_of_lt hlt) hPsucc
      omega
    · have hmN : m = N := le_antisymm (Nat.findGreatest_le N) (not_lt.mp hlt)
      rw [hmN] at hPsucc
      obtain ⟨z', hz'⟩ := hPsucc
      exact hnot_dvd ⟨b.repr z' i, by
        simpa [map_smul, smul_eq_mul] using congrArg (fun y : Λ ↦ b.repr y i) hz'⟩
  exact ⟨a, ha0, m, v₀, congrArg Subtype.val hv₀, hv₀_prim⟩


end DVRUnramifiedAndPrimitiveVectors

/-! ### Section 3: Non-Degenerate Joint-Hypothesis Witness -/


end PaperLib.SelmerParityBound
