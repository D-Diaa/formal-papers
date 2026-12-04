/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.QuotientDiagram

/-!
# Quotient Isomorphisms for Exponentially Weighted Bruhat–Schwartz Spaces `S_I(G)`

For a Hausdorff second-countable locally compact abelian group `G` equipped with an
`ℝ>0`-modulation `ModulatedGroup G`, an open subset `I ⊆ ℝ` containing `0` (in particular any
nonempty open connected interval containing `0`), and a finite tuple `S = (γ₁, …, γ_N)` (counted
with multiplicity) of elements `γ_k ∈ G` with `1 < modReal γ_k`, this module establishes the
canonical linear topological quotient isomorphisms unconditionally under standard Lean axioms:

`S_E(G) / P_S S_E(G) ≃L[ℂ] S_I(G) / P_S S_I(G) ≃L[ℂ] S(G) / P_S S(G)`.

Using the quotient maps, `G₁`-isotypic product injectivity, and 3×3 algebraic bijectivity
established in `QuotientDiagram`:

1. **Topological isomorphism upgrade**: passing to the webbed strict-LF refinement
   `ModulatedExpBornological G I ⧸ range P_S^born` and applying Köthe's open mapping theorem
   (`continuousLinearEquivOfWebbedRefinement`) into the bornological quotient `S(G) / P_S S(G)`,
   together with interval-inclusion isomorphisms `S_{I₂}(G) / P_S ≃L[ℂ] S_{I₁}(G) / P_S`, the
   3×3 diagram squares, and induced `G₁`-isotypic quotient isomorphisms.
2. **Non-vacuity and concrete domain witnesses**: tailored entire bumps on arbitrary modulated
   groups, `Circle × ℝ≥0ˣ`, and number-field idele class groups `IdeleClassGroup (𝓞 K) K`
   (including continuous injective Hardy–Sobolev embeddings).

## Main definitions

* `PaperLib.ModulatedBruhat.modulatedEntireToSchwartzQuotientEquiv`,
  `PaperLib.ModulatedBruhat.modulatedExpToSchwartzQuotientEquiv`,
  `PaperLib.ModulatedBruhat.modulatedEntireToExpQuotientEquiv`,
  `PaperLib.ModulatedBruhat.modulatedExpInclQuotientEquiv`,
  `PaperLib.ModulatedBruhat.modulatedQuotientEquivsOfFn`: canonical linear topological quotient
  isomorphisms between `S_E(G) / P_S`, `S_I(G) / P_S`, and `S(G) / P_S`.
* `PaperLib.ModulatedBruhat.modulatedEntireToExpRangeQuotientEquiv`,
  `PaperLib.ModulatedBruhat.modulatedExpToSchwartzRangeQuotientEquiv`: leftmost vertical
  equivalences in the 3×3 topological diagram.
* `PaperLib.ModulatedBruhat.modulatedEntireToExpIsotypicQuotientEquiv`,
  `PaperLib.ModulatedBruhat.modulatedExpToSchwartzIsotypicQuotientEquiv`: induced linear
  topological isomorphisms on `G₁`-isotypic quotients.
* `PaperLib.ModulatedBruhat.modulatedEntireCharacterBump`: tailored compactly supported entire
  Bruhat–Schwartz bump supported solely in mode `χ`.

## Main results

* `PaperLib.ModulatedBruhat.modulatedEntireToExp_diagram_left_comm`,
  `PaperLib.ModulatedBruhat.modulatedEntireToExp_diagram_right_comm`,
  `PaperLib.ModulatedBruhat.modulatedExpToSchwartz_diagram_left_comm`,
  `PaperLib.ModulatedBruhat.modulatedExpToSchwartz_diagram_right_comm`: commutativity of the
  squares in the 3×3 topological quotient isomorphism diagram.
* `PaperLib.ModulatedBruhat.modulatedEntireToExpQuotientEquiv_comm_isotypicProj`,
  `PaperLib.ModulatedBruhat.modulatedExpToSchwartzQuotientEquiv_comm_isotypicProj`,
  `PaperLib.ModulatedBruhat.modulatedEntireToSchwartzQuotientEquiv_comm_isotypicProj`: intertwining
  of quotient isomorphisms with `G₁`-isotypic projections.
* `PaperLib.ModulatedBruhat.modulatedEntireToSchwartz_characterBump_notMem_range_iterDiffOp`,
  `PaperLib.ModulatedBruhat.modulatedEntireCharacterBump_notMem_range_iterDiffOp`,
  `PaperLib.ModulatedBruhat.nontrivial_modulatedSchwartzQuotient`,
  `PaperLib.ModulatedBruhat.nontrivial_modulatedEntireQuotient`,
  `PaperLib.ModulatedBruhat.nontrivial_modulatedExpQuotient`,
  `PaperLib.ModulatedBruhat.nontrivial_modulatedExpQuotient_isotypic`: non-membership of character
  bumps in `range P_S` and nontriviality of quotients and their `G₁`-isotypic components.
* `PaperLib.ModulatedBruhat.modulatedExpQuotient_isomorphisms`: packaged main theorem combining
  Hausdorffness, local convexity, nontriviality, quotient and isotypic isomorphisms, and injective
  Hardy–Sobolev embeddings on connected open neighborhoods of `0`.
* `PaperLib.ModulatedBruhat.circleProd_nontrivial_char_quotient`,
  `PaperLib.ModulatedBruhat.ideleClass_modulatedQuotient_isomorphisms`,
  `PaperLib.ModulatedBruhat.ideleClass_hardySobolev_injective`: concrete domain instantiations on
  `Circle × ℝ≥0ˣ` and number-field idele class groups `IdeleClassGroup (𝓞 K) K`.

## References

* [F. Trèves, *Topological vector spaces, distributions and kernels*][treves1967] (1967), Academic
  Press, New York-London, Ch. 19–25, MR225131.
* [N. Bourbaki, *Topological vector spaces. Chapters 1–5*][bourbaki1987] (1987), Springer-Verlag,
  Berlin, Ch. I–IV, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4, MR910295.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), New York, NY: McGraw-Hill, Ch. 1–4, 7, ISBN
  0-07-054236-8, Zbl 0867.46001.

## Tags

bruhat-schwartz space, locally convex quotient, webbed space, kothe open mapping theorem,
idele class group
-/

public section

noncomputable section

open MeasureTheory NumberField Set TauCeti.GlobalNumberFields
open scoped ComplexOrder ContDiff NNReal SchwartzMap

namespace PaperLib.ModulatedBruhat

open _root_.ModulatedBruhat

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [ModulatedGroup G]

/-! ### Topological isomorphism upgrade via Köthe's open mapping theorem -/

section QuotientIsomorphisms

private def upgradeExpQuotientEquivWithSpec [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ)
    (f : (ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) →L[ℂ]
      (ModulatedSchwartz G ⧸
        LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap))
    (hf_bij : Function.Bijective f) :
    { eqv : (ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) ≃L[ℂ]
      (ModulatedSchwartz G ⧸
        LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) //
      eqv.toContinuousLinearMap = f } := by
  classical
  have hNat := exists_nat_surjective_dualFinset (G := G)
  let e := Classical.choose hNat
  have he : Function.Surjective e := Classical.choose_spec hNat
  have _ : LocallyConvexSpace ℝ (ModulatedExpBornological G I ⧸
      LinearMap.range (modulatedExpBornologicalIterDiffOp (G := G) I S).toLinearMap) :=
    locallyConvexSpace_real_modulatedExpBornologicalQuotient I S
  have _ : WebbedSpace ℂ (ModulatedExpBornological G I ⧸
      LinearMap.range (modulatedExpBornologicalIterDiffOp (G := G) I S).toLinearMap) :=
    webbedSpace_modulatedExpBornologicalQuotient hI_open ⟨0, h0⟩ S
  have _ : LocallyConvexSpace ℝ (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) :=
    locallyConvexSpace_real_quotient _
  have _ : T2Space (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
    t2Space_modulatedSchwartzQuotient S hS
  have _ : BornologicalSpace ℂ (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
    bornologicalSpace_modulatedSchwartzQuotient S
  refine ⟨continuousLinearEquivOfWebbedRefinement
    (modulatedExpBornologicalQuotientId I S)
    (modulatedExpBornologicalQuotientId_bijective I S)
    f hf_bij
    (fun n : ℕ ↦ ((LinearMap.range
      (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap).mkQ.restrictScalars ℝ).comp
        ((schwartzStepInclLM (G := G) (e n)).restrictScalars ℝ))
    (modulatedSchwartzQuotient_topology_eq_nat S e he),
    continuousLinearEquivOfWebbedRefinement_toContinuousLinearMap ..⟩

/-- Canonical linear topological isomorphism `S_E(G) / P_S S_E(G) ≃L[ℂ] S(G) / P_S S(G)` when
`G` is Hausdorff and second countable, upgraded from the strict-LF webbed refinement via Köthe's
open mapping theorem. -/
def modulatedEntireToSchwartzQuotientEquiv [T2Space G] [SecondCountableTopology G]
    (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (ModulatedEntireSchwartz G ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap) ≃L[ℂ]
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
  (upgradeExpQuotientEquivWithSpec Set.univ isOpen_univ (Set.mem_univ 0) S hS
    (modulatedEntireToSchwartzQuotientMap S)
    (modulatedEntireToSchwartzQuotientMap_bijective S hS)).1

@[simp]
theorem modulatedEntireToSchwartzQuotientEquiv_toContinuousLinearMap [T2Space G]
    [SecondCountableTopology G] (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedEntireToSchwartzQuotientEquiv (G := G) S hS).toContinuousLinearMap =
      modulatedEntireToSchwartzQuotientMap S :=
  (upgradeExpQuotientEquivWithSpec Set.univ isOpen_univ (Set.mem_univ 0) S hS
    (modulatedEntireToSchwartzQuotientMap S)
    (modulatedEntireToSchwartzQuotientMap_bijective S hS)).2

@[simp]
theorem modulatedEntireToSchwartzQuotientEquiv_mk [T2Space G] [SecondCountableTopology G]
    (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) (φ : ModulatedEntireSchwartz G) :
    modulatedEntireToSchwartzQuotientEquiv S hS (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedEntireToSchwartz φ) :=
  (DFunLike.congr_fun
    (modulatedEntireToSchwartzQuotientEquiv_toContinuousLinearMap (G := G) S hS)
    (Submodule.Quotient.mk φ)).trans (modulatedEntireToSchwartzQuotientMap_mk S φ)

/-- Canonical linear topological isomorphism `S_I(G) / P_S S_I(G) ≃L[ℂ] S(G) / P_S S(G)` when
`G` is Hausdorff and second countable and `I ⊆ ℝ` is open with `0 ∈ I`, upgraded from the
strict-LF webbed refinement `ModulatedExpBornological G I ⧸ range P_S` via Köthe's open mapping
theorem. -/
def modulatedExpToSchwartzQuotientEquiv [T2Space G] [SecondCountableTopology G] (I : Set ℝ)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) ≃L[ℂ]
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
  (upgradeExpQuotientEquivWithSpec I hI_open h0 S hS
    (modulatedExpToSchwartzQuotientMap I h0 S)
    (modulatedExpToSchwartzQuotientMap_bijective I h0 S hS)).1

@[simp]
theorem modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap [T2Space G]
    [SecondCountableTopology G] (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedExpToSchwartzQuotientEquiv (G := G) I hI_open h0 S hS).toContinuousLinearMap =
      modulatedExpToSchwartzQuotientMap I h0 S :=
  (upgradeExpQuotientEquivWithSpec I hI_open h0 S hS
    (modulatedExpToSchwartzQuotientMap I h0 S)
    (modulatedExpToSchwartzQuotientMap_bijective I h0 S hS)).2

@[simp]
theorem modulatedExpToSchwartzQuotientEquiv_mk [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) (φ : ModulatedExpSchwartz G I) :
    modulatedExpToSchwartzQuotientEquiv I hI_open h0 S hS (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedExpToSchwartz I h0 φ) :=
  (DFunLike.congr_fun
    (modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap (G := G) I hI_open h0 S hS)
    (Submodule.Quotient.mk φ)).trans (modulatedExpToSchwartzQuotientMap_mk I h0 S φ)

/-- Canonical linear topological isomorphism `S_E(G) / P_S S_E(G) ≃L[ℂ] S_I(G) / P_S S_I(G)` when
`G` is Hausdorff and second countable and `I ⊆ ℝ` is open with `0 ∈ I`. -/
def modulatedEntireToExpQuotientEquiv [T2Space G] [SecondCountableTopology G] (I : Set ℝ)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (ModulatedEntireSchwartz G ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap) ≃L[ℂ]
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) :=
  (modulatedEntireToSchwartzQuotientEquiv S hS).trans
    (modulatedExpToSchwartzQuotientEquiv I hI_open h0 S hS).symm

private lemma trans_symm_toContinuousLinearMap_eq
    {E₁ E₂ F : Type*} [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (e₁ : E₁ ≃L[ℂ] F) (e₂ : E₂ ≃L[ℂ] F) {f₁ : E₁ →L[ℂ] F} {f₂ : E₂ →L[ℂ] F}
    {g : E₁ →L[ℂ] E₂}
    (he₁ : e₁.toContinuousLinearMap = f₁) (he₂ : e₂.toContinuousLinearMap = f₂)
    (hcomp : f₂.comp g = f₁) :
    (e₁.trans e₂.symm).toContinuousLinearMap = g := by
  ext q
  apply e₂.injective
  change e₂ (e₂.symm (e₁ q)) = e₂ (g q)
  rw [e₂.apply_symm_apply]
  have h1 : e₁ q = f₁ q := DFunLike.congr_fun he₁ q
  have h2 : e₂ (g q) = f₂ (g q) := DFunLike.congr_fun he₂ (g q)
  rw [h1, h2]
  exact (DFunLike.congr_fun hcomp q).symm

@[simp]
theorem modulatedEntireToExpQuotientEquiv_toContinuousLinearMap [T2Space G]
    [SecondCountableTopology G] (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedEntireToExpQuotientEquiv (G := G) I hI_open h0 S hS).toContinuousLinearMap =
      modulatedEntireToExpQuotientMap I S :=
  trans_symm_toContinuousLinearMap_eq
    (modulatedEntireToSchwartzQuotientEquiv S hS)
    (modulatedExpToSchwartzQuotientEquiv I hI_open h0 S hS)
    (modulatedEntireToSchwartzQuotientEquiv_toContinuousLinearMap (G := G) S hS)
    (modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap (G := G) I hI_open h0 S hS)
    (modulatedExpToSchwartzQuotientMap_comp_entireToExpQuotientMap I h0 S)

@[simp]
theorem modulatedEntireToExpQuotientEquiv_mk [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) (φ : ModulatedEntireSchwartz G) :
    modulatedEntireToExpQuotientEquiv I hI_open h0 S hS (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedEntireToExp I φ) :=
  (DFunLike.congr_fun
    (modulatedEntireToExpQuotientEquiv_toContinuousLinearMap (G := G) I hI_open h0 S hS)
    (Submodule.Quotient.mk φ)).trans (modulatedEntireToExpQuotientMap_mk I S φ)

/-- Composition compatibility:
`(S_E/P_S S_E ≃ S_I/P_S S_I).trans (S_I/P_S S_I ≃ S/P_S S) = (S_E/P_S S_E ≃ S/P_S S)`. -/
theorem modulatedEntireToExpQuotientEquiv_trans_expToSchwartz [T2Space G]
    [SecondCountableTopology G] (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedEntireToExpQuotientEquiv (G := G) I hI_open h0 S hS).trans
        (modulatedExpToSchwartzQuotientEquiv I hI_open h0 S hS) =
      modulatedEntireToSchwartzQuotientEquiv S hS := by
  ext q
  simp [modulatedEntireToExpQuotientEquiv]

/-- General interval-inclusion quotient linear topological isomorphism
`S_{I₂}(G) / P_S S_{I₂}(G) ≃L[ℂ] S_{I₁}(G) / P_S S_{I₁}(G)` for open `I₁ ⊆ I₂` with `0 ∈ I₁`. -/
def modulatedExpInclQuotientEquiv [T2Space G] [SecondCountableTopology G] {I₁ I₂ : Set ℝ}
    (hI : I₁ ⊆ I₂) (hI₁_open : IsOpen I₁) (hI₂_open : IsOpen I₂) (h0 : (0 : ℝ) ∈ I₁)
    (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (ModulatedExpSchwartz G I₂ ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I₂ S).toLinearMap) ≃L[ℂ]
    (ModulatedExpSchwartz G I₁ ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I₁ S).toLinearMap) :=
  (modulatedExpToSchwartzQuotientEquiv I₂ hI₂_open (hI h0) S hS).trans
    (modulatedExpToSchwartzQuotientEquiv I₁ hI₁_open h0 S hS).symm

@[simp]
theorem modulatedExpInclQuotientEquiv_toContinuousLinearMap [T2Space G]
    [SecondCountableTopology G] {I₁ I₂ : Set ℝ} (hI : I₁ ⊆ I₂) (hI₁_open : IsOpen I₁)
    (hI₂_open : IsOpen I₂) (h0 : (0 : ℝ) ∈ I₁) (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    (modulatedExpInclQuotientEquiv (G := G) hI hI₁_open hI₂_open h0 S hS).toContinuousLinearMap =
      modulatedExpInclQuotientMap hI S :=
  trans_symm_toContinuousLinearMap_eq
    (modulatedExpToSchwartzQuotientEquiv I₂ hI₂_open (hI h0) S hS)
    (modulatedExpToSchwartzQuotientEquiv I₁ hI₁_open h0 S hS)
    (modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap (G := G) I₂ hI₂_open (hI h0) S hS)
    (modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap (G := G) I₁ hI₁_open h0 S hS)
    (modulatedExpToSchwartzQuotientMap_comp_expInclQuotientMap hI h0 S)

@[simp]
theorem modulatedExpInclQuotientEquiv_mk [T2Space G] [SecondCountableTopology G]
    {I₁ I₂ : Set ℝ} (hI : I₁ ⊆ I₂) (hI₁_open : IsOpen I₁) (hI₂_open : IsOpen I₂)
    (h0 : (0 : ℝ) ∈ I₁) (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ)
    (φ : ModulatedExpSchwartz G I₂) :
    modulatedExpInclQuotientEquiv hI hI₁_open hI₂_open h0 S hS (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedExpIncl hI φ) :=
  (DFunLike.congr_fun
    (modulatedExpInclQuotientEquiv_toContinuousLinearMap (G := G) hI hI₁_open hI₂_open h0 S hS)
    (Submodule.Quotient.mk φ)).trans (modulatedExpInclQuotientMap_mk hI S φ)

/-- Tuple-indexed formulation of the canonical quotient linear topological isomorphisms for
`S = (γ₁, …, γ_N)` (`1 < modReal (γ k)` for all `k : Fin N`). -/
def modulatedQuotientEquivsOfFn [T2Space G] [SecondCountableTopology G] {N : ℕ} (I : Set ℝ)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (γ : Fin N → G)
    (hγ : ∀ k : Fin N, 1 < modReal (γ k)) :
    ((ModulatedEntireSchwartz G ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ (List.ofFn γ)).toLinearMap) ≃L[ℂ]
      (ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I (List.ofFn γ)).toLinearMap)) ×
    ((ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I (List.ofFn γ)).toLinearMap) ≃L[ℂ]
      (ModulatedSchwartz G ⧸
        LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (List.ofFn γ)).toLinearMap)) :=
  let hS : ∀ δ ∈ List.ofFn γ, 1 < modReal δ := by
    intro δ hδ
    rw [List.mem_ofFn] at hδ
    obtain ⟨k, rfl⟩ := hδ
    exact hγ k
  (modulatedEntireToExpQuotientEquiv I hI_open h0 (List.ofFn γ) hS,
    modulatedExpToSchwartzQuotientEquiv I hI_open h0 (List.ofFn γ) hS)

@[simp]
theorem modulatedQuotientEquivsOfFn_fst [T2Space G] [SecondCountableTopology G] {N : ℕ}
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (γ : Fin N → G)
    (hγ : ∀ k : Fin N, 1 < modReal (γ k)) :
    (modulatedQuotientEquivsOfFn I hI_open h0 γ hγ).1 =
      modulatedEntireToExpQuotientEquiv I hI_open h0 (List.ofFn γ)
        (fun _ hδ ↦ let ⟨k, hk⟩ := List.mem_ofFn.mp hδ; hk ▸ hγ k) := by
  rw [modulatedQuotientEquivsOfFn]

@[simp]
theorem modulatedQuotientEquivsOfFn_snd [T2Space G] [SecondCountableTopology G] {N : ℕ}
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (γ : Fin N → G)
    (hγ : ∀ k : Fin N, 1 < modReal (γ k)) :
    (modulatedQuotientEquivsOfFn I hI_open h0 γ hγ).2 =
      modulatedExpToSchwartzQuotientEquiv I hI_open h0 (List.ofFn γ)
        (fun _ hδ ↦ let ⟨k, hk⟩ := List.mem_ofFn.mp hδ; hk ▸ hγ k) := by
  rw [modulatedQuotientEquivsOfFn]

/-- Leftmost vertical linear topological isomorphism
`P_γ S_E(G) / P_S S_E(G) ≃L[ℂ] P_γ S_I(G) / P_S S_I(G)`. -/
def modulatedEntireToExpRangeQuotientEquiv [T2Space G] [SecondCountableTopology G] (I : Set ℝ)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ) (S₀ : List G)
    (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) :
    ((LinearMap.range (modulatedExpDiffOp (G := G) Set.univ γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedExpDiffOp (G := G) Set.univ γ).toLinearMap).subtype)) ≃L[ℂ]
    ((LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap).subtype)) :=
  ((modulatedExpQuotientTailEquiv Set.univ (Set.mem_univ 0) hγ S₀).symm.trans
    (modulatedEntireToExpQuotientEquiv I hI_open h0 S₀ hS₀)).trans
      (modulatedExpQuotientTailEquiv I h0 hγ S₀)

@[simp]
theorem modulatedEntireToExpRangeQuotientEquiv_toContinuousLinearMap [T2Space G]
    [SecondCountableTopology G] (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    {γ : G} (hγ : 1 < modReal γ) (S₀ : List G) (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) :
    (modulatedEntireToExpRangeQuotientEquiv (G := G)
        I hI_open h0 hγ S₀ hS₀).toContinuousLinearMap =
      modulatedEntireToExpRangeQuotientMap I γ S₀ := by
  have hcomp : ((modulatedExpQuotientTailEquiv (G := G) I h0 hγ S₀).toContinuousLinearMap.comp
      (modulatedEntireToExpQuotientEquiv I hI_open h0 S₀ hS₀).toContinuousLinearMap).comp
        (modulatedExpQuotientTailEquiv Set.univ (Set.mem_univ 0) hγ S₀).symm.toContinuousLinearMap =
      modulatedEntireToExpRangeQuotientMap I γ S₀ := by
    rw [modulatedEntireToExpQuotientEquiv_toContinuousLinearMap,
      ← modulatedEntireToExp_tail_comm I h0 hγ S₀, ContinuousLinearMap.comp_assoc]
    ext q
    simp
  exact hcomp

@[simp]
theorem modulatedEntireToExpRangeQuotientEquiv_mk [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ)
    (S₀ : List G) (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) (φ : ModulatedEntireSchwartz G) :
    modulatedEntireToExpRangeQuotientEquiv I hI_open h0 hγ S₀ hS₀
        (Submodule.Quotient.mk ⟨modulatedExpDiffOp Set.univ γ φ,
          LinearMap.mem_range.mpr ⟨φ, rfl⟩⟩) =
      Submodule.Quotient.mk ⟨modulatedExpDiffOp I γ (modulatedEntireToExp I φ),
        LinearMap.mem_range.mpr ⟨modulatedEntireToExp I φ, rfl⟩⟩ :=
  (DFunLike.congr_fun
    (modulatedEntireToExpRangeQuotientEquiv_toContinuousLinearMap (G := G)
      I hI_open h0 hγ S₀ hS₀) _).trans (modulatedEntireToExpRangeQuotientMap_mk I γ S₀ φ)

/-- Leftmost vertical linear topological isomorphism
`P_γ S_I(G) / P_S S_I(G) ≃L[ℂ] P_γ S(G) / P_S S(G)`. -/
def modulatedExpToSchwartzRangeQuotientEquiv [T2Space G] [SecondCountableTopology G] (I : Set ℝ)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ) (S₀ : List G)
    (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) :
    ((LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap).subtype)) ≃L[ℂ]
    ((LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap).subtype)) :=
  ((modulatedExpQuotientTailEquiv I h0 hγ S₀).symm.trans
    (modulatedExpToSchwartzQuotientEquiv I hI_open h0 S₀ hS₀)).trans
      (modulatedSchwartzQuotientTailEquiv hγ S₀)

@[simp]
theorem modulatedExpToSchwartzRangeQuotientEquiv_toContinuousLinearMap [T2Space G]
    [SecondCountableTopology G] (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    {γ : G} (hγ : 1 < modReal γ) (S₀ : List G) (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) :
    (modulatedExpToSchwartzRangeQuotientEquiv (G := G)
        I hI_open h0 hγ S₀ hS₀).toContinuousLinearMap =
      modulatedExpToSchwartzRangeQuotientMap I h0 γ S₀ := by
  have hcomp : ((modulatedSchwartzQuotientTailEquiv (G := G) hγ S₀).toContinuousLinearMap.comp
      (modulatedExpToSchwartzQuotientEquiv I hI_open h0 S₀ hS₀).toContinuousLinearMap).comp
        (modulatedExpQuotientTailEquiv I h0 hγ S₀).symm.toContinuousLinearMap =
      modulatedExpToSchwartzRangeQuotientMap I h0 γ S₀ := by
    rw [modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap,
      ← modulatedExpToSchwartz_tail_comm I h0 hγ S₀, ContinuousLinearMap.comp_assoc]
    ext q
    simp
  exact hcomp

@[simp]
theorem modulatedExpToSchwartzRangeQuotientEquiv_mk [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ)
    (S₀ : List G) (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) (φ : ModulatedExpSchwartz G I) :
    modulatedExpToSchwartzRangeQuotientEquiv I hI_open h0 hγ S₀ hS₀
        (Submodule.Quotient.mk ⟨modulatedExpDiffOp I γ φ,
          LinearMap.mem_range.mpr ⟨φ, rfl⟩⟩) =
      Submodule.Quotient.mk ⟨modulatedSchwartzDiffOp γ (modulatedExpToSchwartz I h0 φ),
        LinearMap.mem_range.mpr ⟨modulatedExpToSchwartz I h0 φ, rfl⟩⟩ :=
  (DFunLike.congr_fun
    (modulatedExpToSchwartzRangeQuotientEquiv_toContinuousLinearMap (G := G)
      I hI_open h0 hγ S₀ hS₀) _).trans (modulatedExpToSchwartzRangeQuotientMap_mk I h0 γ S₀ φ)

/-- Commutativity of the top-left square in the 3×3 quotient isomorphism diagram
(`S_E` to `S_I`). -/
theorem modulatedEntireToExp_diagram_left_comm [T2Space G] [SecondCountableTopology G] (I : Set ℝ)
    (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ) (S₀ : List G)
    (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) :
    (modulatedExpQuotientRangeIncl (G := G) I γ S₀).comp
        (modulatedEntireToExpRangeQuotientEquiv I hI_open h0 hγ S₀ hS₀).toContinuousLinearMap =
      (modulatedEntireToExpQuotientEquiv I hI_open h0 (γ :: S₀)
          (List.forall_mem_cons.mpr ⟨hγ, hS₀⟩)).toContinuousLinearMap.comp
        (modulatedExpQuotientRangeIncl Set.univ γ S₀) := by
  rw [modulatedEntireToExpRangeQuotientEquiv_toContinuousLinearMap,
    modulatedEntireToExpQuotientEquiv_toContinuousLinearMap]
  exact modulatedEntireToExpMap_diagram_left_comm I γ S₀

/-- Commutativity of the top-right square in the 3×3 quotient isomorphism diagram (`S_E` to
`S_I`). -/
theorem modulatedEntireToExp_diagram_right_comm [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ)
    (S₀ : List G) (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) :
    (modulatedExpQuotientProjHead (G := G) I γ S₀).comp
        (modulatedEntireToExpQuotientEquiv I hI_open h0 (γ :: S₀)
          (List.forall_mem_cons.mpr ⟨hγ, hS₀⟩)).toContinuousLinearMap =
      (modulatedEntireToExpQuotientEquiv I hI_open h0 [γ]
          (List.forall_mem_singleton.mpr hγ)).toContinuousLinearMap.comp
        (modulatedExpQuotientProjHead Set.univ γ S₀) := by
  rw [modulatedEntireToExpQuotientEquiv_toContinuousLinearMap,
    modulatedEntireToExpQuotientEquiv_toContinuousLinearMap]
  exact modulatedEntireToExpMap_diagram_right_comm I γ S₀

/-- Commutativity of the bottom-left square in the 3×3 quotient isomorphism diagram (`S_I` to
`S`). -/
theorem modulatedExpToSchwartz_diagram_left_comm [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ)
    (S₀ : List G) (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) :
    (modulatedSchwartzQuotientRangeIncl (G := G) γ S₀).comp
        (modulatedExpToSchwartzRangeQuotientEquiv I hI_open h0 hγ S₀ hS₀).toContinuousLinearMap =
      (modulatedExpToSchwartzQuotientEquiv I hI_open h0 (γ :: S₀)
          (List.forall_mem_cons.mpr ⟨hγ, hS₀⟩)).toContinuousLinearMap.comp
        (modulatedExpQuotientRangeIncl I γ S₀) := by
  rw [modulatedExpToSchwartzRangeQuotientEquiv_toContinuousLinearMap,
    modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap]
  exact modulatedExpToSchwartzMap_diagram_left_comm I h0 γ S₀

/-- Commutativity of the bottom-right square in the 3×3 quotient isomorphism diagram (`S_I` to
`S`). -/
theorem modulatedExpToSchwartz_diagram_right_comm [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ)
    (S₀ : List G) (hS₀ : ∀ δ ∈ S₀, 1 < modReal δ) :
    (modulatedSchwartzQuotientProjHead (G := G) γ S₀).comp
        (modulatedExpToSchwartzQuotientEquiv I hI_open h0 (γ :: S₀)
          (List.forall_mem_cons.mpr ⟨hγ, hS₀⟩)).toContinuousLinearMap =
      (modulatedExpToSchwartzQuotientEquiv I hI_open h0 [γ]
          (List.forall_mem_singleton.mpr hγ)).toContinuousLinearMap.comp
        (modulatedExpQuotientProjHead I γ S₀) := by
  rw [modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap,
    modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap]
  exact modulatedExpToSchwartzMap_diagram_right_comm I h0 γ S₀

/-- `modulatedEntireToExpQuotientEquiv` intertwines `G₁`-isotypic projections. -/
theorem modulatedEntireToExpQuotientEquiv_comm_isotypicProj [T2Space G]
    [SecondCountableTopology G] (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpQuotientIsotypicProj (G := G) I S χ).comp
        (modulatedEntireToExpQuotientEquiv I hI_open h0 S hS).toContinuousLinearMap =
      (modulatedEntireToExpQuotientEquiv I hI_open h0 S hS).toContinuousLinearMap.comp
        (modulatedExpQuotientIsotypicProj Set.univ S χ) := by
  rw [modulatedEntireToExpQuotientEquiv_toContinuousLinearMap]
  exact modulatedEntireToExpQuotientMap_comm_isotypicProj I S χ

/-- `modulatedExpToSchwartzQuotientEquiv` intertwines `G₁`-isotypic projections. -/
theorem modulatedExpToSchwartzQuotientEquiv_comm_isotypicProj [T2Space G]
    [SecondCountableTopology G] (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzQuotientIsotypicProj (G := G) S χ).comp
        (modulatedExpToSchwartzQuotientEquiv I hI_open h0 S hS).toContinuousLinearMap =
      (modulatedExpToSchwartzQuotientEquiv I hI_open h0 S hS).toContinuousLinearMap.comp
        (modulatedExpQuotientIsotypicProj I S χ) := by
  rw [modulatedExpToSchwartzQuotientEquiv_toContinuousLinearMap]
  exact modulatedExpToSchwartzQuotientMap_comm_isotypicProj I h0 S χ

/-- `modulatedEntireToSchwartzQuotientEquiv` intertwines `G₁`-isotypic projections. -/
theorem modulatedEntireToSchwartzQuotientEquiv_comm_isotypicProj [T2Space G]
    [SecondCountableTopology G] (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzQuotientIsotypicProj (G := G) S χ).comp
        (modulatedEntireToSchwartzQuotientEquiv S hS).toContinuousLinearMap =
      (modulatedEntireToSchwartzQuotientEquiv S hS).toContinuousLinearMap.comp
        (modulatedExpQuotientIsotypicProj Set.univ S χ) := by
  rw [modulatedEntireToSchwartzQuotientEquiv_toContinuousLinearMap]
  exact modulatedEntireToSchwartzQuotientMap_comm_isotypicProj S χ

private def restrictEquivToRange {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (e : E ≃L[ℂ] F) (P₁ : E →L[ℂ] E) (P₂ : F →L[ℂ] F)
    (hcomm : P₂.comp e.toContinuousLinearMap = e.toContinuousLinearMap.comp P₁) :
    LinearMap.range P₁.toLinearMap ≃L[ℂ] LinearMap.range P₂.toLinearMap :=
  ContinuousLinearEquiv.equivOfInverse
    ((e.toContinuousLinearMap.comp (LinearMap.range P₁.toLinearMap).subtypeL).codRestrict
      (LinearMap.range P₂.toLinearMap)
      fun ⟨_, x, hx⟩ ↦ ⟨e x, (DFunLike.congr_fun hcomm x).trans (congrArg e hx)⟩)
    ((e.symm.toContinuousLinearMap.comp (LinearMap.range P₂.toLinearMap).subtypeL).codRestrict
      (LinearMap.range P₁.toLinearMap)
      fun ⟨_, x, rfl⟩ ↦ ⟨e.symm x, by
        have hC := DFunLike.congr_fun hcomm (e.symm x)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply] at hC
        have hC' := congrArg e.symm hC
        simp only [ContinuousLinearEquiv.symm_apply_apply] at hC'
        exact hC'.symm⟩)
    (fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x))
    (fun ⟨x, _⟩ ↦ Subtype.ext (e.apply_symm_apply x))

private lemma restrictEquivToRange_apply {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (e : E ≃L[ℂ] F) (P₁ : E →L[ℂ] E) (P₂ : F →L[ℂ] F)
    (hcomm : P₂.comp e.toContinuousLinearMap = e.toContinuousLinearMap.comp P₁)
    (y : LinearMap.range P₁.toLinearMap) :
    (restrictEquivToRange e P₁ P₂ hcomm y).1 = e y.1 :=
  rfl

/-- Induced linear topological isomorphism on `χ`-isotypic quotients:
`S_E(G)(χ) / P_S S_E(G)(χ) ≃L[ℂ] S_I(G)(χ) / P_S S_I(G)(χ)`. -/
def modulatedEntireToExpIsotypicQuotientEquiv [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) (χ : PontryaginDual (normOneSubgroup G)) :
    ((LinearMap.range (modulatedExpIsotypicProj (G := G) Set.univ χ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap).comap
        (LinearMap.range (modulatedExpIsotypicProj (G := G) Set.univ χ).toLinearMap).subtype)) ≃L[ℂ]
    ((LinearMap.range (modulatedExpIsotypicProj (G := G) I χ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap).comap
        (LinearMap.range (modulatedExpIsotypicProj (G := G) I χ).toLinearMap).subtype)) :=
  ((modulatedExpQuotientIsotypicEquiv Set.univ S χ).symm.trans
    (restrictEquivToRange (modulatedEntireToExpQuotientEquiv I hI_open h0 S hS)
      (modulatedExpQuotientIsotypicProj Set.univ S χ)
      (modulatedExpQuotientIsotypicProj I S χ)
      (modulatedEntireToExpQuotientEquiv_comm_isotypicProj I hI_open h0 S hS χ))).trans
    (modulatedExpQuotientIsotypicEquiv I S χ)

@[simp]
theorem modulatedEntireToExpIsotypicQuotientEquiv_conj [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) (χ : PontryaginDual (normOneSubgroup G))
    (q : LinearMap.range (modulatedExpQuotientIsotypicProj (G := G) Set.univ S χ).toLinearMap) :
    ((modulatedExpQuotientIsotypicEquiv I S χ).symm
      (modulatedEntireToExpIsotypicQuotientEquiv I hI_open h0 S hS χ
        (modulatedExpQuotientIsotypicEquiv Set.univ S χ q))).1 =
      modulatedEntireToExpQuotientEquiv I hI_open h0 S hS q.1 := by
  simp [modulatedEntireToExpIsotypicQuotientEquiv, restrictEquivToRange_apply]

/-- Induced linear topological isomorphism on `χ`-isotypic quotients:
`S_I(G)(χ) / P_S S_I(G)(χ) ≃L[ℂ] S(G)(χ) / P_S S(G)(χ)`. -/
def modulatedExpToSchwartzIsotypicQuotientEquiv [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) (χ : PontryaginDual (normOneSubgroup G)) :
    ((LinearMap.range (modulatedExpIsotypicProj (G := G) I χ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap).comap
        (LinearMap.range (modulatedExpIsotypicProj (G := G) I χ).toLinearMap).subtype)) ≃L[ℂ]
    ((LinearMap.range (modulatedSchwartzIsotypicProj (G := G) χ).toLinearMap) ⧸
      ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap).comap
        (LinearMap.range (modulatedSchwartzIsotypicProj (G := G) χ).toLinearMap).subtype)) :=
  ((modulatedExpQuotientIsotypicEquiv I S χ).symm.trans
    (restrictEquivToRange (modulatedExpToSchwartzQuotientEquiv I hI_open h0 S hS)
      (modulatedExpQuotientIsotypicProj I S χ)
      (modulatedSchwartzQuotientIsotypicProj S χ)
      (modulatedExpToSchwartzQuotientEquiv_comm_isotypicProj I hI_open h0 S hS χ))).trans
    (modulatedSchwartzQuotientIsotypicEquiv S χ)

@[simp]
theorem modulatedExpToSchwartzIsotypicQuotientEquiv_conj [T2Space G] [SecondCountableTopology G]
    (I : Set ℝ) (hI_open : IsOpen I) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) (χ : PontryaginDual (normOneSubgroup G))
    (q : LinearMap.range (modulatedExpQuotientIsotypicProj (G := G) I S χ).toLinearMap) :
    ((modulatedSchwartzQuotientIsotypicEquiv S χ).symm
      (modulatedExpToSchwartzIsotypicQuotientEquiv I hI_open h0 S hS χ
        (modulatedExpQuotientIsotypicEquiv I S χ q))).1 =
      modulatedExpToSchwartzQuotientEquiv I hI_open h0 S hS q.1 := by
  simp [modulatedExpToSchwartzIsotypicQuotientEquiv, restrictEquivToRange_apply]

end QuotientIsomorphisms

/-! ### Non-vacuity witnesses and concrete domain instantiations -/

section NonVacuity

private lemma hasCompactSupport_scaledCutoffDiff {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (fun u : ℝ ↦ (cutoffDiff 1 (u * (2 / T)) : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(T / 2)) (b := T / 2))
    fun u hu ↦ ?_
  rw [Function.mem_support] at hu
  by_contra hmem
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
  rcases hmem with hlt | hgt
  · have hle : u * (2 / T) ≤ -1 := by
      have h1 : u * 2 ≤ -T := by linarith
      calc u * (2 / T) = (u * 2) / T := by ring
        _ ≤ (-T) / T := div_le_div_of_nonneg_right h1 hT.le
        _ = -1 := by field_simp [hT.ne']
    exact hu (by simp [cutoffDiff_eq_zero_of_le_neg zero_lt_one hle])
  · have hge : 1 ≤ u * (2 / T) := by
      have h1 : T ≤ u * 2 := by linarith
      calc (1 : ℝ) = T / T := (div_self hT.ne').symm
        _ ≤ (u * 2) / T := div_le_div_of_nonneg_right h1 hT.le
        _ = u * (2 / T) := by ring
    exact hu (by simp [cutoffDiff_eq_zero_of_one_le zero_lt_one hge])

private lemma contDiff_scaledCutoffDiff (T : ℝ) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ (cutoffDiff 1 (u * (2 / T)) : ℂ)) := by
  have hEq : (fun u : ℝ ↦ (cutoffDiff 1 (u * (2 / T)) : ℂ)) =
      fun u : ℝ ↦ ((Real.smoothTransition (u * (2 / T) + 1) -
        Real.smoothTransition (u * (2 / T)) : ℝ) : ℂ) :=
    funext fun u ↦ congrArg Complex.ofReal (cutoffDiff_def 1 (u * (2 / T)))
  rw [hEq]
  exact Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.mul contDiff_const).add contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.mul contDiff_const)))

private def scaledBumpSchwartz {T : ℝ} (hT : 0 < T) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_scaledCutoffDiff hT).toSchwartzMap (contDiff_scaledCutoffDiff T)

private lemma hasCompactSupport_scaledBumpSchwartz {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (scaledBumpSchwartz hT) :=
  hasCompactSupport_scaledCutoffDiff hT

private def scaledBumpEntire {T : ℝ} (hT : 0 < T) : EntireSchwartz :=
  compactSupportToEntireSchwartz (scaledBumpSchwartz hT)
    (hasCompactSupport_scaledBumpSchwartz hT)

private lemma scaledBumpEntire_apply {T : ℝ} (hT : 0 < T) (u : ℝ) :
    scaledBumpEntire hT u = (cutoffDiff 1 (u * (2 / T)) : ℂ) := by
  rw [scaledBumpEntire, compactSupportToEntireSchwartz_apply]
  rfl

/-- Explicit compactly supported entire Bruhat–Schwartz bump on `G` supported solely in the
`χ`-isotypic component, tailored to period `T > 0`. -/
def modulatedEntireCharacterBump (χ : PontryaginDual (normOneSubgroup G)) {T : ℝ} (hT : 0 < T) :
    ModulatedEntireSchwartz G := by
  classical
  refine ⟨fun η ↦ if η = χ then scaledBumpEntire hT else 0,
    ⟨{χ}, fun η hη ↦ ?_, fun N p ↦ ?_⟩⟩
  · have hne : η ≠ χ := fun h ↦ hη (h ▸ Subgroup.subset_closure (by simp))
    simp [hne]
  · refine ⟨(1 + (wordLength ({χ} : Finset (PontryaginDual (normOneSubgroup G)))
        ⟨χ, Subgroup.subset_closure (by simp)⟩ : ℝ)) ^ N *
        expSchwartzSeminorm Set.univ p (scaledBumpEntire hT), ?_⟩
    rintro _ ⟨η, rfl⟩
    by_cases hη : η.1 = χ
    · have hsub : η = ⟨χ, Subgroup.subset_closure (by simp)⟩ := Subtype.ext hη
      rw [hsub]
      simp
    · simp only [hη, ↓reduceIte, map_zero, mul_zero]
      exact mul_nonneg (by positivity) (apply_nonneg _ _)

/-- Evaluation of the `χ`-Fourier coefficient of `modulatedEntireCharacterBump χ hT`. -/
@[simp]
theorem modulatedEntireCharacterBump_coeff_self_apply (χ : PontryaginDual (normOneSubgroup G))
    {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (modulatedEntireCharacterBump (G := G) χ hT).coeff χ u =
      (cutoffDiff 1 (u * (2 / T)) : ℂ) := by
  classical
  have h1 : (modulatedEntireCharacterBump (G := G) χ hT).coeff χ = scaledBumpEntire hT := by
    dsimp only [modulatedEntireCharacterBump]
    simp
  rw [h1, scaledBumpEntire_apply]

/-- Vanishing of off-diagonal Fourier coefficients of `modulatedEntireCharacterBump χ hT`. -/
theorem modulatedEntireCharacterBump_coeff_ne (χ : PontryaginDual (normOneSubgroup G)) {T : ℝ}
    (hT : 0 < T) {η : PontryaginDual (normOneSubgroup G)} (hη : η ≠ χ) :
    (modulatedEntireCharacterBump (G := G) χ hT).coeff η = 0 := by
  classical
  dsimp only [modulatedEntireCharacterBump]
  simp [hη]

/-- For any nonempty `S = γ :: S₀` with `1 < modReal γ` and any character `χ`, the tailored entire
bump `modulatedEntireCharacterBump χ (logMod_pos_of_one_lt hγ)` does not lie in `range P_S` inside
`ModulatedSchwartz G`. -/
theorem modulatedEntireToSchwartz_characterBump_notMem_range_iterDiffOp
    (χ : PontryaginDual (normOneSubgroup G)) {γ : G} (hγ : 1 < modReal γ) (S₀ : List G) :
    modulatedEntireToSchwartz
        (modulatedEntireCharacterBump (G := G) χ (logMod_pos_of_one_lt hγ)) ∉
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap := by
  rintro ⟨ψ, hψ⟩
  set T : ℝ := logMod γ
  have hT : 0 < T := logMod_pos_of_one_lt hγ
  let g : 𝓢(ℝ, ℂ) := (modulatedSchwartzIterDiffOp S₀ ψ).coeff χ
  let b : 𝓢(ℝ, ℂ) :=
    (modulatedEntireToSchwartz (modulatedEntireCharacterBump (G := G) χ hT)).coeff χ
  have hcoeff : twistedDiffOp T (χ (unitPart γ)) g = b := by
    have h1 := congrArg (fun f : ModulatedSchwartz G ↦ f.coeff χ) hψ
    simpa [g, b, T, modulatedSchwartzIterDiffOp_cons, modulatedSchwartzDiffOp_coeff] using h1
  have hzero : twistedPeriodize hT (χ (unitPart γ)) b 0 = 0 := by
    rw [← hcoeff]
    exact twistedPeriodize_twistedDiffOp hT (χ (unitPart γ)) g 0
  have hb_eval : ∀ u : ℝ, b u = (cutoffDiff 1 (u * (2 / T)) : ℂ) := fun u ↦ by
    change (modulatedEntireToSchwartz (modulatedEntireCharacterBump (G := G) χ hT)).coeff χ u = _
    rw [modulatedEntireToSchwartz_coeff, expSchwartzToSchwartz_apply,
      modulatedEntireCharacterBump_coeff_self_apply]
  have hone : twistedPeriodize hT (χ (unitPart γ)) b 0 = 1 := by
    rw [twistedPeriodize_def, tsum_eq_single (0 : ℤ)]
    · simp [hb_eval, cutoffDiff_def,
        Real.smoothTransition.one_of_one_le le_rfl, Real.smoothTransition.zero_of_nonpos le_rfl]
    · intro n hn
      have harg : (0 + (n : ℝ) * T) * (2 / T) = 2 * (n : ℝ) := by
        rw [zero_add]
        field_simp [hT.ne']
      change (χ (unitPart γ) : ℂ) ^ n * b (0 + (n : ℝ) * T) = 0
      rw [hb_eval, harg]
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · have hnle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        have hle : 2 * (n : ℝ) ≤ -1 := by linarith
        simp [cutoffDiff_eq_zero_of_le_neg zero_lt_one hle]
      · have hnge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
        have hge : 1 ≤ 2 * (n : ℝ) := by linarith
        simp [cutoffDiff_eq_zero_of_one_le zero_lt_one hge]
  exact one_ne_zero (hone.symm.trans hzero)

/-- For any nonempty `S = γ :: S₀` with `1 < modReal γ` and any character `χ`, the tailored entire
bump `modulatedEntireCharacterBump χ (logMod_pos_of_one_lt hγ)` does not lie in `range P_S`. -/
theorem modulatedEntireCharacterBump_notMem_range_iterDiffOp
    (χ : PontryaginDual (normOneSubgroup G)) {γ : G} (hγ : 1 < modReal γ) (S₀ : List G) :
    modulatedEntireCharacterBump (G := G) χ (logMod_pos_of_one_lt hγ) ∉
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ (γ :: S₀)).toLinearMap := by
  rintro ⟨ψ, hψ⟩
  apply modulatedEntireToSchwartz_characterBump_notMem_range_iterDiffOp χ hγ S₀
  refine ⟨modulatedEntireToSchwartz ψ, ?_⟩
  rw [← hψ, modulatedEntireToSchwartz_eq_expToSchwartz]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
    (DFunLike.congr_fun
      (modulatedExpToSchwartz_comp_iterDiffOp (G := G) Set.univ (Set.mem_univ 0) (γ :: S₀))
      ψ).symm

/-- For any modulated group `G` and any nonempty list `S` with `1 < modReal γ` for all `γ ∈ S`,
the quotient `S(G) / P_S S(G)` is nontrivial. -/
theorem nontrivial_modulatedSchwartzQuotient {S : List G} (hSne : S ≠ [])
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Nontrivial (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) := by
  obtain ⟨γ, S₀, rfl⟩ := List.exists_cons_of_ne_nil hSne
  have hγ : 1 < modReal γ := hS γ List.mem_cons_self
  refine ⟨⟨Submodule.Quotient.mk (modulatedEntireToSchwartz
    (modulatedEntireCharacterBump (G := G) 1 (logMod_pos_of_one_lt hγ))), 0, ?_⟩⟩
  rw [ne_eq, Submodule.Quotient.mk_eq_zero]
  exact modulatedEntireToSchwartz_characterBump_notMem_range_iterDiffOp 1 hγ S₀

/-- For any modulated group `G` and any nonempty list `S` with `1 < modReal γ` for all `γ ∈ S`,
the quotient `S_E(G) / P_S S_E(G)` is nontrivial. -/
theorem nontrivial_modulatedEntireQuotient {S : List G} (hSne : S ≠ [])
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Nontrivial (ModulatedEntireSchwartz G ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap) := by
  obtain ⟨γ, S₀, rfl⟩ := List.exists_cons_of_ne_nil hSne
  have hγ : 1 < modReal γ := hS γ List.mem_cons_self
  refine ⟨⟨Submodule.Quotient.mk
    (modulatedEntireCharacterBump (G := G) 1 (logMod_pos_of_one_lt hγ)), 0, ?_⟩⟩
  rw [ne_eq, Submodule.Quotient.mk_eq_zero]
  exact modulatedEntireCharacterBump_notMem_range_iterDiffOp 1 hγ S₀

/-- For any modulated group `G`, any `I : Set ℝ` containing `0`, and any nonempty list `S` with
`1 < modReal γ` for all `γ ∈ S`, the quotient `S_I(G) / P_S S_I(G)` is nontrivial. -/
theorem nontrivial_modulatedExpQuotient (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {S : List G} (hSne : S ≠ [])
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Nontrivial (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) := by
  have _ : Nontrivial (ModulatedEntireSchwartz G ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap) :=
    nontrivial_modulatedEntireQuotient hSne hS
  exact (modulatedEntireToExpQuotientMap_bijective I h0 S hS).1.nontrivial

/-- Every `G₁`-isotypic component of `S_I(G) / P_S S_I(G)` is nontrivial whenever `0 ∈ I` and
`S` is nonempty with `1 < modReal γ` (`γ ∈ S`). -/
theorem nontrivial_modulatedExpQuotient_isotypic (I : Set ℝ) (h0 : (0 : ℝ) ∈ I)
    (χ : PontryaginDual (normOneSubgroup G)) {S : List G} (hSne : S ≠ [])
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Nontrivial (LinearMap.range (modulatedExpQuotientIsotypicProj (G := G) I S χ).toLinearMap) := by
  classical
  obtain ⟨γ, S₀, rfl⟩ := List.exists_cons_of_ne_nil hSne
  have hγ : 1 < modReal γ := hS γ List.mem_cons_self
  let b := modulatedEntireCharacterBump (G := G) χ (logMod_pos_of_one_lt hγ)
  have hfix : modulatedExpIsotypicProj Set.univ χ b = b := by
    refine ModulatedExpSchwartz.ext <| funext fun η ↦ ?_
    by_cases hη : η = χ
    · subst hη; simp
    · simp [hη, b, modulatedEntireCharacterBump_coeff_ne χ _ hη]
  let qE : ModulatedEntireSchwartz G ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ (γ :: S₀)).toLinearMap :=
    Submodule.Quotient.mk b
  have hqE_ne : qE ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero]
    exact modulatedEntireCharacterBump_notMem_range_iterDiffOp χ hγ S₀
  let qI := modulatedEntireToExpQuotientMap I (γ :: S₀) qE
  have hqI_mem : qI ∈
      LinearMap.range (modulatedExpQuotientIsotypicProj (G := G) I (γ :: S₀) χ).toLinearMap := by
    refine ⟨qI, ?_⟩
    have hC := DFunLike.congr_fun
      (modulatedEntireToExpQuotientMap_comm_isotypicProj I (γ :: S₀) χ) qE
    have hEfix : modulatedExpQuotientIsotypicProj Set.univ (γ :: S₀) χ qE = qE := by
      change modulatedExpQuotientIsotypicProj Set.univ (γ :: S₀) χ (Submodule.Quotient.mk b) = _
      rw [modulatedExpQuotientIsotypicProj_mk, hfix]
    simpa [qI, hEfix] using hC
  refine ⟨⟨⟨qI, hqI_mem⟩, 0, fun h0_eq ↦ hqE_ne ?_⟩⟩
  have hqI0 : qI = 0 := congrArg Subtype.val h0_eq
  exact (modulatedEntireToExpQuotientMap_bijective I h0 (γ :: S₀) hS).1
    (by simpa [qI] using hqI0)

/-- Full statement packaging the canonical quotient linear topological isomorphisms, connected open
interval containment of symmetric compact subintervals, nontriviality, `G₁`-isotypic compatibility,
and injective Hardy–Sobolev embeddings for a Hausdorff second-countable locally compact modulated
abelian group `G`. -/
theorem modulatedExpQuotient_isomorphisms [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (I : Set ℝ) (hI_open : IsOpen I) (hI_conn : IsConnected I)
    (h0 : (0 : ℝ) ∈ I) {S : List G} (hSne : S ≠ []) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    T2Space (ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) ∧
      LocallyConvexSpace ℂ (ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) ∧
      Nontrivial (ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) ∧
      Nonempty ((ModulatedEntireSchwartz G ⧸
          LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap) ≃L[ℂ]
        (ModulatedExpSchwartz G I ⧸
          LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap)) ∧
      Nonempty ((ModulatedExpSchwartz G I ⧸
          LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) ≃L[ℂ]
        (ModulatedSchwartz G ⧸
          LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap)) ∧
      (∀ χ : PontryaginDual (normOneSubgroup G),
        Nonempty (((LinearMap.range
            (modulatedExpIsotypicProj (G := G) Set.univ χ).toLinearMap) ⧸
          ((LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap).comap
            (LinearMap.range
              (modulatedExpIsotypicProj (G := G) Set.univ χ).toLinearMap).subtype)) ≃L[ℂ]
          ((LinearMap.range (modulatedExpIsotypicProj (G := G) I χ).toLinearMap) ⧸
          ((LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap).comap
            (LinearMap.range
              (modulatedExpIsotypicProj (G := G) I χ).toLinearMap).subtype))) ∧
        Nonempty (((LinearMap.range (modulatedExpIsotypicProj (G := G) I χ).toLinearMap) ⧸
          ((LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap).comap
            (LinearMap.range
              (modulatedExpIsotypicProj (G := G) I χ).toLinearMap).subtype)) ≃L[ℂ]
          ((LinearMap.range (modulatedSchwartzIsotypicProj (G := G) χ).toLinearMap) ⧸
          ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap).comap
            (LinearMap.range
              (modulatedSchwartzIsotypicProj (G := G) χ).toLinearMap).subtype)))) ∧
      (∃ α : ℝ, 0 < α ∧ Set.Icc (-α) α ⊆ I ∧
        ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (s : ℝ),
          ∃ (hpos : α ∈ I) (hneg : -α ∈ I),
            Function.Injective (modulatedExpToHardySobolev (G := G) μ hpos hneg s)) := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hI_open 0 h0
  set α : ℝ := r / 2
  have hα_pos : 0 < α := half_pos hr_pos
  have hα_mem : α ∈ I := hr_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact half_lt_self hr_pos)
  have hneg_mem : -α ∈ I := hr_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hα_pos]
    exact half_lt_self hr_pos)
  have hIcc : Set.Icc (-α) α ⊆ I := hI_conn.Icc_subset hneg_mem hα_mem
  refine ⟨t2Space_modulatedExpQuotient I h0 S hS,
    locallyConvexSpace_modulatedExpQuotient I S,
    nontrivial_modulatedExpQuotient I h0 hSne hS,
    ⟨modulatedEntireToExpQuotientEquiv I hI_open h0 S hS⟩,
    ⟨modulatedExpToSchwartzQuotientEquiv I hI_open h0 S hS⟩,
    fun χ ↦ ⟨⟨modulatedEntireToExpIsotypicQuotientEquiv I hI_open h0 S hS χ⟩,
      ⟨modulatedExpToSchwartzIsotypicQuotientEquiv I hI_open h0 S hS χ⟩⟩,
    ⟨α, hα_pos, hIcc, fun μ _ s ↦
      ⟨hα_mem, hneg_mem, modulatedExpToHardySobolev_injective μ hα_mem hneg_mem s⟩⟩⟩

/-- Concrete non-vacuity on `Circle × ℝ≥0ˣ` with a nontrivial compact character `χ ≠ 1` and
repeated shift list `[γ, γ]`. -/
theorem circleProd_nontrivial_char_quotient (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) :
    ∃ (χ : PontryaginDual (normOneSubgroup (Circle × ℝ≥0ˣ))) (γ : Circle × ℝ≥0ˣ),
      1 < modReal γ ∧ χ ≠ 1 ∧
      Nontrivial (LinearMap.range
        (modulatedExpQuotientIsotypicProj (G := Circle × ℝ≥0ˣ) I [γ, γ] χ).toLinearMap) := by
  let χ : PontryaginDual (normOneSubgroup (Circle × ℝ≥0ˣ)) :=
    { toFun := fun k ↦ k.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val }
  have hχne : χ ≠ 1 := by
    intro h1
    let k : normOneSubgroup (Circle × ℝ≥0ˣ) :=
      ⟨((-1 : Circle), 1), mem_normOneSubgroup_iff.mpr rfl⟩
    have hk := congrArg (fun f : PontryaginDual (normOneSubgroup (Circle × ℝ≥0ˣ)) ↦ (f k : ℂ)) h1
    have hneg : ((-1 : Circle) : ℂ) = (-1 : ℂ) := rfl
    change ((-1 : Circle) : ℂ) = 1 at hk
    rw [hneg] at hk
    norm_num at hk
  let γ : Circle × ℝ≥0ˣ := sectionExp (Circle × ℝ≥0ˣ) 1
  have hγ : 1 < modReal γ := one_lt_modReal_sectionExp_one (Circle × ℝ≥0ˣ)
  have hS : ∀ δ ∈ ([γ, γ] : List (Circle × ℝ≥0ˣ)), 1 < modReal δ := by
    intro δ hδ
    rcases List.mem_cons.mp hδ with rfl | hδ'
    · exact hγ
    · rcases List.mem_singleton.mp hδ' with rfl
      exact hγ
  exact ⟨χ, γ, hγ, hχne,
    nontrivial_modulatedExpQuotient_isotypic I h0 χ (List.cons_ne_nil γ [γ]) hS⟩

/-- Concrete intended-domain instantiation on the idele class group `IdeleClassGroup (𝓞 K) K` of
any number field `K`: for any open symmetric interval `I = (-α, α)` (`0 < α`) and any nonempty
finite list `S` of idele classes with `1 < modReal γ`, the canonical quotient linear topological
isomorphisms `S_E(C_K)/P_S S_E(C_K) ≃L[ℂ] S_I(C_K)/P_S S_I(C_K) ≃L[ℂ] S(C_K)/P_S S(C_K)` act on
nontrivial Hausdorff locally convex spaces over `ℂ`. -/
theorem ideleClass_modulatedQuotient_isomorphisms (K : Type*) [Field K] [NumberField K]
    {α : ℝ} (hα : 0 < α) {S : List (IdeleClassGroup (𝓞 K) K)} (hSne : S ≠ [])
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    let I : Set ℝ := Set.Ioo (-α) α
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) ∧
      (0 : ℝ) ∈ I ∧ IsOpen I ∧ IsConnected I ∧
      Nontrivial (ModulatedExpSchwartz (IdeleClassGroup (𝓞 K) K) I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := IdeleClassGroup (𝓞 K) K) I S).toLinearMap) ∧
      Nonempty ((ModulatedEntireSchwartz (IdeleClassGroup (𝓞 K) K) ⧸
          LinearMap.range
            (modulatedExpIterDiffOp (G := IdeleClassGroup (𝓞 K) K) Set.univ S).toLinearMap) ≃L[ℂ]
        (ModulatedExpSchwartz (IdeleClassGroup (𝓞 K) K) I ⧸
          LinearMap.range
            (modulatedExpIterDiffOp (G := IdeleClassGroup (𝓞 K) K) I S).toLinearMap)) ∧
      Nonempty ((ModulatedExpSchwartz (IdeleClassGroup (𝓞 K) K) I ⧸
          LinearMap.range
            (modulatedExpIterDiffOp (G := IdeleClassGroup (𝓞 K) K) I S).toLinearMap) ≃L[ℂ]
        (ModulatedSchwartz (IdeleClassGroup (𝓞 K) K) ⧸
          LinearMap.range
            (modulatedSchwartzIterDiffOp (G := IdeleClassGroup (𝓞 K) K) S).toLinearMap)) := by
  have _ : SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
    secondCountableTopology_ideleClassGroup K
  have h0 : (0 : ℝ) ∈ Set.Ioo (-α) α := ⟨by linarith, hα⟩
  refine ⟨secondCountableTopology_ideleClassGroup K, h0, isOpen_Ioo,
    ⟨⟨0, h0⟩, isPreconnected_Ioo⟩,
    nontrivial_modulatedExpQuotient (Set.Ioo (-α) α) h0 hSne hS,
    ⟨modulatedEntireToExpQuotientEquiv (Set.Ioo (-α) α) isOpen_Ioo h0 S hS⟩,
    ⟨modulatedExpToSchwartzQuotientEquiv (Set.Ioo (-α) α) isOpen_Ioo h0 S hS⟩⟩

/-- Concrete continuous injective Hardy–Sobolev embedding on the idele class group
`IdeleClassGroup (𝓞 K) K` of any number field `K` (endowed with its canonical Borel Haar measure
`modulatedHaar (IdeleClassGroup (𝓞 K) K)`). -/
theorem ideleClass_hardySobolev_injective (K : Type*) [Field K] [NumberField K]
    {α β : ℝ} (hβ : |β| < α) (s : ℝ) :
    let _ : MeasurableSpace (IdeleClassGroup (𝓞 K) K) := borel _
    let _ : BorelSpace (IdeleClassGroup (𝓞 K) K) := ⟨rfl⟩
    let _ : SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
      secondCountableTopology_ideleClassGroup K
    let μ := PaperLib.SchwartzBruhat.modulatedHaar
      (toSchwartzModulatedGroup (IdeleClassGroup (𝓞 K) K)) ModulatedGroup.sectionHom
    let _ : μ.IsHaarMeasure :=
      PaperLib.SchwartzBruhat.isHaarMeasure_modulatedHaar _ _ ModulatedGroup.modulus_sectionHom
    ∃ (hpos : β ∈ Set.Ioo (-α) α) (hneg : -β ∈ Set.Ioo (-α) α),
      Function.Injective (modulatedExpToHardySobolev (G := IdeleClassGroup (𝓞 K) K)
        μ hpos hneg s) := by
  let _ : MeasurableSpace (IdeleClassGroup (𝓞 K) K) := borel _
  let _ : BorelSpace (IdeleClassGroup (𝓞 K) K) := ⟨rfl⟩
  let _ : SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
    secondCountableTopology_ideleClassGroup K
  let μ := PaperLib.SchwartzBruhat.modulatedHaar
    (toSchwartzModulatedGroup (IdeleClassGroup (𝓞 K) K)) ModulatedGroup.sectionHom
  let _ : μ.IsHaarMeasure :=
    PaperLib.SchwartzBruhat.isHaarMeasure_modulatedHaar _ _ ModulatedGroup.modulus_sectionHom
  have hpos : β ∈ Set.Ioo (-α) α := abs_lt.mp hβ
  have hneg : -β ∈ Set.Ioo (-α) α := abs_lt.mp (by rwa [abs_neg])
  exact ⟨hpos, hneg, modulatedExpToHardySobolev_injective μ hpos hneg s⟩

end NonVacuity

end PaperLib.ModulatedBruhat
