/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Shelling.BergmanShelling

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Flat-Interval Shelling Transport and Upper Bergman Complex Homotopy Type

Transfers the EL-shelling and sphere-bouquet homotopy theory of `Matroid.bergmanComplex` and
`Matroid.coneBergmanComplex` across contraction order isomorphisms to upper flat intervals
`Set.Ioo F ⊤` and `Set.Ico F ⊤`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Open upper intervals `Set.Ioo F ⊤` (`M.rk F + 2 ≤ M.rank`)**:
   `PaperLib.Matroid.flatUpperIooShellingOrder` transfers `(M ／ (F : Set α)).bergmanShellingOrder`
   along `Flat.contractProperOrderIsoIoo F`, establishing shellability of dimension
   `M.rank - M.rk F - 2`, the spanning-facet count `T_{M / F}(1, 0)`, homology facets, and
   sphere-bouquet homotopy equivalence.
2. **Half-open upper intervals `Set.Ico F ⊤` (`M.rk F + 1 ≤ M.rank`)**:
   `PaperLib.Matroid.flatUpperIcoShellingOrder` transfers
   `(M ／ (F : Set α)).coneBergmanShellingOrder` along `Flat.contractLtTopOrderIsoIco F`,
   establishing shellability with zero spanning facets, collapsibility, and contractibility.

## Main definitions

* `PaperLib.Matroid.flatUpperIooShellingOrder`: transferred shelling order on
  `orderComplex (Set.Ioo F ⊤)`.
* `PaperLib.Matroid.flatUpperIcoShellingOrder`: transferred shelling order on
  `orderComplex (Set.Ico F ⊤)`.

## Main results

* `PaperLib.Matroid.mem_flatUpperIooShellingOrder_iff`,
  `PaperLib.Matroid.ofFacets_flatUpperIooShellingOrder`,
  `PaperLib.Matroid.isShellingOrder_flatUpperIooShellingOrder`,
  `PaperLib.Matroid.isShellable_orderComplex_Ioo_top`: shellability of
  `orderComplex (Set.Ioo F ⊤)`.
* `PaperLib.Matroid.natCard_spanningFacets_flatUpperIooShellingOrder`,
  `PaperLib.Matroid.isHomologyFacets_orderComplex_Ioo_top`,
  `PaperLib.Matroid.nonempty_homotopyEquiv_orderComplex_Ioo_top_sphereBouquet`: spanning-facet
  count `T_{M / F}(1, 0)`, homology facets, and sphere-bouquet homotopy equivalence for
  `orderComplex (Set.Ioo F ⊤)`.
* `PaperLib.Matroid.mem_flatUpperIcoShellingOrder_iff`,
  `PaperLib.Matroid.ofFacets_flatUpperIcoShellingOrder`,
  `PaperLib.Matroid.isShellingOrder_flatUpperIcoShellingOrder`,
  `PaperLib.Matroid.isShellable_orderComplex_Ico_top`,
  `PaperLib.Matroid.contractibleSpace_orderComplex_Ico_top`: shellability with zero spanning
  facets, collapsibility, and contractibility of `orderComplex (Set.Ico F ⊤)`.

## References

* Anders Björner, *Shellable and Cohen–Macaulay Partially Ordered Sets*, Trans. Amer. Math. Soc.
  **260** (1980), 159–183, `doi:10.1090/s0002-9947-1980-0570784-2`.
* Anders Björner, *Homology and Shellability of Matroids and Geometric Lattices*, in *Matroid
  Applications*, Encyclopedia Math. Appl. **40**, Cambridge University Press (1992), 226–283,
  `doi:10.1017/cbo9780511662041.008`.
* J. Scott Provan and Louis J. Billera, *Decompositions of Simplicial Complexes Related to Diameters
  of Convex Polyhedra*, Math. Oper. Res. **5** (1980), 576–594, `doi:10.1287/moor.5.4.576`.
* Dmitry Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics
  **21**, Springer (2007), `doi:10.1007/978-3-540-71962-5`.
* James Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011),
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
* Richard P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics
  **41**, Birkhäuser (1996), `doi:10.1007/b139094`.

## Tags

matroid, flat lattice, Bergman complex, shellability, EL-labeling, homotopy type
-/

public section

open Set
open scoped ContinuousMap
open TauCeti.AbstractSimplicialComplex
open Matroid

namespace PaperLib.Matroid

/-! ### 1. Flat-Interval Transport to `Set.Ioo F ⊤` and `Set.Ico F ⊤` -/

section IntervalTransport

private lemma ofFacets_image {ι κ : Type*} [DecidableEq κ] {m : ℕ}
    (F : Fin m → Finset ι) (f : ι → κ) :
    PreAbstractSimplicialComplex.ofFacets (fun j ↦ (F j).image f) =
      (PreAbstractSimplicialComplex.ofFacets F).map f := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_ofFacets_iff, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨hτne, j, hτj⟩
    let σ : Finset ι := (F j).filter fun x ↦ f x ∈ τ
    have himg : σ.image f = τ := by
      ext y; simp only [σ, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hy⟩, heq⟩ ↦ heq ▸ hy, fun hy ↦ by
        obtain ⟨x, hxFj, rfl⟩ := Finset.mem_image.mp (hτj hy); exact ⟨x, ⟨hxFj, hy⟩, rfl⟩⟩
    obtain ⟨y, hy⟩ := hτne; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
    exact ⟨σ, PreAbstractSimplicialComplex.mem_ofFacets_iff.mpr
      ⟨⟨x, hx⟩, j, Finset.filter_subset _ _⟩, himg⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hσne, j, hσj⟩ := PreAbstractSimplicialComplex.mem_ofFacets_iff.mp hσ
    exact ⟨hσne.image f, j, Finset.image_subset_image hσj⟩

private lemma restrictionSet_image_of_injective {ι κ : Type*} [DecidableEq κ] {m : ℕ}
    (F : Fin m → Finset ι) {f : ι → κ} (hf : Function.Injective f) (j : Fin m) :
    PreAbstractSimplicialComplex.restrictionSet (fun k ↦ (F k).image f) j =
      (PreAbstractSimplicialComplex.restrictionSet F j).image f := by
  classical
  ext y
  simp only [PreAbstractSimplicialComplex.mem_restrictionSet_iff, Finset.mem_image,
    Finset.coe_image]
  constructor
  · rintro ⟨⟨x, hxFj, rfl⟩, i, hij, hsub⟩
    refine ⟨x, ⟨hxFj, i, hij, fun z hz ↦ ?_⟩, rfl⟩
    have hmem : f z ∈ (f '' (F j : Set ι)) \ {f x} := ⟨⟨z, hz.1, rfl⟩, fun hEq ↦ hz.2 (hf hEq)⟩
    obtain ⟨w, hw, hwEq⟩ := hsub hmem; exact hf hwEq ▸ hw
  · rintro ⟨x, ⟨hxFj, i, hij, hsub⟩, rfl⟩
    refine ⟨⟨x, hxFj, rfl⟩, i, hij, fun z hz ↦ ?_⟩
    obtain ⟨⟨w, hwFj, rfl⟩, hne⟩ := hz
    exact ⟨w, hsub ⟨hwFj, fun hEq ↦ hne (congrArg f hEq)⟩, rfl⟩

variable {α : Type*} [LinearOrder α]

/-- Transferred shelling order on `orderComplex (Set.Ioo F ⊤)` from `(M ／ F).bergmanShellingOrder`.
-/
@[expose] noncomputable def flatUpperIooShellingOrder (M : Matroid α) [M.Finite] (F : M.Flat) :
    Fin (bergmanShellingCard (M ／ (F : Set α))) → Finset (Set.Ioo F ⊤) := by
  classical
  exact fun j ↦ ((M ／ (F : Set α)).bergmanShellingOrder j).image (Flat.contractProperOrderIsoIoo F)

private lemma flatUpperIooShellingOrder_eq (M : Matroid α) [M.Finite] (F : M.Flat)
    [DecidableEq (Set.Ioo F ⊤)] :
    flatUpperIooShellingOrder M F = fun j ↦
      ((M ／ (F : Set α)).bergmanShellingOrder j).image (Flat.contractProperOrderIsoIoo F) := by
  ext j x; simp only [flatUpperIooShellingOrder, Finset.mem_image]

/-- Membership characterization for `PaperLib.Matroid.flatUpperIooShellingOrder`. -/
@[simp] theorem mem_flatUpperIooShellingOrder_iff (M : Matroid α) [M.Finite] (F : M.Flat)
    (j : Fin (bergmanShellingCard (M ／ (F : Set α)))) (x : Set.Ioo F ⊤) :
    x ∈ flatUpperIooShellingOrder M F j ↔
      (Flat.contractProperOrderIsoIoo F).symm x ∈ (M ／ (F : Set α)).bergmanShellingOrder j := by
  classical
  rw [flatUpperIooShellingOrder_eq, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
    fun hx ↦ ⟨_, hx, (Flat.contractProperOrderIsoIoo F).apply_symm_apply x⟩⟩

/-- `flatUpperIooShellingOrder M F` generates `orderComplex (Set.Ioo F ⊤)`. -/
theorem ofFacets_flatUpperIooShellingOrder (M : Matroid α) [M.Finite] (F : M.Flat) :
    PreAbstractSimplicialComplex.ofFacets (flatUpperIooShellingOrder M F) =
      (orderComplex (Set.Ioo F ⊤)).toPreAbstractSimplicialComplex := by
  classical
  rw [flatUpperIooShellingOrder_eq, ofFacets_image,
    ofFacets_bergmanShellingOrder (M ／ (F : Set α)), bergmanComplex_def]
  exact Order.OrderIso.map_orderComplex (Flat.contractProperOrderIsoIoo F)

/-- For `M.rk F + 2 ≤ M.rank`, `flatUpperIooShellingOrder M F` is a shelling order of
`orderComplex (Set.Ioo F ⊤)` of dimension `M.rank - M.rk F - 2`. -/
theorem isShellingOrder_flatUpperIooShellingOrder (M : Matroid α) [M.Finite] (F : M.Flat)
    (hF : M.rk (F : Set α) + 2 ≤ M.rank) :
    PreAbstractSimplicialComplex.IsShellingOrder (M.rank - M.rk (F : Set α) - 2)
      (flatUpperIooShellingOrder M F) := by
  classical
  have hNrank : (M ／ (F : Set α)).rank = M.rank - M.rk (F : Set α) := Flat.contract_rank F
  rw [flatUpperIooShellingOrder_eq, ← hNrank]
  exact (isShellingOrder_bergmanShellingOrder (M ／ (F : Set α)) (by omega)).image
    (Flat.contractProperOrderIsoIoo F).injective

/-- For `M.rk F + 2 ≤ M.rank`, `orderComplex (Set.Ioo F ⊤)` is shellable of dimension
`M.rank - M.rk F - 2`. -/
theorem isShellable_orderComplex_Ioo_top (M : Matroid α) [M.Finite] (F : M.Flat)
    (hF : M.rk (F : Set α) + 2 ≤ M.rank) :
    (orderComplex (Set.Ioo F ⊤)).IsShellable (M.rank - M.rk (F : Set α) - 2) := by
  have hNrank : (M ／ (F : Set α)).rank = M.rank - M.rk (F : Set α) := Flat.contract_rank F
  rw [← hNrank, ← (Order.OrderIso.isShellable_orderComplex_iff (Flat.contractProperOrderIsoIoo F))]
  exact isShellable_bergmanComplex (M ／ (F : Set α)) (by omega)

/-- The spanning facets of `flatUpperIooShellingOrder M F` are counted by `T_{M / F}(1, 0)`. -/
theorem natCard_spanningFacets_flatUpperIooShellingOrder (M : Matroid α) [M.Finite] (F : M.Flat)
    (hF : M.rk (F : Set α) + 2 ≤ M.rank) :
    (Nat.card {j |
        PreAbstractSimplicialComplex.restrictionSet (flatUpperIooShellingOrder M F) j =
          flatUpperIooShellingOrder M F j} : ℤ) =
      MvPolynomial.eval ![1, 0] (M ／ (F : Set α)).tuttePoly := by
  classical
  let instLoopless : (M ／ (F : Set α)).Loopless := Flat.contract_loopless F
  have hNrank : (M ／ (F : Set α)).rank = M.rank - M.rk (F : Set α) := Flat.contract_rank F
  have hset : {j | PreAbstractSimplicialComplex.restrictionSet (flatUpperIooShellingOrder M F) j =
        flatUpperIooShellingOrder M F j} =
      {j | PreAbstractSimplicialComplex.restrictionSet (M ／ (F : Set α)).bergmanShellingOrder j =
        (M ／ (F : Set α)).bergmanShellingOrder j} := by
    ext j; simp only [Set.mem_ofPred_eq, flatUpperIooShellingOrder_eq]
    rw [restrictionSet_image_of_injective _ (Flat.contractProperOrderIsoIoo F).injective]
    exact (Finset.image_injective (Flat.contractProperOrderIsoIoo F).injective).eq_iff
  rw [hset]
  exact natCard_spanningFacets_bergmanShellingOrder_of_loopless (M ／ (F : Set α)) (by omega)

/-- The spanning facets of `flatUpperIooShellingOrder M F` form a homology facet family of
`orderComplex (Set.Ioo F ⊤)` whenever `M.rk F + 2 ≤ M.rank`. -/
theorem isHomologyFacets_orderComplex_Ioo_top (M : Matroid α) [M.Finite] (F : M.Flat)
    (hF : M.rk (F : Set α) + 2 ≤ M.rank) :
    (orderComplex (Set.Ioo F ⊤)).IsHomologyFacets
      {σ : Finset (Set.Ioo F ⊤) | ∃ j,
        PreAbstractSimplicialComplex.restrictionSet (flatUpperIooShellingOrder M F) j =
          flatUpperIooShellingOrder M F j ∧ flatUpperIooShellingOrder M F j = σ} := by
  classical
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isHomologyFacets,
    ← ofFacets_flatUpperIooShellingOrder M F]
  exact (isShellingOrder_flatUpperIooShellingOrder M F hF).isHomologyFacets_ofFacets
    (bergmanShellingCard_pos (M ／ (F : Set α)))

/-- For `M.rk F + 2 ≤ M.rank`, `Realization (orderComplex (Set.Ioo F ⊤))` is homotopy equivalent
to a bouquet of `T_{M / F}(1, 0)` spheres of dimension `M.rank - M.rk F - 2`. -/
theorem nonempty_homotopyEquiv_orderComplex_Ioo_top_sphereBouquet (M : Matroid α) [M.Finite]
    (F : M.Flat) (hF : M.rk (F : Set α) + 2 ≤ M.rank) :
    Nonempty (AbstractSimplicialComplex.Realization (orderComplex (Set.Ioo F ⊤)) ≃ₕ
      TopCat.sphereBouquet (MvPolynomial.eval ![1, 0] (M ／ (F : Set α)).tuttePoly).toNat
        (M.rank - M.rk (F : Set α) - 2)) :=
  nonempty_homotopyEquiv_sphereBouquet_of_shelling (bergmanShellingCard_pos (M ／ (F : Set α)))
    (isShellingOrder_flatUpperIooShellingOrder M F hF) (ofFacets_flatUpperIooShellingOrder M F)
    (eval_one_zero_tuttePoly_nonneg (M ／ (F : Set α)))
    (natCard_spanningFacets_flatUpperIooShellingOrder M F hF)

/-- Transferred shelling order on `orderComplex (Set.Ico F ⊤)` from
`(M ／ F).coneBergmanShellingOrder`. -/
@[expose] noncomputable def flatUpperIcoShellingOrder (M : Matroid α) [M.Finite] (F : M.Flat) :
    Fin (coneBergmanShellingCard (M ／ (F : Set α))) → Finset (Set.Ico F ⊤) := by
  classical
  exact fun j ↦ ((M ／ (F : Set α)).coneBergmanShellingOrder j).image
    (Flat.contractLtTopOrderIsoIco F)

private lemma flatUpperIcoShellingOrder_eq (M : Matroid α) [M.Finite] (F : M.Flat)
    [DecidableEq (Set.Ico F ⊤)] :
    flatUpperIcoShellingOrder M F = fun j ↦
      ((M ／ (F : Set α)).coneBergmanShellingOrder j).image (Flat.contractLtTopOrderIsoIco F) := by
  ext j x; simp only [flatUpperIcoShellingOrder, Finset.mem_image]

/-- Membership characterization for `PaperLib.Matroid.flatUpperIcoShellingOrder`. -/
@[simp] theorem mem_flatUpperIcoShellingOrder_iff (M : Matroid α) [M.Finite] (F : M.Flat)
    (j : Fin (coneBergmanShellingCard (M ／ (F : Set α)))) (x : Set.Ico F ⊤) :
    x ∈ flatUpperIcoShellingOrder M F j ↔
      (Flat.contractLtTopOrderIsoIco F).symm x ∈
        (M ／ (F : Set α)).coneBergmanShellingOrder j := by
  classical
  rw [flatUpperIcoShellingOrder_eq, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
    fun hx ↦ ⟨_, hx, (Flat.contractLtTopOrderIsoIco F).apply_symm_apply x⟩⟩

/-- `flatUpperIcoShellingOrder M F` generates `orderComplex (Set.Ico F ⊤)`. -/
theorem ofFacets_flatUpperIcoShellingOrder (M : Matroid α) [M.Finite] (F : M.Flat) :
    PreAbstractSimplicialComplex.ofFacets (flatUpperIcoShellingOrder M F) =
      (orderComplex (Set.Ico F ⊤)).toPreAbstractSimplicialComplex := by
  classical
  rw [flatUpperIcoShellingOrder_eq, ofFacets_image,
    ofFacets_coneBergmanShellingOrder (M ／ (F : Set α)), coneBergmanComplex_def]
  exact Order.OrderIso.map_orderComplex (Flat.contractLtTopOrderIsoIco F)

/-- For `M.rk F + 1 ≤ M.rank`, `flatUpperIcoShellingOrder M F` is a shelling order of
`orderComplex (Set.Ico F ⊤)` of dimension `M.rank - M.rk F - 1` with zero spanning facets. -/
theorem isShellingOrder_flatUpperIcoShellingOrder (M : Matroid α) [M.Finite] (F : M.Flat)
    (hF : M.rk (F : Set α) + 1 ≤ M.rank) :
    PreAbstractSimplicialComplex.IsShellingOrder (M.rank - M.rk (F : Set α) - 1)
      (flatUpperIcoShellingOrder M F) ∧
    ∀ j, PreAbstractSimplicialComplex.restrictionSet (flatUpperIcoShellingOrder M F) j ≠
      flatUpperIcoShellingOrder M F j := by
  classical
  have hNrank : (M ／ (F : Set α)).rank = M.rank - M.rk (F : Set α) := Flat.contract_rank F
  rw [flatUpperIcoShellingOrder_eq, ← hNrank]
  refine ⟨(isShellingOrder_coneBergmanShellingOrder (M ／ (F : Set α)) (by omega)).image
      (Flat.contractLtTopOrderIsoIco F).injective, fun j hEqR ↦ ?_⟩
  rw [restrictionSet_image_of_injective _ (Flat.contractLtTopOrderIsoIco F).injective] at hEqR
  exact restrictionSet_coneBergmanShellingOrder_ne (M ／ (F : Set α)) (by omega) j
    (Finset.image_injective (Flat.contractLtTopOrderIsoIco F).injective hEqR)

/-- For `M.rk F + 1 ≤ M.rank`, `orderComplex (Set.Ico F ⊤)` is shellable of dimension
`M.rank - M.rk F - 1`. -/
theorem isShellable_orderComplex_Ico_top (M : Matroid α) [M.Finite] (F : M.Flat)
    (hF : M.rk (F : Set α) + 1 ≤ M.rank) :
    (orderComplex (Set.Ico F ⊤)).IsShellable (M.rank - M.rk (F : Set α) - 1) :=
  AbstractSimplicialComplex.isShellable_iff.mpr
    ⟨_, flatUpperIcoShellingOrder M F, (isShellingOrder_flatUpperIcoShellingOrder M F hF).1,
      (ofFacets_flatUpperIcoShellingOrder M F).symm⟩

/-- For `M.rk F + 1 ≤ M.rank`, `orderComplex (Set.Ico F ⊤)` has empty homology facet family and
is collapsible and contractible. -/
theorem contractibleSpace_orderComplex_Ico_top (M : Matroid α) [M.Finite] (F : M.Flat)
    (hF : M.rk (F : Set α) + 1 ≤ M.rank) :
    (orderComplex (Set.Ico F ⊤)).IsHomologyFacets ∅ ∧
    PreAbstractSimplicialComplex.Collapsible
      (orderComplex (Set.Ico F ⊤)).toPreAbstractSimplicialComplex ∧
    ContractibleSpace (AbstractSimplicialComplex.Realization (orderComplex (Set.Ico F ⊤))) := by
  classical
  obtain ⟨hsh, hno⟩ := isShellingOrder_flatUpperIcoShellingOrder M F hF
  have hB : {σ : Finset (Set.Ico F ⊤) |
      ∃ j, PreAbstractSimplicialComplex.restrictionSet (flatUpperIcoShellingOrder M F) j =
        flatUpperIcoShellingOrder M F j ∧ flatUpperIcoShellingOrder M F j = σ} = ∅ := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, _⟩; exact hno j hj
  have hhom : (orderComplex (Set.Ico F ⊤)).IsHomologyFacets ∅ := by
    rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isHomologyFacets,
      ← ofFacets_flatUpperIcoShellingOrder M F, ← hB]
    exact hsh.isHomologyFacets_ofFacets (bergmanShellingCard_pos (M ／ (F : Set α)))
  have hcoll : PreAbstractSimplicialComplex.Collapsible
      (orderComplex (Set.Ico F ⊤)).toPreAbstractSimplicialComplex := by
    rw [← ofFacets_flatUpperIcoShellingOrder M F]
    exact hsh.collapsible_ofFacets (bergmanShellingCard_pos (M ／ (F : Set α))) hno
  exact ⟨hhom, hcoll, hcoll.contractibleSpace_realization⟩

end IntervalTransport

/-! ### 2. Concrete Witnesses (`Fin 3` and `Fin 4`) -/

section Witnesses

private lemma unif_two_three_singleton_isFlat (x : Fin 3) :
    (unif 2 3).IsFlat ({x} : Set (Fin 3)) := by
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm (fun y hy ↦ ?_) ((unif 2 3).subset_closure _ (subset_univ _))
  by_contra hyx
  have hind : (unif 2 3).Indep ({x} : Set (Fin 3)) := by simp [unif_indep_iff]
  exact ((hind.notMem_closure_iff_of_notMem hyx (mem_univ y)).mpr (by
    rw [unif_indep_iff]; exact (encard_insert_le _ _).trans (by norm_num))) hy

private noncomputable def unif_two_three_chain_of_singleton (x : Fin 3) :
    MaxFlatChain (unif 2 3) := by
  have hr : (unif 2 3).rank = 2 := by simp [unif_rank_eq]
  let Fx : (unif 2 3).Flat := ⟨{x}, unif_two_three_singleton_isFlat x⟩
  have hbot : (⊥ : (unif 2 3).Flat) ⋖ Fx := by
    refine Flat.covBy_iff_exists.mpr ⟨x, ⟨mem_singleton x, ?_⟩, ?_⟩
    · rw [Flat.coe_bot, ← isLoop_iff, ← singleton_not_indep (mem_univ x), not_not, unif_indep_iff]
      simp
    · rw [Flat.coe_bot, loops, closure_insert_closure_eq_closure_insert, insert_empty_eq]
      exact Fx.closure_coe
  have htop : Fx ⋖ (⊤ : (unif 2 3).Flat) := by
    obtain ⟨y, hy⟩ : ∃ y : Fin 3, y ≠ x := by
      fin_cases x <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    refine Flat.covBy_iff_exists.mpr ⟨y, ⟨mem_univ y, hy⟩, ?_⟩
    rw [Flat.coe_top, unif_ground]
    refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
    by_cases hz : z ∈ insert y ({x} : Set (Fin 3))
    · exact (unif 2 3).mem_closure_of_mem' hz (mem_univ z)
    · have hind : (unif 2 3).Indep (insert y ({x} : Set (Fin 3))) := by
        rw [unif_indep_iff, encard_pair hy]; norm_num
      have hdep : (unif 2 3).Dep (insert z (insert y ({x} : Set (Fin 3)))) := by
        rw [dep_iff, unif_indep_iff, unif_ground]
        refine ⟨fun hle ↦ ?_, subset_univ _⟩
        rw [encard_insert_of_notMem hz, encard_pair hy] at hle; norm_num at hle
      exact (hind.mem_closure_iff_of_notMem hz).mpr hdep
  let f : Fin ((unif 2 3).rank + 1) → (unif 2 3).Flat :=
    fun k ↦ if k.1 = 0 then ⊥ else if k.1 = 1 then Fx else ⊤
  refine ⟨f, by simp [f], by simp [f, hr], fun i ↦ ?_⟩
  rcases (by have := i.isLt; omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
  · have hcs : f i.castSucc = ⊥ := ite_eq_left h0
    have hs : f i.succ = Fx := (ite_eq_right (by simp [h0])).trans (ite_eq_left (by simp [h0]))
    rwa [hcs, hs]
  · have hcs : f i.castSucc = Fx := (ite_eq_right (by simp [h1])).trans (ite_eq_left h1)
    have hs : f i.succ = ⊤ := (ite_eq_right (by simp [h1])).trans (ite_eq_right (by simp [h1]))
    rwa [hcs, hs]

private lemma unif_two_three_chain_labels_of_ne_zero {x : Fin 3} (hx0 : x ≠ 0) :
    let c := unif_two_three_chain_of_singleton x
    chainLabels c ⟨0, by simp [unif_rank_eq]⟩ = x ∧
      chainLabels c ⟨1, by simp [unif_rank_eq]⟩ = 0 ∧
      StrictAnti (chainLabels c) ∧
      Set.range (chainLabels c) = ({0, x} : Set (Fin 3)) := by
  have hr : (unif 2 3).rank = 2 := by simp [unif_rank_eq]
  have hloopless : (unif 2 3).Loopless :=
    loopless_iff_forall_not_isLoop.mpr fun z hzE hz ↦
      (singleton_not_indep hzE).mpr hz (by simp [unif_indep_iff])
  have hbot_eq : ((⊥ : (unif 2 3).Flat) : Set (Fin 3)) = ∅ := by
    rw [Flat.coe_bot, (unif 2 3).loopless_iff.mp hloopless]
  let c := unif_two_three_chain_of_singleton x
  have hc1 : (c ⟨1, by omega⟩ : Set (Fin 3)) = {x} := by
    simp [c, unif_two_three_chain_of_singleton]
  have hl0 : chainLabels c ⟨0, by omega⟩ = x := by
    refine flatEdgeLabel_eq_of_isLeast _ ⟨?_, fun y hy ↦ ?_⟩
    · change x ∈ (c ⟨1, by omega⟩ : Set (Fin 3)) \ (c 0 : Set (Fin 3))
      rw [c.apply_zero, hbot_eq, hc1]; simp
    · change y ∈ (c ⟨1, by omega⟩ : Set (Fin 3)) \ (c 0 : Set (Fin 3)) at hy
      rw [hc1] at hy; exact (mem_singleton_iff.mp hy.1).ge
  have hl1 : chainLabels c ⟨1, by omega⟩ = 0 := by
    refine flatEdgeLabel_eq_of_isLeast _ ⟨?_, fun y _ ↦ Fin.zero_le y⟩
    change (0 : Fin 3) ∈ (c ⟨2, by omega⟩ : Set (Fin 3)) \ (c ⟨1, by omega⟩ : Set (Fin 3))
    have hlast : (⟨2, by omega⟩ : Fin ((unif 2 3).rank + 1)) = Fin.last _ := Fin.ext (by simp [hr])
    rw [hlast, c.apply_last, Flat.coe_top, unif_ground, hc1]
    exact ⟨mem_univ 0, fun h ↦ hx0 (mem_singleton_iff.mp h).symm⟩
  have hanti : StrictAnti (chainLabels c) := fun a b hab ↦ by
    have ha : a.1 = 0 := by have := a.isLt; have := b.isLt; have := Fin.lt_def.mp hab; omega
    have hb : b.1 = 1 := by have := b.isLt; have := Fin.lt_def.mp hab; omega
    rw [show a = ⟨0, by omega⟩ from Fin.ext ha, show b = ⟨1, by omega⟩ from Fin.ext hb, hl0, hl1]
    exact Fin.pos_iff_ne_zero.mpr hx0
  have hrange : Set.range (chainLabels c) = ({0, x} : Set (Fin 3)) := by
    ext y; simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, fun hy ↦ hy.elim (fun h ↦ ⟨⟨1, by omega⟩, h ▸ hl1⟩)
      (fun h ↦ ⟨⟨0, by omega⟩, h ▸ hl0⟩)⟩
    rintro ⟨i, rfl⟩
    rcases (by have := i.isLt; omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hl0]; exact Or.inr rfl
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, hl1]; exact Or.inl rfl
  exact ⟨hl0, hl1, hanti, hrange⟩

/-- **Concrete Bergman shelling witness (`Fin 3`)**: on `unif 2 3`, `bergmanComplex` is shellable
of dimension `0`, has `2` spanning homology facets (the strictly antitone maximal chains through
`{1}` and `{2}`, matching zero-external-activity bases `{0, 1}` and `{0, 2}`), and is homotopy
equivalent to `TopCat.sphereBouquet 2 0`. -/
private theorem unif_two_three_bergmanShelling_witness :
    (unif 2 3).bergmanComplex.IsShellable 0 ∧
      Nat.card {j : Fin (bergmanShellingCard (unif 2 3)) |
        PreAbstractSimplicialComplex.restrictionSet (unif 2 3).bergmanShellingOrder j =
          (unif 2 3).bergmanShellingOrder j} = 2 ∧
      (∃ c₁ c₂ : MaxFlatChain (unif 2 3), c₁ ≠ c₂ ∧
        StrictAnti (chainLabels c₁) ∧ StrictAnti (chainLabels c₂) ∧
        Set.range (chainLabels c₁) = ({0, 1} : Set (Fin 3)) ∧
        Set.range (chainLabels c₂) = ({0, 2} : Set (Fin 3)) ∧
        (c₁ ⟨1, by simp [unif_rank_eq]⟩ : Set (Fin 3)) = {1} ∧
        (c₂ ⟨1, by simp [unif_rank_eq]⟩ : Set (Fin 3)) = {2}) ∧
      (unif 2 3).bergmanComplex.IsHomologyFacets
        {σ | ∃ j, PreAbstractSimplicialComplex.restrictionSet (unif 2 3).bergmanShellingOrder j =
          (unif 2 3).bergmanShellingOrder j ∧ (unif 2 3).bergmanShellingOrder j = σ} ∧
      Nonempty (AbstractSimplicialComplex.Realization (unif 2 3).bergmanComplex ≃ₕ
        TopCat.sphereBouquet 2 0) := by
  have hr : (unif 2 3).rank = 2 := by simp [unif_rank_eq]
  let instLoopless : (unif 2 3).Loopless :=
    loopless_iff_forall_not_isLoop.mpr fun z hzE hz ↦
      (singleton_not_indep hzE).mpr hz (by simp [unif_indep_iff])
  have hT10 : MvPolynomial.eval ![1, 0] (unif 2 3).tuttePoly = 2 :=
    unif_two_three_tutte_activity_witness.2
  have hcard : Nat.card {j : Fin (bergmanShellingCard (unif 2 3)) |
      PreAbstractSimplicialComplex.restrictionSet (unif 2 3).bergmanShellingOrder j =
        (unif 2 3).bergmanShellingOrder j} = 2 := by
    have hz := natCard_spanningFacets_bergmanShellingOrder_of_loopless (unif 2 3) (by omega)
    rw [hT10] at hz; exact_mod_cast hz
  obtain ⟨_, _, hc1_anti, hc1_range⟩ := unif_two_three_chain_labels_of_ne_zero (x := 1) (by decide)
  obtain ⟨_, _, hc2_anti, hc2_range⟩ := unif_two_three_chain_labels_of_ne_zero (x := 2) (by decide)
  have hc1_1 : (unif_two_three_chain_of_singleton 1 ⟨1, by omega⟩ : Set (Fin 3)) = {1} := by
    simp [unif_two_three_chain_of_singleton]
  have hc2_1 : (unif_two_three_chain_of_singleton 2 ⟨1, by omega⟩ : Set (Fin 3)) = {2} := by
    simp [unif_two_three_chain_of_singleton]
  have hhom := nonempty_homotopyEquiv_bergmanComplex_sphereBouquet_of_loopless (unif 2 3) (by omega)
  have h2 : (MvPolynomial.eval ![1, 0] (unif 2 3).tuttePoly).toNat = 2 := by rw [hT10]; rfl
  have h0 : (unif 2 3).rank - 2 = 0 := by omega
  rw [h2, h0] at hhom
  refine ⟨by simpa [hr] using isShellable_bergmanComplex (unif 2 3) (by omega), hcard,
    ⟨unif_two_three_chain_of_singleton 1, unif_two_three_chain_of_singleton 2, fun hEq ↦ by
      have h1 := congrArg
        (fun c : MaxFlatChain (unif 2 3) ↦ (c ⟨1, by omega⟩ : Set (Fin 3))) hEq
      rw [hc1_1, hc2_1] at h1
      have hmem : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h1 ▸ mem_singleton 1
      revert hmem; decide,
      hc1_anti, hc2_anti, hc1_range, hc2_range,
      by simpa [hr] using hc1_1, by simpa [hr] using hc2_1⟩,
    isHomologyFacets_bergmanComplex (unif 2 3) (by omega), hhom⟩

/-- **Concrete loop-contraction separation witness (`Fin 4`)**: for `M := U_{2,3} ⊕ U_{0,1}`
embedded on `Fin 4`, `M.rank = 2`, `M.bergmanComplex` is shellable of dimension `0` with `2`
homology facets (`T_{M / ⊥}(1, 0) = 2`) and homotopy type `TopCat.sphereBouquet 2 0`, whereas
`T_M(1, 0) = 0`. -/
private theorem unif_two_three_disjoint_loop_bergman_witness :
    let M : Matroid (Fin 4) :=
      (unifOn ({0, 1, 2} : Set (Fin 4)) 2).disjointSum (loopyOn ({3} : Set (Fin 4))) (by
        rw [Set.disjoint_iff_inter_eq_empty]; ext x; fin_cases x <;> simp)
    M.rank = 2 ∧
      M.bergmanComplex.IsShellable 0 ∧
      Nat.card {j : Fin (bergmanShellingCard M) |
        PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j =
          M.bergmanShellingOrder j} = 2 ∧
      MvPolynomial.eval ![1, 0] (M ／ (⊥ : M.Flat).carrier).tuttePoly = 2 ∧
      MvPolynomial.eval ![1, 0] M.tuttePoly = 0 ∧
      Nonempty (AbstractSimplicialComplex.Realization M.bergmanComplex ≃ₕ
        TopCat.sphereBouquet 2 0) := by
  intro M
  have hdisj : Disjoint ({0, 1, 2} : Set (Fin 4)) ({3} : Set (Fin 4)) := by
    rw [Set.disjoint_iff_inter_eq_empty]; ext x; fin_cases x <;> simp
  have hM_fin : M.Finite := ⟨Set.toFinite M.E⟩
  have h_unif_rk : (unifOn ({0, 1, 2} : Set (Fin 4)) 2).rank = 2 := by
    rw [← rk_ground, unifOn_ground, unifOn_rk_eq (Set.toFinite _), inter_self,
      ncard_insert_of_notMem (by decide), ncard_pair (by decide)]; norm_num
  have h_loopy_rk : (loopyOn ({3} : Set (Fin 4))).rank = 0 := by
    rw [rank_def, eRank_loopyOn, ENat.toNat_zero]
  have hrank : M.rank = 2 := by
    rw [disjointSum_rank _ _ hdisj, h_unif_rk, h_loopy_rk, add_zero]
  have hloop3 : M.IsLoop (3 : Fin 4) := by
    rw [← singleton_not_indep (by
      rw [disjointSum_ground_eq, unifOn_ground, loopyOn_ground]; exact Or.inr rfl)]
    intro hind
    have hind2 := (disjointSum_indep_iff.mp hind).2
    rw [loopyOn_ground, inter_eq_self_of_subset_left Subset.rfl, loopyOn_indep_iff] at hind2
    exact singleton_ne_empty (3 : Fin 4) hind2.1
  have hloops : M.loops = ({3} : Set (Fin 4)) := by
    ext x; rw [← isLoop_iff]
    refine ⟨fun h ↦ by_contra fun hx3 ↦ ?_, fun h ↦ (mem_singleton_iff.mp h) ▸ hloop3⟩
    have hx012 : x ∈ ({0, 1, 2} : Set (Fin 4)) := by
      have hxE : x ∈ M.E := h.mem_ground
      rw [disjointSum_ground_eq, unifOn_ground, loopyOn_ground] at hxE
      exact hxE.resolve_right hx3
    have hind : M.Indep ({x} : Set (Fin 4)) := by
      rw [disjointSum_indep_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [unifOn_ground, inter_eq_self_of_subset_left (singleton_subset_iff.mpr hx012),
          unifOn_indep_iff]
        exact ⟨singleton_subset_iff.mpr hx012, by simp⟩
      · rw [loopyOn_ground, show ({x} : Set (Fin 4)) ∩ {3} = ∅ by
          ext y; simp only [mem_inter_iff, mem_singleton_iff]
          exact ⟨fun ⟨rfl, h3⟩ ↦ hx3 h3, False.elim⟩, loopyOn_indep_iff]
      · rw [unifOn_ground, loopyOn_ground]
        exact (singleton_subset_iff.mpr hx012).trans subset_union_left
    exact (singleton_not_indep h.mem_ground).mpr h hind
  have hbot_eq : (⊥ : M.Flat).carrier = ({3} : Set (Fin 4)) := by
    change ((⊥ : M.Flat) : Set (Fin 4)) = _; rw [Flat.coe_bot, hloops]
  have hbasis3 : M.IsBasis ∅ ({3} : Set (Fin 4)) :=
    (empty_indep M).isBasis_of_subset_of_subset_closure (empty_subset _) (fun x hx ↦ by
      rw [mem_singleton_iff.mp hx, ← loops, ← isLoop_iff]; exact hloop3)
  have hE_con : (M ／ ({3} : Set (Fin 4))).E = ({0, 1, 2} : Set (Fin 4)) := by
    rw [contract_ground, disjointSum_ground_eq, unifOn_ground, loopyOn_ground]
    ext x; fin_cases x <;> decide
  let f : (M ／ ({3} : Set (Fin 4))).E ≃ (unif 2 3).E :=
    { toFun := fun x ↦ ⟨⟨x.1.1, by
        have hx : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
          have hx' : x.1 ∈ ({0, 1, 2} : Set (Fin 4)) := by rw [← hE_con]; exact x.2
          simpa using hx'
        rcases hx with h | h | h <;> rw [h] <;> decide⟩, mem_univ _⟩
      invFun := fun y ↦ ⟨y.1.castSucc, by
        rw [hE_con]; rcases y with ⟨y, _⟩; fin_cases y <;> simp⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun y ↦ Subtype.ext (Fin.ext rfl) }
  have hIso : (M ／ ({3} : Set (Fin 4))).Iso (unif 2 3) :=
    Iso.ofForallIndep f fun I ↦ by
      have hIsub : (Subtype.val '' I : Set (Fin 4)) ⊆ {0, 1, 2} := by
        rintro x ⟨⟨x, hx⟩, _, rfl⟩; exact hE_con ▸ hx
      have hI3 : Disjoint ({3} : Set (Fin 4)) (Subtype.val '' I) := by
        rw [disjoint_left]; rintro x hx hxi
        obtain rfl : x = 3 := mem_singleton_iff.mp hx
        have hxi' := hIsub hxi; revert hxi'; decide
      have hcard : (Subtype.val '' (f '' I) : Set (Fin 3)).encard =
          (Subtype.val '' I : Set (Fin 4)).encard := by
        rw [Subtype.val_injective.encard_image, f.injective.encard_image,
          Subtype.val_injective.encard_image]
      rw [hbasis3.contract_indep_iff, union_empty, and_iff_left hI3, disjointSum_indep_iff,
        unif_indep_iff, hcard, unifOn_indep_iff, unifOn_ground, loopyOn_ground,
        inter_eq_self_of_subset_left hIsub,
        show (Subtype.val '' I : Set (Fin 4)) ∩ {3} = ∅ from hI3.symm.inter_eq,
        loopyOn_indep_iff]
      have hIU : Subtype.val '' I ⊆ ({0, 1, 2} : Set (Fin 4)) ∪ {3} := hIsub.trans subset_union_left
      exact ⟨fun h ↦ h.1.2, fun hc ↦ ⟨⟨hIsub, hc⟩, rfl, hIU⟩⟩
  have hT_con : MvPolynomial.eval ![1, 0] (M ／ (⊥ : M.Flat).carrier).tuttePoly = 2 := by
    rw [hbot_eq, hIso.tuttePoly_eq]; exact unif_two_three_tutte_activity_witness.2
  have hT_M : MvPolynomial.eval ![1, 0] M.tuttePoly = 0 := by
    rw [hloop3.tuttePoly_eq, map_mul, MvPolynomial.eval_X, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul]
  have hcard : Nat.card {j : Fin (bergmanShellingCard M) |
      PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j =
        M.bergmanShellingOrder j} = 2 := by
    have hz := natCard_spanningFacets_bergmanShellingOrder M (by omega)
    rw [hT_con] at hz; exact_mod_cast hz
  have hhom := nonempty_homotopyEquiv_bergmanComplex_sphereBouquet M (by omega)
  have h2 : (MvPolynomial.eval ![1, 0] (M ／ (⊥ : M.Flat).carrier).tuttePoly).toNat = 2 := by
    rw [hT_con]; rfl
  have h0 : M.rank - 2 = 0 := by omega
  rw [h2, h0] at hhom
  refine ⟨hrank, by simpa [hrank] using isShellable_bergmanComplex M (by omega), hcard,
    hT_con, hT_M, hhom⟩

end Witnesses

end PaperLib.Matroid
