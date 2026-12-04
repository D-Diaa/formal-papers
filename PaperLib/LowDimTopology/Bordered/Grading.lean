/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Bordered.TypeD
public import TauCeti.LowDimTopology.Bordered.Grading.Basic

/-!
# Balanced-Product Graded Box-Tensor Homology

This module bridges `TauCeti.LowDimTopology.Bordered.Grading.Basic` and
`PaperLib.LowDimTopology.Bordered.TypeD` to construct the homology of restricted box tensor
products `M ⊠ N` graded over the balanced product `S ×_G T` of a right `G`-set `S` and a left
`G`-set `T`, establishing induced maps and graded chain-homotopy invariance under homogeneous
type `D` morphisms of central degree together with the forgetful map to ungraded homology.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.TypeDStructure.boxTensorGradedPart`: homogeneous degree-`u` piece of `N.boxTensor M`.
* `PaperLib.TypeDStructure.boxTensorGradedCycles`,
  `PaperLib.TypeDStructure.boxTensorGradedBoundaries`: graded cycles and boundaries of
  `N.boxDifferential dM` inside `boxTensorGradedPart`.
* `PaperLib.TypeDStructure.boxTensorGradedHomology`,
  `PaperLib.TypeDStructure.boxTensorGradedHomologyπ`,
  `PaperLib.TypeDStructure.boxTensorGradedHomologyToHomology`,
  `PaperLib.TypeDStructure.boxTensorGradedHomologyMap`: balanced-product graded box-tensor
  homology, quotient projection, forgetful map to ungraded homology, and induced maps under
  homogeneous type `D` homomorphisms.

## Main results

* `PaperLib.TypeDStructure.boxTensorMap_mem_boxTensorGradedPart`,
  `PaperLib.TypeDStructure.boxTensorDifferential_mem_boxTensorGradedPart`: preservation and
  degree shifting of `boxTensorGradedPart` under homogeneous morphisms and differentials.
* `PaperLib.TypeDStructure.boxTensorGradedBoundaries_le_cycles`: boundary-in-cycle inclusion in
  characteristic two.
* `PaperLib.TypeDStructure.boxTensorGradedHomologyπ_eq_zero_iff`,
  `PaperLib.TypeDStructure.boxTensorGradedHomologyToHomology_mk`: quotient-vanishing criterion
  and action of the forgetful map on cycle classes.
* `PaperLib.TypeDStructure.continuationMap_mem_boxTensorGradedCycles`,
  `PaperLib.TypeDStructure.boxTensorGradedHomologyMap_mk`,
  `PaperLib.TypeDStructure.boxTensorGradedHomologyMap_eq_of_homotopy`: cycle preservation, action
  on cycle classes, and graded chain-homotopy invariance under homogeneous type `D` homomorphisms
  of central degree.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, §2.5.
* [H. Cartan and S. Eilenberg, *Homological algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Ch. II & Ch. IV, MR77480.

## Tags

bordered Heegaard Floer homology, type D structure, box tensor product, balanced product,
graded homology
-/

public section

namespace PaperLib

open MulOpposite TauCeti TauCeti.TypeDStructure

namespace TypeDStructure

section BalancedProductGrading

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {G : Type*} [Group G]
  {Ag : G → Submodule R A} {d : A →ₗ[R] A} {K : Type*} {ι : K → A}
  {T : Type*} [MulAction G T] {X X' : Type*} [Fintype X] [Fintype X']
  {M : Type*} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {S : Type*} [MulAction G S]

/-- The homogeneous part of `N.boxTensor M` of degree `u ∈ S ×_G T`, realized inside `X → M` as the
intersection `N.boxTensor M ⊓ TauCeti.boxGradedPart Mg gr u`. -/
def boxTensorGradedPart (Mg : S → Submodule R M) (N : TauCeti.TypeDStructure d ι X) (gr : X → T)
    (u : BalancedProduct G S T) : Submodule R (X → M) :=
  N.boxTensor M ⊓ boxGradedPart Mg gr u

/-- Definitional equation unfolding `boxTensorGradedPart` as the intersection of `N.boxTensor M`
and `TauCeti.boxGradedPart Mg gr u`. -/
theorem boxTensorGradedPart_def (Mg : S → Submodule R M) (N : TauCeti.TypeDStructure d ι X)
    (gr : X → T) (u : BalancedProduct G S T) :
    boxTensorGradedPart Mg N gr u = N.boxTensor M ⊓ boxGradedPart Mg gr u := by
  rw [boxTensorGradedPart]

/-- Membership characterization for `boxTensorGradedPart`: a vector lies in the degree-`u` part of
`N.boxTensor M` iff it belongs to both `N.boxTensor M` and `TauCeti.boxGradedPart Mg gr u`. -/
@[grind =]
theorem mem_boxTensorGradedPart_iff {Mg : S → Submodule R M} {N : TauCeti.TypeDStructure d ι X}
    {gr : X → T} {u : BalancedProduct G S T} {φ : X → M} :
    φ ∈ boxTensorGradedPart Mg N gr u ↔ φ ∈ N.boxTensor M ∧ φ ∈ boxGradedPart Mg gr u := by
  rw [boxTensorGradedPart_def]
  rfl

/-- Any element of `boxTensorGradedPart Mg N gr u` belongs to the restricted box tensor product
`N.boxTensor M`. -/
theorem mem_boxTensor_of_mem_boxTensorGradedPart {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {gr : X → T} {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxTensorGradedPart Mg N gr u) : φ ∈ N.boxTensor M :=
  (mem_boxTensorGradedPart_iff.mp hφ).1

/-- Any element of `boxTensorGradedPart Mg N gr u` belongs to the ambient degree-`u` piece
`TauCeti.boxGradedPart Mg gr u`. -/
theorem mem_boxGradedPart_of_mem_boxTensorGradedPart {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {gr : X → T} {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxTensorGradedPart Mg N gr u) : φ ∈ boxGradedPart Mg gr u :=
  (mem_boxTensorGradedPart_iff.mp hφ).2

/-- A morphism `F ∈ morphisms N N'` homogeneous of central degree `c` maps
`boxTensorGradedPart Mg N gr u` into `boxTensorGradedPart Mg N' gr' (c • u)`. -/
theorem boxTensorMap_mem_boxTensorGradedPart {Mg : S → Submodule R M}
    (hM_gr : ∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s))
    {N : TauCeti.TypeDStructure d ι X} {N' : TauCeti.TypeDStructure d ι X'}
    {gr : X → T} {gr' : X' → T} {c : Subgroup.center G} {F : Matrix X X' A}
    (hFm : F ∈ morphisms N N') (hF_gr : F ∈ homogeneousMatrices Ag gr gr' c)
    {u : BalancedProduct G S T} {φ : X → M} (hφ : φ ∈ boxTensorGradedPart Mg N gr u) :
    continuationMap R M F φ ∈ boxTensorGradedPart Mg N' gr' (c • u) :=
  ⟨continuationMap_mem_boxTensor hFm φ,
    continuationMap_mem_boxGradedPart (Mg := Mg) hM_gr hF_gr
      (mem_boxGradedPart_of_mem_boxTensorGradedPart hφ)⟩

/-- When `N.coeff` has central degree `l` and `dM` shifts degrees by `l⁻¹` on `S`, the box-tensor
differential maps `boxTensorGradedPart Mg N gr u` into `boxTensorGradedPart Mg N gr (l • u)`. -/
theorem boxTensorDifferential_mem_boxTensorGradedPart {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} (hι : ∀ k, d (ι k) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM)
    (hM_gr : ∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s))
    {l : Subgroup.center G} (hdM : ∀ {s : S} {m : M}, m ∈ Mg s → dM m ∈ Mg ((l : G)⁻¹ • s))
    {gr : X → T} (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l) {u : BalancedProduct G S T}
    {φ : X → M} (hφ : φ ∈ boxTensorGradedPart Mg N gr u) :
    N.boxDifferential dM φ ∈ boxTensorGradedPart Mg N gr (l • u) :=
  ⟨N.boxDifferential_mem_boxTensor hι hM (mem_boxTensor_of_mem_boxTensorGradedPart hφ),
    N.boxDifferential_mem_boxGradedPart (Mg := Mg) hM_gr hdM hN
      (mem_boxGradedPart_of_mem_boxTensorGradedPart hφ)⟩

/-- The submodule of cycles of `N.boxDifferential dM` inside `boxTensorGradedPart Mg N gr u` in
balanced-product degree `u ∈ S ×_G T`. -/
noncomputable def boxTensorGradedCycles (Mg : S → Submodule R M)
    (N : TauCeti.TypeDStructure d ι X) (dM : M →ₗ[R] M) (gr : X → T)
    (u : BalancedProduct G S T) : Submodule R (X → M) :=
  boxTensorGradedPart Mg N gr u ⊓ LinearMap.ker (N.boxDifferential dM)

/-- Definitional equation for `boxTensorGradedCycles` as the intersection of the degree-`u` graded
part with the kernel of `N.boxDifferential dM`. -/
theorem boxTensorGradedCycles_def (Mg : S → Submodule R M) (N : TauCeti.TypeDStructure d ι X)
    (dM : M →ₗ[R] M) (gr : X → T) (u : BalancedProduct G S T) :
    boxTensorGradedCycles Mg N dM gr u =
      boxTensorGradedPart Mg N gr u ⊓ LinearMap.ker (N.boxDifferential dM) := by
  rw [boxTensorGradedCycles]

/-- Membership characterization for `boxTensorGradedCycles`: a vector is a graded cycle of degree
`u` iff it lies in `boxTensorGradedPart Mg N gr u` and is annihilated by `N.boxDifferential dM`. -/
@[grind =]
theorem mem_boxTensorGradedCycles_iff {Mg : S → Submodule R M} {N : TauCeti.TypeDStructure d ι X}
    {dM : M →ₗ[R] M} {gr : X → T} {u : BalancedProduct G S T} {φ : X → M} :
    φ ∈ boxTensorGradedCycles Mg N dM gr u ↔
      φ ∈ boxTensorGradedPart Mg N gr u ∧ N.boxDifferential dM φ = 0 := by
  rw [boxTensorGradedCycles_def]
  rfl

/-- Any graded cycle of degree `u` lies in `boxTensorGradedPart Mg N gr u`. -/
theorem mem_boxTensorGradedPart_of_mem_boxTensorGradedCycles {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {dM : M →ₗ[R] M} {gr : X → T} {u : BalancedProduct G S T}
    {φ : X → M} (hφ : φ ∈ boxTensorGradedCycles Mg N dM gr u) :
    φ ∈ boxTensorGradedPart Mg N gr u :=
  (mem_boxTensorGradedCycles_iff.mp hφ).1

/-- Any graded cycle is annihilated by `N.boxDifferential dM`. -/
theorem boxDifferential_eq_zero_of_mem_boxTensorGradedCycles {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {dM : M →ₗ[R] M} {gr : X → T} {u : BalancedProduct G S T}
    {φ : X → M} (hφ : φ ∈ boxTensorGradedCycles Mg N dM gr u) :
    N.boxDifferential dM φ = 0 :=
  (mem_boxTensorGradedCycles_iff.mp hφ).2

/-- The submodule of boundaries in degree `u ∈ S ×_G T`: images under `N.boxDifferential dM` of
elements in `boxTensorGradedPart Mg N gr (l⁻¹ • u)`. -/
noncomputable def boxTensorGradedBoundaries (Mg : S → Submodule R M)
    (N : TauCeti.TypeDStructure d ι X) (dM : M →ₗ[R] M) (gr : X → T)
    (l : Subgroup.center G) (u : BalancedProduct G S T) : Submodule R (X → M) :=
  (boxTensorGradedPart Mg N gr (l⁻¹ • u)).map (N.boxDifferential dM)

/-- Definitional equation for `boxTensorGradedBoundaries` as the image of
`boxTensorGradedPart Mg N gr (l⁻¹ • u)` under `N.boxDifferential dM`. -/
theorem boxTensorGradedBoundaries_def (Mg : S → Submodule R M) (N : TauCeti.TypeDStructure d ι X)
    (dM : M →ₗ[R] M) (gr : X → T) (l : Subgroup.center G) (u : BalancedProduct G S T) :
    boxTensorGradedBoundaries Mg N dM gr l u =
      (boxTensorGradedPart Mg N gr (l⁻¹ • u)).map (N.boxDifferential dM) := by
  rw [boxTensorGradedBoundaries]

/-- Membership characterization for `boxTensorGradedBoundaries`: a vector is a graded boundary of
degree `u` iff it equals `N.boxDifferential dM ψ` for some `ψ` of degree `l⁻¹ • u`. -/
theorem mem_boxTensorGradedBoundaries_iff {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {dM : M →ₗ[R] M} {gr : X → T} {l : Subgroup.center G}
    {u : BalancedProduct G S T} {φ : X → M} :
    φ ∈ boxTensorGradedBoundaries Mg N dM gr l u ↔
      ∃ ψ ∈ boxTensorGradedPart Mg N gr (l⁻¹ • u), N.boxDifferential dM ψ = φ := by
  rw [boxTensorGradedBoundaries_def]
  exact Submodule.mem_map

/-- The differential of any element of degree `l⁻¹ • u` lies in `boxTensorGradedBoundaries` of
degree `u`. -/
theorem boxDifferential_mem_boxTensorGradedBoundaries {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {dM : M →ₗ[R] M} {gr : X → T} {l : Subgroup.center G}
    {u : BalancedProduct G S T} {ψ : X → M}
    (hψ : ψ ∈ boxTensorGradedPart Mg N gr (l⁻¹ • u)) :
    N.boxDifferential dM ψ ∈ boxTensorGradedBoundaries Mg N dM gr l u :=
  mem_boxTensorGradedBoundaries_iff.mpr ⟨ψ, hψ, rfl⟩

/-- Over `[CharP R 2]`, graded boundaries in degree `u` are graded cycles in degree `u`. -/
theorem boxTensorGradedBoundaries_le_cycles [CharP R 2] {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} (hι : ∀ k, d (ι k) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM)
    (hM_gr : ∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s))
    {l : Subgroup.center G} (hdM : ∀ {s : S} {m : M}, m ∈ Mg s → dM m ∈ Mg ((l : G)⁻¹ • s))
    {gr : X → T} (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l)
    (u : BalancedProduct G S T) :
    boxTensorGradedBoundaries Mg N dM gr l u ≤ boxTensorGradedCycles Mg N dM gr u := by
  intro φ hφ
  rw [mem_boxTensorGradedBoundaries_iff] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  rw [mem_boxTensorGradedCycles_iff]
  refine ⟨?_, N.boxDifferential_boxDifferential hM ψ⟩
  simpa only [smul_inv_smul] using
    boxTensorDifferential_mem_boxTensorGradedPart (Mg := Mg) hι hM hM_gr hdM hN hψ

/-- The **balanced-product graded box-tensor homology** in degree `u ∈ S ×_G T`, defined as graded
cycles modulo graded boundaries inside `boxTensorGradedCycles`. -/
abbrev boxTensorGradedHomology (Mg : S → Submodule R M) (N : TauCeti.TypeDStructure d ι X)
    (dM : M →ₗ[R] M) (gr : X → T) (l : Subgroup.center G) (u : BalancedProduct G S T) :
    Type _ :=
  boxTensorGradedCycles Mg N dM gr u ⧸
    (boxTensorGradedBoundaries Mg N dM gr l u).comap
      (boxTensorGradedCycles Mg N dM gr u).subtype

/-- The quotient projection from graded cycles of degree `u` to `boxTensorGradedHomology`. -/
noncomputable def boxTensorGradedHomologyπ (Mg : S → Submodule R M)
    (N : TauCeti.TypeDStructure d ι X) (dM : M →ₗ[R] M) (gr : X → T)
    (l : Subgroup.center G) (u : BalancedProduct G S T) :
    boxTensorGradedCycles Mg N dM gr u →ₗ[R] boxTensorGradedHomology Mg N dM gr l u :=
  ((boxTensorGradedBoundaries Mg N dM gr l u).comap
    (boxTensorGradedCycles Mg N dM gr u).subtype).mkQ

/-- Definitional equation for `boxTensorGradedHomologyπ` as the quotient map `Submodule.mkQ`. -/
theorem boxTensorGradedHomologyπ_def (Mg : S → Submodule R M) (N : TauCeti.TypeDStructure d ι X)
    (dM : M →ₗ[R] M) (gr : X → T) (l : Subgroup.center G) (u : BalancedProduct G S T) :
    boxTensorGradedHomologyπ Mg N dM gr l u =
      ((boxTensorGradedBoundaries Mg N dM gr l u).comap
        (boxTensorGradedCycles Mg N dM gr u).subtype).mkQ := by
  rw [boxTensorGradedHomologyπ]

/-- Evaluating `boxTensorGradedHomologyπ` on a graded cycle `z` yields its quotient class
`Submodule.Quotient.mk z`. -/
@[simp]
theorem boxTensorGradedHomologyπ_apply {Mg : S → Submodule R M} {N : TauCeti.TypeDStructure d ι X}
    {dM : M →ₗ[R] M} (gr : X → T) (l : Subgroup.center G) (u : BalancedProduct G S T)
    (z : boxTensorGradedCycles Mg N dM gr u) :
    boxTensorGradedHomologyπ Mg N dM gr l u z = Submodule.Quotient.mk z := by
  rw [boxTensorGradedHomologyπ_def]
  rfl

/-- The quotient projection `boxTensorGradedHomologyπ` onto graded homology is surjective. -/
theorem boxTensorGradedHomologyπ_surjective (Mg : S → Submodule R M)
    (N : TauCeti.TypeDStructure d ι X) (dM : M →ₗ[R] M) (gr : X → T)
    (l : Subgroup.center G) (u : BalancedProduct G S T) :
    Function.Surjective (boxTensorGradedHomologyπ Mg N dM gr l u) := by
  rw [boxTensorGradedHomologyπ_def]
  exact Submodule.mkQ_surjective _

/-- A graded cycle has zero class in `boxTensorGradedHomology` if and only if it lies in
`boxTensorGradedBoundaries`. -/
theorem boxTensorGradedHomologyπ_eq_zero_iff {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {dM : M →ₗ[R] M} (gr : X → T) (l : Subgroup.center G)
    (u : BalancedProduct G S T) (z : boxTensorGradedCycles Mg N dM gr u) :
    boxTensorGradedHomologyπ Mg N dM gr l u z = 0 ↔
      (z : X → M) ∈ boxTensorGradedBoundaries Mg N dM gr l u := by
  rw [boxTensorGradedHomologyπ_apply]
  exact Submodule.Quotient.mk_eq_zero _

private theorem coe_mem_ker_boxTensorDifferential {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} (hι : ∀ k, d (ι k) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) {gr : X → T} {u : BalancedProduct G S T}
    (z : boxTensorGradedCycles Mg N dM gr u) :
    (⟨z.1, mem_boxTensor_of_mem_boxTensorGradedPart
      (mem_boxTensorGradedPart_of_mem_boxTensorGradedCycles z.2)⟩ : N.boxTensor M) ∈
      LinearMap.ker (N.boxTensorDifferential hι hM) := by
  rw [LinearMap.mem_ker]
  refine Subtype.ext ?_
  rw [coe_boxTensorDifferential_apply]
  exact boxDifferential_eq_zero_of_mem_boxTensorGradedCycles z.2

/-- Canonical forgetful `R`-linear comparison map from balanced-product graded box-tensor homology
in degree `u` to the ungraded homology of `N.boxTensorDifferential hι hM`. -/
noncomputable def boxTensorGradedHomologyToHomology [CharP R 2] (Mg : S → Submodule R M)
    (N : TauCeti.TypeDStructure d ι X) (hι : ∀ k, d (ι k) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (gr : X → T) (l : Subgroup.center G)
    (u : BalancedProduct G S T) :
    boxTensorGradedHomology Mg N dM gr l u →ₗ[R]
      (N.boxTensorDifferential hι hM).homology (N.boxTensorDifferential_comp_self hι hM) :=
  Submodule.mapQ _ _
    { toFun z := ⟨⟨z.1, mem_boxTensor_of_mem_boxTensorGradedPart
        (mem_boxTensorGradedPart_of_mem_boxTensorGradedCycles z.2)⟩,
        coe_mem_ker_boxTensorDifferential hι hM z⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } <| by
    intro z hz
    rw [Submodule.mem_comap, Submodule.subtype_apply, mem_boxTensorGradedBoundaries_iff] at hz
    obtain ⟨ψ, hψ_deg, hψ_diff⟩ := hz
    rw [Submodule.mem_comap, LinearMap.mem_boundariesInKer, LinearMap.mem_range]
    refine ⟨⟨ψ, mem_boxTensor_of_mem_boxTensorGradedPart hψ_deg⟩, Subtype.ext ?_⟩
    rw [coe_boxTensorDifferential_apply]
    exact hψ_diff

/-- Action of `boxTensorGradedHomologyToHomology` on the quotient class of a graded cycle `z`. -/
@[simp]
theorem boxTensorGradedHomologyToHomology_mk [CharP R 2] {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} (hι : ∀ k, d (ι k) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (gr : X → T) (l : Subgroup.center G)
    (u : BalancedProduct G S T) (z : boxTensorGradedCycles Mg N dM gr u) :
    boxTensorGradedHomologyToHomology Mg N hι hM gr l u (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨⟨z.1, mem_boxTensor_of_mem_boxTensorGradedPart
        (mem_boxTensorGradedPart_of_mem_boxTensorGradedCycles z.2)⟩,
        by exact coe_mem_ker_boxTensorDifferential hι hM z⟩ := by
  rw [boxTensorGradedHomologyToHomology]
  rfl

/-- A morphism `F` that is a type `D` homomorphism homogeneous of central degree `c` maps graded
cycles of degree `u` into graded cycles of degree `c • u`. -/
theorem continuationMap_mem_boxTensorGradedCycles [CharP R 2] {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {N' : TauCeti.TypeDStructure d ι X'} {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM)
    (hM_gr : ∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s))
    {gr : X → T} {gr' : X' → T} {c : Subgroup.center G} {F : Matrix X X' A}
    (hF : IsHomomorphism N N' F) (hF_gr : F ∈ homogeneousMatrices Ag gr gr' c)
    {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxTensorGradedCycles Mg N dM gr u) :
    continuationMap R M F φ ∈ boxTensorGradedCycles Mg N' dM gr' (c • u) := by
  rw [mem_boxTensorGradedCycles_iff] at hφ ⊢
  refine ⟨boxTensorMap_mem_boxTensorGradedPart hM_gr hF.1 hF_gr hφ.1, ?_⟩
  rw [boxDifferential_continuationMap_of_morphismDifferential_eq_zero hM hF.2, hφ.2, map_zero]

/-- A type `D` homomorphism `F` homogeneous of central degree `c` induces an `R`-linear map on
balanced-product graded box-tensor homology from degree `u` to degree `c • u`. -/
noncomputable def boxTensorGradedHomologyMap [CharP R 2] (Mg : S → Submodule R M)
    {N : TauCeti.TypeDStructure d ι X} {N' : TauCeti.TypeDStructure d ι X'} {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM)
    (hM_gr : ∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s))
    {gr : X → T} {gr' : X' → T} (l : Subgroup.center G) {c : Subgroup.center G}
    {F : Matrix X X' A} (hF : IsHomomorphism N N' F)
    (hF_gr : F ∈ homogeneousMatrices Ag gr gr' c) (u : BalancedProduct G S T) :
    boxTensorGradedHomology Mg N dM gr l u →ₗ[R]
      boxTensorGradedHomology Mg N' dM gr' l (c • u) :=
  Submodule.mapQ _ _
    { toFun z := ⟨continuationMap R M F z,
        continuationMap_mem_boxTensorGradedCycles hM hM_gr hF hF_gr z.2⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_smul' _ _ := Subtype.ext (map_smul _ _ _) } <| by
    intro z hz
    rw [Submodule.mem_comap, Submodule.subtype_apply, mem_boxTensorGradedBoundaries_iff] at hz
    obtain ⟨ψ, hψ_deg, hψ_diff⟩ := hz
    change continuationMap R M F z ∈ boxTensorGradedBoundaries Mg N' dM gr' l (c • u)
    rw [mem_boxTensorGradedBoundaries_iff]
    have hcl : c • (l⁻¹ • u) = l⁻¹ • (c • u) := by
      rw [← mul_smul, ← mul_smul]
      exact congrArg (· • u) (Subtype.ext (Subgroup.mem_center_iff.mp c.2 (l⁻¹ : G)).symm)
    refine ⟨continuationMap R M F ψ, ?_, ?_⟩
    · rw [← hcl]
      exact boxTensorMap_mem_boxTensorGradedPart hM_gr hF.1 hF_gr hψ_deg
    · rw [boxDifferential_continuationMap_of_morphismDifferential_eq_zero hM hF.2, hψ_diff]

/-- Action of `boxTensorGradedHomologyMap` on the quotient class of a graded cycle `z`. -/
@[simp]
theorem boxTensorGradedHomologyMap_mk [CharP R 2] {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {N' : TauCeti.TypeDStructure d ι X'} {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM)
    (hM_gr : ∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s))
    {gr : X → T} {gr' : X' → T} (l : Subgroup.center G) {c : Subgroup.center G}
    {F : Matrix X X' A} (hF : IsHomomorphism N N' F)
    (hF_gr : F ∈ homogeneousMatrices Ag gr gr' c) (u : BalancedProduct G S T)
    (z : boxTensorGradedCycles Mg N dM gr u) :
    boxTensorGradedHomologyMap Mg hM hM_gr l hF hF_gr u (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨continuationMap R M F z,
        continuationMap_mem_boxTensorGradedCycles hM hM_gr hF hF_gr z.2⟩ := by
  rw [boxTensorGradedHomologyMap]
  rfl

/-- Homogeneous type `D` homomorphisms `F, F'` of central degree `c` related by a chain homotopy
`H` of degree `l⁻¹ * c` (`morphismDifferential N N' H = F + F'`) induce identical maps on
balanced-product graded box-tensor homology. -/
theorem boxTensorGradedHomologyMap_eq_of_homotopy [CharP R 2] {Mg : S → Submodule R M}
    {N : TauCeti.TypeDStructure d ι X} {N' : TauCeti.TypeDStructure d ι X'} {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM)
    (hM_gr : ∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s))
    {gr : X → T} {gr' : X' → T} (l : Subgroup.center G) {c : Subgroup.center G}
    {F F' H : Matrix X X' A} (hF : IsHomomorphism N N' F) (hF' : IsHomomorphism N N' F')
    (hF_gr : F ∈ homogeneousMatrices Ag gr gr' c)
    (hF'_gr : F' ∈ homogeneousMatrices Ag gr gr' c)
    (hHm : H ∈ morphisms N N') (hH_gr : H ∈ homogeneousMatrices Ag gr gr' (l⁻¹ * c))
    (hHd : morphismDifferential N N' H = F + F') (u : BalancedProduct G S T) :
    boxTensorGradedHomologyMap Mg hM hM_gr l hF hF_gr u =
      boxTensorGradedHomologyMap Mg hM hM_gr l hF' hF'_gr u := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, boxTensorGradedHomologyMap_mk,
    Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
    mem_boxTensorGradedBoundaries_iff]
  refine ⟨continuationMap R M H z, ?_, ?_⟩
  · have hdeg := boxTensorMap_mem_boxTensorGradedPart hM_gr hHm (c := l⁻¹ * c)
      hH_gr (mem_boxTensorGradedPart_of_mem_boxTensorGradedCycles z.2)
    rwa [mul_smul] at hdeg
  · have hz0 : N.boxDifferential dM z = 0 :=
      boxDifferential_eq_zero_of_mem_boxTensorGradedCycles z.2
    have hneg : -continuationMap R M F' z = continuationMap R M F' z :=
      (eq_neg_of_add_eq_zero_left (add_self_eq_zero_of_charTwo R _)).symm
    calc
      N'.boxDifferential dM (continuationMap R M H z)
        = N'.boxDifferential dM (continuationMap R M H z) +
            continuationMap R M H (N.boxDifferential dM z) := by
          rw [hz0, map_zero, add_zero]
      _ = continuationMap R M (morphismDifferential N N' H) z :=
          boxDifferential_continuationMap (N := N) (N' := N') hM H z
      _ = continuationMap R M F z + continuationMap R M F' z := by
          rw [hHd, continuationMap_add, LinearMap.add_apply]
      _ = continuationMap R M F z - continuationMap R M F' z := by
          rw [sub_eq_add_neg, hneg]

end BalancedProductGrading

-- Non-vacuity sanity check: `zeroDiffFinTwoZModTwo` carries a nontrivial graded homology class
-- over `G = Multiplicative (ZMod 2)` mapped non-trivially to ungraded homology.
example :
    let Mg : Unit → Submodule (ZMod 2) (ZMod 2) := fun _ ↦ ⊤
    let dM : ZMod 2 →ₗ[ZMod 2] ZMod 2 := 0
    let hM : IsUngradedDGRightModule (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2) dM :=
      ⟨fun _ _ ↦ by simp [dM], fun _ ↦ rfl⟩
    let gr : Fin 2 → Unit := fun _ ↦ ()
    let u : BalancedProduct (Multiplicative (ZMod 2)) Unit Unit := BalancedProduct.mk _ () ()
    ∃ z : boxTensorGradedCycles Mg zeroDiffFinTwoZModTwo dM gr u,
      boxTensorGradedHomologyπ Mg zeroDiffFinTwoZModTwo dM gr 1 u z ≠ 0 ∧
      boxTensorGradedHomologyToHomology Mg zeroDiffFinTwoZModTwo (fun _ ↦ rfl) hM gr 1 u
        (boxTensorGradedHomologyπ Mg zeroDiffFinTwoZModTwo dM gr 1 u z) ≠ 0 := by
  intro Mg dM hM gr u
  have hdiff0 : zeroDiffFinTwoZModTwo.boxDifferential dM = 0 := by
    refine LinearMap.ext fun φ ↦ funext fun i ↦ ?_
    have hc : zeroDiffFinTwoZModTwo.coeff = 0 := rfl
    rw [boxDifferential_apply, Pi.add_apply, hc, continuationMap_zero]
    simp [dM]
  have hmem_part : (![1, 0] : Fin 2 → ZMod 2) ∈
      boxTensorGradedPart Mg zeroDiffFinTwoZModTwo gr u := by
    rw [mem_boxTensorGradedPart_iff]
    refine ⟨mem_boxTensor_iff.mpr fun _ ↦ one_smul _ _, ?_⟩
    rw [mem_boxGradedPart_iff]
    intro _
    exact Submodule.mem_iSup_of_mem ⟨(), rfl⟩ trivial
  have hcyc : (![1, 0] : Fin 2 → ZMod 2) ∈
      boxTensorGradedCycles Mg zeroDiffFinTwoZModTwo dM gr u :=
    mem_boxTensorGradedCycles_iff.mpr ⟨hmem_part, by rw [hdiff0, LinearMap.zero_apply]⟩
  refine ⟨⟨![1, 0], hcyc⟩, ?_, ?_⟩
  · rw [ne_eq, boxTensorGradedHomologyπ_eq_zero_iff, mem_boxTensorGradedBoundaries_iff]
    rintro ⟨ψ, -, hψ⟩
    have h0 : (0 : Fin 2 → ZMod 2) 0 = (![1, 0] : Fin 2 → ZMod 2) 0 := by
      have hψ' : (0 : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2)) ψ = ![1, 0] := by
        simpa [hdiff0] using hψ
      exact congrFun hψ' 0
    simp at h0
  · rw [boxTensorGradedHomologyπ_apply, boxTensorGradedHomologyToHomology_mk, ne_eq,
      Submodule.Quotient.mk_eq_zero]
    rintro ⟨ψ, hψ⟩
    have h0 := congrFun (congrArg Subtype.val hψ) 0
    simp [coe_boxTensorDifferential_apply, hdiff0] at h0

end TypeDStructure

end PaperLib
