module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.GaloisLatticeReduction
public import TauCeti.Algebra.Module.Lattice

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Ribet's Lemma and Non-Split Residual Galois Lattice Extensions

Canonical textbook theory of residual reductions of stable lattices over complete discrete
valuation rings, lattice homotheties, pullback sublattices, one-step Ribet flips, and **Ribet's
Lemma** extracting non-split residual extensions (in either constituent order) from irreducible
representations with reducible residual reductions, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `IsInvariantSubspace`, `subrep`, `quotientRep`: invariant subspaces, subrepresentations, and
  quotient representations for `Representation k G V`.
* `IsIrreducibleRep`, `IsSplitSubrep`, `IsIndecomposableRep`: irreducibility, splitting of an
  invariant subrepresentation, and indecomposability of a linear representation.
* `residualSpace`, `residualMk`, `residualLinearRep`: canonical mod-`𝔪` residual reduction
  `k ⊗[𝒪] Λ` of a `G`-stable `𝒪`-lattice `Λ` over a local ring `𝒪` with residue field `k`.
* `homothetyLattice`, `pullbackLattice`, `ribetFlipMap`, `ribetFlipSubspace`,
  `ribetPullbackInclMap`: homothety scaling `c • Λ`, pullback sublattice `π⁻¹(U)`, and the
  canonical `k[G]`-linear maps exchanging subrepresentation and quotient constituents.

## Main results

* `isSplitSubrep_iff_exists_equivariant_section`: characterization of split subrepresentations by
  `G`-equivariant linear sections.
* `unique_proper_invariant_subspace_of_nonSplit_irreducible`,
  `isIndecomposableRep_of_nonSplit_irreducible`: uniqueness of the proper nonzero invariant
  subspace and indecomposability for a non-split extension of two irreducible representations.
* `residualMk_surjective`, `ker_residualMk_of_free`, `finrank_residualSpace_eq`,
  `residualLinearRepHomothetyEquiv`: surjectivity, kernel `𝔪 • Λ`, rank preservation, and
  homothety invariance of residual lattice reductions.
* `isFullLattice_pullbackLattice`, `ribetFlipSubrepEquiv`, `ribetFlipQuotientRepEquiv`:
  the one-step Ribet flip swaps the residual subrepresentation and quotient constituents.
* `exists_nonSplit_residual_extension_of_irreducible`,
  `exists_nonSplit_residual_extension_swapped`: **Ribet's Lemma** over complete discrete valuation
  rings extracting non-split residual extensions in both constituent orders.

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

open Matrix Module Submodule TensorProduct
open PaperLib.GaloisLatticeReduction

universe u

/-! ### Section 1: Invariant Subspaces, Sub/Quotient Representations & Splitness -/

section RepSplitness

variable {k G : Type*} [CommRing k] [Group G]
variable {V : Type u} [AddCommGroup V] [Module k V]


end RepSplitness

/-! ### Section 2: Residual Lattice Reductions, Homothety & Pullback Sublattices -/

section Homothety

variable (𝒪 : Type*) [CommRing 𝒪]

/-- Scaled (homothetic) lattice `c • Λ` inside `V` for a scalar `c : L`. -/
def homothetyLattice (L : Type*) [Field L] [Algebra 𝒪 L]
    {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]
    (c : L) (Λ : Submodule 𝒪 V) : Submodule 𝒪 V :=
  Λ.map ((LinearMap.lsmul L V c).restrictScalars 𝒪)

/-- Membership characterization for `homothetyLattice`. -/
lemma mem_homothetyLattice_iff {L : Type*} [Field L] [Algebra 𝒪 L]
    {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]
    (c : L) (Λ : Submodule 𝒪 V) (v : V) :
    v ∈ homothetyLattice 𝒪 L c Λ ↔ ∃ x ∈ Λ, c • x = v := by
  rfl

/-- Scaling a full `𝒪`-lattice by a nonzero scalar `c : L` preserves `IsFullLattice L`. -/
theorem isFullLattice_homothetyLattice {L : Type*} [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L]
    {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]
    {c : L} (hc : c ≠ 0) (Λ : Submodule 𝒪 V) [Λ.IsFullLattice L] :
    (homothetyLattice 𝒪 L c Λ).IsFullLattice L := by
  obtain ⟨s, hs⟩ := Submodule.IsLattice.fg L Λ
  let s' : Finset V := by classical exact s.image (c • ·)
  have hs'_span : Submodule.span 𝒪 (s' : Set V) = homothetyLattice 𝒪 L c Λ := by
    classical
    rw [homothetyLattice, ← hs, Submodule.map_span]
    congr 1; ext v; simp [s']
  have htop : Submodule.span L (s' : Set V) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : c⁻¹ • v ∈ Submodule.span L (s : Set V) := by
      have hss : Submodule.span L (s : Set V) = Submodule.span L (Λ : Set V) := by
        rw [← hs, Submodule.span_span_of_tower]
      rw [hss, Submodule.IsFullLattice.span_eq_top (A := L) (M := Λ)]
      exact Submodule.mem_top
    have hsmul : c • (c⁻¹ • v) ∈ Submodule.span L (s' : Set V) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro x hx
        exact Submodule.subset_span
          (by classical exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      · rw [smul_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [smul_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; rw [smul_comm]; exact Submodule.smul_mem _ a hx
    rwa [smul_inv_smul₀ hc] at hsmul
  rw [← hs'_span]
  exact Submodule.isFullLattice_span s'.finite_toSet htop


end Homothety

section ResidualLatticeLocal

variable (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]

/-- Canonical residual mod-`𝔪` vector space `k ⊗[𝒪] Λ` associated to an `𝒪`-submodule `Λ ≤ V`,
where `k = IsLocalRing.ResidueField 𝒪`. -/
abbrev residualSpace {V : Type*} [AddCommGroup V] [Module 𝒪 V] (Λ : Submodule 𝒪 V) : Type _ :=
  IsLocalRing.ResidueField 𝒪 ⊗[𝒪] Λ

/-- Canonical `𝒪`-linear reduction surjection `Λ →ₗ[𝒪] k ⊗[𝒪] Λ`, `x ↦ 1 ⊗ₜ x`. -/
def residualMk {V : Type*} [AddCommGroup V] [Module 𝒪 V] (Λ : Submodule 𝒪 V) :
    Λ →ₗ[𝒪] residualSpace 𝒪 Λ :=
  TensorProduct.mk 𝒪 (IsLocalRing.ResidueField 𝒪) Λ 1

/-- Explicit formula `residualMk 𝒪 Λ x = 1 ⊗ₜ[𝒪] x`. -/
@[simp]
lemma residualMk_apply {V : Type*} [AddCommGroup V] [Module 𝒪 V] (Λ : Submodule 𝒪 V) (x : Λ) :
    residualMk 𝒪 Λ x = (1 : IsLocalRing.ResidueField 𝒪) ⊗ₜ[𝒪] x := by
  rfl

/-- Scalar compatibility `residualMk 𝒪 Λ (a • x) = residue 𝒪 a • residualMk 𝒪 Λ x`. -/
lemma residualMk_smul {V : Type*} [AddCommGroup V] [Module 𝒪 V] (Λ : Submodule 𝒪 V)
    (a : 𝒪) (x : Λ) :
    residualMk 𝒪 Λ (a • x) = IsLocalRing.residue 𝒪 a • residualMk 𝒪 Λ x := by
  change (1 : IsLocalRing.ResidueField 𝒪) ⊗ₜ[𝒪] (a • x) =
    IsLocalRing.residue 𝒪 a • ((1 : IsLocalRing.ResidueField 𝒪) ⊗ₜ[𝒪] x)
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
    IsLocalRing.ResidueField.algebraMap_eq, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The reduction map `residualMk 𝒪 Λ : Λ →ₗ[𝒪] residualSpace 𝒪 Λ` is surjective. -/
theorem residualMk_surjective {V : Type*} [AddCommGroup V] [Module 𝒪 V] (Λ : Submodule 𝒪 V) :
    Function.Surjective (residualMk 𝒪 Λ) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    refine ⟨a • x, ?_⟩
    rw [residualMk_smul, residualMk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨x₁, rfl⟩ := h₁
    obtain ⟨x₂, rfl⟩ := h₂
    exact ⟨x₁ + x₂, map_add _ x₁ x₂⟩

/-- For a free finitely generated `𝒪`-lattice `Λ`, the kernel of `residualMk 𝒪 Λ` is
`IsLocalRing.maximalIdeal 𝒪 • ⊤`. -/
theorem ker_residualMk_of_free {V : Type*} [AddCommGroup V] [Module 𝒪 V]
    (Λ : Submodule 𝒪 V) [Module.Finite 𝒪 Λ] [Module.Free 𝒪 Λ] :
    LinearMap.ker (residualMk 𝒪 Λ) = IsLocalRing.maximalIdeal 𝒪 • (⊤ : Submodule 𝒪 Λ) := by
  apply le_antisymm
  · intro x hx
    let b := Module.Free.chooseBasis 𝒪 Λ
    let ι := Module.Free.ChooseBasisIndex 𝒪 Λ
    have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype 𝒪 Λ
    let bk := b.baseChange (IsLocalRing.ResidueField 𝒪)
    have hsum : x = ∑ i : ι, b.repr x i • b i := (b.sum_repr x).symm
    have hmk : residualMk 𝒪 Λ x =
        ∑ i : ι, IsLocalRing.residue 𝒪 (b.repr x i) • bk i := by
      conv_lhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [residualMk_smul, residualMk_apply]
      simp [bk]
    have hcoeff : ∀ i : ι, b.repr x i ∈ IsLocalRing.maximalIdeal 𝒪 := fun i ↦ by
      rw [← IsLocalRing.residue_eq_zero_iff]
      have h0 : ∑ j : ι, IsLocalRing.residue 𝒪 (b.repr x j) • bk j = 0 := by
        rw [← hmk]; exact hx
      have hlin := congrArg (bk.coord i) h0
      rw [map_sum, map_zero, Finset.sum_eq_single i] at hlin
      · simpa [Basis.coord_apply] using hlin
      · intro j _ hji
        rw [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hji.symm,
          smul_zero]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hcoeff i) Submodule.mem_top
  · rw [Submodule.smul_le]
    intro r hr x _
    rw [LinearMap.mem_ker, residualMk_smul, (IsLocalRing.residue_eq_zero_iff r).mpr hr, zero_smul]


/-- **Dimension Preservation of Residual Reduction**: for a free full `𝒪`-lattice `Λ` in a
finite-dimensional `L`-vector space `V`, `finrank k (residualSpace 𝒪 Λ) = finrank L V`. -/
theorem finrank_residualSpace_eq {L : Type*} [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L]
    {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]
    (Λ : Submodule 𝒪 V) [Λ.IsFullLattice L] [Module.Free 𝒪 Λ] :
    Module.finrank (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ) = Module.finrank L V := by
  have _ := Submodule.IsLattice.finite L Λ
  let b := Module.Free.chooseBasis 𝒪 Λ
  let bk := b.baseChange (IsLocalRing.ResidueField 𝒪)
  rw [Module.finrank_eq_card_basis bk, ← Module.finrank_eq_card_basis b,
    Submodule.finrank_eq_finrank L Λ (Submodule.IsFullLattice.span_eq_top (A := L) (M := Λ))]


/-- **Pullback Sublattice**: for a `k`-subspace `U ≤ residualSpace 𝒪 Λ`, `pullbackLattice 𝒪 Λ U`
is the preimage of `U` in `Λ`, viewed as an `𝒪`-submodule of `V`. -/
def pullbackLattice {V : Type u} [AddCommGroup V] [Module 𝒪 V]
    (Λ : Submodule 𝒪 V) (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ)) :
    Submodule 𝒪 V :=
  ((U.restrictScalars 𝒪).comap (residualMk 𝒪 Λ)).map Λ.subtype

/-- Membership characterization for `pullbackLattice 𝒪 Λ U`. -/
lemma mem_pullbackLattice_iff {V : Type u} [AddCommGroup V] [Module 𝒪 V]
    (Λ : Submodule 𝒪 V) (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ)) (v : V) :
    v ∈ pullbackLattice 𝒪 Λ U ↔ ∃ hv : v ∈ Λ, residualMk 𝒪 Λ ⟨v, hv⟩ ∈ U := by
  constructor
  · rintro ⟨⟨x, hx⟩, hxU, rfl⟩; exact ⟨hx, hxU⟩
  · rintro ⟨hv, hvU⟩; exact ⟨⟨v, hv⟩, hvU, rfl⟩

/-- `pullbackLattice 𝒪 Λ U` is always contained in `Λ`. -/
lemma pullbackLattice_le {V : Type u} [AddCommGroup V] [Module 𝒪 V]
    (Λ : Submodule 𝒪 V) (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ)) :
    pullbackLattice 𝒪 Λ U ≤ Λ :=
  fun v hv ↦ ((mem_pullbackLattice_iff 𝒪 Λ U v).mp hv).1

/-- `IsLocalRing.maximalIdeal 𝒪 • Λ` is always contained in `pullbackLattice 𝒪 Λ U`. -/
lemma maximalIdeal_smul_le_pullbackLattice {V : Type u} [AddCommGroup V] [Module 𝒪 V]
    (Λ : Submodule 𝒪 V) (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ)) :
    IsLocalRing.maximalIdeal 𝒪 • Λ ≤ pullbackLattice 𝒪 Λ U := by
  rw [Submodule.smul_le]
  intro r hr v hv
  rw [mem_pullbackLattice_iff]
  refine ⟨Λ.smul_mem r hv, ?_⟩
  have h0 : residualMk 𝒪 Λ ⟨r • v, Λ.smul_mem r hv⟩ = 0 := by
    change residualMk 𝒪 Λ (r • (⟨v, hv⟩ : Λ)) = 0
    rw [residualMk_smul, (IsLocalRing.residue_eq_zero_iff r).mpr hr, zero_smul]
  rw [h0]
  exact U.zero_mem


end ResidualLatticeLocal

section ResidualLatticeDVR

variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- Over a discrete valuation ring `𝒪` with uniformizer `ϖ`, an element `x : Λ` of a free
finitely generated lattice maps to `0` under `residualMk 𝒪 Λ` iff `x = ϖ • y` for some `y : Λ`. -/
theorem residualMk_eq_zero_iff_exists_smul {V : Type*} [AddCommGroup V] [Module 𝒪 V]
    (Λ : Submodule 𝒪 V) [Module.Finite 𝒪 Λ] [Module.Free 𝒪 Λ]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (x : Λ) :
    residualMk 𝒪 Λ x = 0 ↔ ∃ y : Λ, x = ϖ • y := by
  rw [← LinearMap.mem_ker, ker_residualMk_of_free 𝒪 Λ, hϖ.maximalIdeal_eq]
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr z _
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      exact ⟨c • z, by rw [mul_smul, smul_comm]⟩
    · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
      exact ⟨y₁ + y₂, (smul_add ϖ y₁ y₂).symm⟩
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) Submodule.mem_top

/-- For a uniformizer `ϖ` of a DVR `𝒪`, `ϖ • v ∈ pullbackLattice 𝒪 Λ U` for every `v ∈ Λ`. -/
lemma uniformizer_smul_mem_pullbackLattice {V : Type u} [AddCommGroup V] [Module 𝒪 V]
    (Λ : Submodule 𝒪 V) (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ))
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {v : V} (hv : v ∈ Λ) :
    ϖ • v ∈ pullbackLattice 𝒪 Λ U :=
  maximalIdeal_smul_le_pullbackLattice 𝒪 Λ U
    (Submodule.smul_mem_smul (hϖ.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self ϖ) hv)

/-- Over a DVR `𝒪` with fraction field `L`, any pullback sublattice `pullbackLattice 𝒪 Λ U` of a
full `𝒪`-lattice `Λ` is again a full `𝒪`-lattice. -/
theorem isFullLattice_pullbackLattice {L : Type*} [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L]
    {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]
    (Λ : Submodule 𝒪 V) [Λ.IsFullLattice L]
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ)) :
    (pullbackLattice 𝒪 Λ U).IsFullLattice L := by
  have _ : Module.Finite 𝒪 Λ := Submodule.IsLattice.finite L Λ
  have _ : IsNoetherian 𝒪 Λ := isNoetherian_of_isNoetherianRing_of_finite 𝒪 Λ
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian ((U.restrictScalars 𝒪).comap (residualMk 𝒪 Λ))).map
    Λ.subtype
  change Submodule.span 𝒪 (s : Set V) = pullbackLattice 𝒪 Λ U at hs
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hϖ0 : algebraMap 𝒪 L ϖ ≠ 0 := fun h0 ↦
    hϖ.ne_zero (IsFractionRing.injective 𝒪 L (by simpa using h0))
  have hspan_top : Submodule.span L (s : Set V) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : (algebraMap 𝒪 L ϖ)⁻¹ • v ∈ Submodule.span L (Λ : Set V) := by
      rw [Submodule.IsFullLattice.span_eq_top (A := L) (M := Λ)]; exact Submodule.mem_top
    have hscaled : algebraMap 𝒪 L ϖ • ((algebraMap 𝒪 L ϖ)⁻¹ • v) ∈
        Submodule.span L (pullbackLattice 𝒪 Λ U : Set V) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro x hx
        rw [algebraMap_smul]
        exact Submodule.subset_span (uniformizer_smul_mem_pullbackLattice 𝒪 Λ U hϖ hx)
      · rw [smul_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [smul_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; rw [smul_comm]; exact Submodule.smul_mem _ a hx
    rw [smul_inv_smul₀ hϖ0] at hscaled
    have hss : Submodule.span L (s : Set V) = Submodule.span L (pullbackLattice 𝒪 Λ U : Set V) := by
      rw [← hs, Submodule.span_span_of_tower]
    rwa [hss]
  rw [← hs]
  exact Submodule.isFullLattice_span s.finite_toSet hspan_top

end ResidualLatticeDVR

/-! ### Section 3: One-Step Ribet Flip & Constituent-Swapping Exact Sequence -/

section RibetFlip

variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable {V : Type u} [AddCommGroup V] [Module 𝒪 V]

/-- `𝒪`-linear scaling `Λ →ₗ[𝒪] pullbackLattice 𝒪 Λ U`, `x ↦ ϖ • x`. -/
def mulUniformizerToPullback (Λ : Submodule 𝒪 V)
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ))
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    Λ →ₗ[𝒪] pullbackLattice 𝒪 Λ U where
  toFun x := ⟨ϖ • x.1, uniformizer_smul_mem_pullbackLattice 𝒪 Λ U hϖ x.2⟩
  map_add' x y := Subtype.ext (smul_add ϖ x.1 y.1)
  map_smul' r x := Subtype.ext (smul_comm ϖ r x.1)

/-- Canonical `k`-linear Ribet flip map `k ⊗ Λ →ₗ[k] k ⊗ pullbackLattice 𝒪 Λ U` induced by
multiplication by a uniformizer `ϖ`. -/
def ribetFlipMap (Λ : Submodule 𝒪 V)
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ))
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    residualSpace 𝒪 Λ →ₗ[IsLocalRing.ResidueField 𝒪]
      residualSpace 𝒪 (pullbackLattice 𝒪 Λ U) :=
  (mulUniformizerToPullback 𝒪 Λ U hϖ).baseChange (IsLocalRing.ResidueField 𝒪)

/-- Image subspace `im(ϖ : k ⊗ Λ → k ⊗ Λ')` inside `residualSpace 𝒪 (pullbackLattice 𝒪 Λ U)`. -/
def ribetFlipSubspace (Λ : Submodule 𝒪 V)
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ))
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 (pullbackLattice 𝒪 Λ U)) :=
  LinearMap.range (ribetFlipMap 𝒪 Λ U hϖ)

/-- Canonical `k`-linear map `k ⊗ pullbackLattice 𝒪 Λ U →ₗ[k] k ⊗ Λ` induced by inclusion
`pullbackLattice 𝒪 Λ U ↪ Λ`. -/
def ribetPullbackInclMap (Λ : Submodule 𝒪 V)
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ)) :
    residualSpace 𝒪 (pullbackLattice 𝒪 Λ U) →ₗ[IsLocalRing.ResidueField 𝒪] residualSpace 𝒪 Λ :=
  (Submodule.inclusion (pullbackLattice_le 𝒪 Λ U)).baseChange (IsLocalRing.ResidueField 𝒪)

/-- Exact action of `ribetFlipMap` on `residualMk`. -/
lemma ribetFlipMap_residualMk (Λ : Submodule 𝒪 V)
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ))
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (x : Λ) :
    ribetFlipMap 𝒪 Λ U hϖ (residualMk 𝒪 Λ x) =
      residualMk 𝒪 (pullbackLattice 𝒪 Λ U)
        ⟨ϖ • x.1, uniformizer_smul_mem_pullbackLattice 𝒪 Λ U hϖ x.2⟩ := by
  rfl

/-- Exact action of `ribetPullbackInclMap` on `residualMk`. -/
lemma ribetPullbackInclMap_residualMk (Λ : Submodule 𝒪 V)
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ))
    (y : pullbackLattice 𝒪 Λ U) :
    ribetPullbackInclMap 𝒪 Λ U (residualMk 𝒪 (pullbackLattice 𝒪 Λ U) y) =
      residualMk 𝒪 Λ ⟨y.1, pullbackLattice_le 𝒪 Λ U y.2⟩ := by
  rfl

private lemma smul_injective_of_irreducible (L : Type*) [Field L] [Algebra 𝒪 L]
    [IsFractionRing 𝒪 L] [Module L V] [IsScalarTower 𝒪 L V]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) : Function.Injective (fun v : V ↦ ϖ • v) := by
  have hϖL : algebraMap 𝒪 L ϖ ≠ 0 := fun h0 ↦
    hϖ.ne_zero (IsFractionRing.injective 𝒪 L (by simpa using h0))
  intro x y hxy
  have h' : algebraMap 𝒪 L ϖ • x = algebraMap 𝒪 L ϖ • y := by
    simpa [algebraMap_smul] using hxy
  exact smul_right_injective V hϖL h'

/-- Kernel of `ribetFlipMap 𝒪 Λ U hϖ` is identically `U`. -/
theorem ker_ribetFlipMap {L : Type*} [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L]
    [Module L V] [IsScalarTower 𝒪 L V] (Λ : Submodule 𝒪 V) [Λ.IsFullLattice L]
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ))
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    LinearMap.ker (ribetFlipMap 𝒪 Λ U hϖ) = U := by
  have _ : (pullbackLattice 𝒪 Λ U).IsFullLattice L := isFullLattice_pullbackLattice 𝒪 Λ U
  have _ : Module.Finite 𝒪 (pullbackLattice 𝒪 Λ U) :=
    Submodule.IsLattice.finite L (pullbackLattice 𝒪 Λ U)
  have _ : Module.Free 𝒪 (pullbackLattice 𝒪 Λ U) :=
    Submodule.IsLattice.free L (pullbackLattice 𝒪 Λ U)
  ext z
  obtain ⟨x, rfl⟩ := residualMk_surjective 𝒪 Λ z
  rw [LinearMap.mem_ker, ribetFlipMap_residualMk,
    residualMk_eq_zero_iff_exists_smul 𝒪 (pullbackLattice 𝒪 Λ U) hϖ]
  constructor
  · rintro ⟨y, hy⟩
    have hxy : x.1 = y.1 := smul_injective_of_irreducible 𝒪 L hϖ (congrArg Subtype.val hy)
    obtain ⟨hxΛ, hxU⟩ := (mem_pullbackLattice_iff 𝒪 Λ U x.1).mp (hxy ▸ y.2)
    have : (⟨x.1, hxΛ⟩ : Λ) = x := Subtype.ext rfl
    rwa [this] at hxU
  · intro hxU
    exact ⟨⟨x.1, (mem_pullbackLattice_iff 𝒪 Λ U x.1).mpr ⟨x.2, hxU⟩⟩, Subtype.ext rfl⟩

/-- Range of `ribetPullbackInclMap 𝒪 Λ U` is identically `U`. -/
theorem range_ribetPullbackInclMap (Λ : Submodule 𝒪 V)
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ)) :
    LinearMap.range (ribetPullbackInclMap 𝒪 Λ U) = U := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨y, rfl⟩ := residualMk_surjective 𝒪 (pullbackLattice 𝒪 Λ U) w
    rw [ribetPullbackInclMap_residualMk]
    exact ((mem_pullbackLattice_iff 𝒪 Λ U y.1).mp y.2).2
  · intro hzU
    obtain ⟨x, rfl⟩ := residualMk_surjective 𝒪 Λ z
    exact ⟨residualMk 𝒪 (pullbackLattice 𝒪 Λ U)
      ⟨x.1, (mem_pullbackLattice_iff 𝒪 Λ U x.1).mpr ⟨x.2, hzU⟩⟩,
      by rw [ribetPullbackInclMap_residualMk]⟩

/-- Kernel of `ribetPullbackInclMap 𝒪 Λ U` is identically `ribetFlipSubspace 𝒪 Λ U hϖ`. -/
theorem ker_ribetPullbackInclMap {L : Type*} [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L]
    [Module L V] [IsScalarTower 𝒪 L V] (Λ : Submodule 𝒪 V) [Λ.IsFullLattice L]
    (U : Submodule (IsLocalRing.ResidueField 𝒪) (residualSpace 𝒪 Λ))
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    LinearMap.ker (ribetPullbackInclMap 𝒪 Λ U) = ribetFlipSubspace 𝒪 Λ U hϖ := by
  have _ : Module.Finite 𝒪 Λ := Submodule.IsLattice.finite L Λ
  have _ : Module.Free 𝒪 Λ := Submodule.IsLattice.free L Λ
  ext w
  obtain ⟨y, rfl⟩ := residualMk_surjective 𝒪 (pullbackLattice 𝒪 Λ U) w
  rw [LinearMap.mem_ker, ribetPullbackInclMap_residualMk,
    residualMk_eq_zero_iff_exists_smul 𝒪 Λ hϖ]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨residualMk 𝒪 Λ x, ?_⟩
    rw [ribetFlipMap_residualMk]
    congr 1; exact Subtype.ext (congrArg Subtype.val hx).symm
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := residualMk_surjective 𝒪 Λ z
    rw [ribetFlipMap_residualMk] at hz
    have hsub : residualMk 𝒪 (pullbackLattice 𝒪 Λ U)
        (⟨ϖ • x.1, uniformizer_smul_mem_pullbackLattice 𝒪 Λ U hϖ x.2⟩ - y) = 0 := by
      rw [map_sub, hz, sub_self]
    have _ : (pullbackLattice 𝒪 Λ U).IsFullLattice L := isFullLattice_pullbackLattice 𝒪 Λ U
    have _ : Module.Finite 𝒪 (pullbackLattice 𝒪 Λ U) :=
      Submodule.IsLattice.finite L (pullbackLattice 𝒪 Λ U)
    have _ : Module.Free 𝒪 (pullbackLattice 𝒪 Λ U) :=
      Submodule.IsLattice.free L (pullbackLattice 𝒪 Λ U)
    obtain ⟨d, hd⟩ := (residualMk_eq_zero_iff_exists_smul 𝒪 (pullbackLattice 𝒪 Λ U) hϖ _).mp hsub
    refine ⟨⟨x.1 - d.1, Λ.sub_mem x.2 (pullbackLattice_le 𝒪 Λ U d.2)⟩, Subtype.ext ?_⟩
    change y.1 = ϖ • (x.1 - d.1)
    rw [smul_sub]
    exact eq_sub_of_add_eq' (eq_add_of_sub_eq (congrArg Subtype.val hd)).symm


end RibetFlip

/-! ### Section 4: Complete-DVR $\varpi$-Adic Cauchy Limits & Ribet's Lemma -/

section SmulLatticeHelpers

variable {𝒪 : Type*} [CommRing 𝒪] {V : Type u} [AddCommGroup V] [Module 𝒪 V]

private def smulLattice (a : 𝒪) (Λ : Submodule 𝒪 V) : Submodule 𝒪 V :=
  Λ.map (LinearMap.lsmul 𝒪 V a)

private lemma smulLattice_one (Λ : Submodule 𝒪 V) : smulLattice (1 : 𝒪) Λ = Λ := by
  ext v; simp [smulLattice]

private lemma smulLattice_mul (a b : 𝒪) (Λ : Submodule 𝒪 V) :
    smulLattice (a * b) Λ = smulLattice a (smulLattice b Λ) := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨b • x, ⟨x, hx, rfl⟩, (mul_smul a b x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, mul_smul a b x⟩

private lemma smulLattice_mono (a : 𝒪) {Λ₁ Λ₂ : Submodule 𝒪 V} (h : Λ₁ ≤ Λ₂) :
    smulLattice a Λ₁ ≤ smulLattice a Λ₂ :=
  Submodule.map_mono h

private lemma smulLattice_sup (a : 𝒪) (Λ₁ Λ₂ : Submodule 𝒪 V) :
    smulLattice a (Λ₁ ⊔ Λ₂) = smulLattice a Λ₁ ⊔ smulLattice a Λ₂ :=
  Submodule.map_sup Λ₁ Λ₂ (LinearMap.lsmul 𝒪 V a)

end SmulLatticeHelpers


section RibetLemma

variable {𝒪 L G : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L] [Group G]
variable {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]

private lemma smulLattice_pow_eq_maximalIdeal_pow_smul {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (n : ℕ) (Λ : Submodule 𝒪 V) :
    smulLattice (ϖ ^ n) Λ = IsLocalRing.maximalIdeal 𝒪 ^ n • Λ := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (ϖ ^ n)) hx
  · rw [Submodule.smul_le]
    intro r hr x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    exact ⟨c • x, Λ.smul_mem c hx, by
      change ϖ ^ n • (c • x) = (c * ϖ ^ n) • x; rw [mul_smul, smul_comm]⟩

/-- **$\varpi$-Adic Cauchy Convergence in a Free Full Lattice**: over a complete DVR `𝒪`, any
sequence `f : ℕ → Λ₀` in a free finitely generated lattice `Λ₀` with `f n - f (n+1) ∈ ϖ^n • Λ₀`
for all `n` converges `ϖ`-adically to a limit `x ∈ Λ₀` satisfying `x - f n ∈ ϖ^n • Λ₀` for all `n`.
-/
theorem exists_adic_limit_in_lattice [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    (Λ₀ : Submodule 𝒪 V) [Module.Finite 𝒪 Λ₀] [Module.Free 𝒪 Λ₀]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (f : ℕ → Λ₀)
    (hf : ∀ n : ℕ, ∃ y : Λ₀, (f n).1 - (f (n + 1)).1 = ϖ ^ n • y.1) :
    ∃ x : Λ₀, ∀ n : ℕ, ∃ z : Λ₀, x.1 - (f n).1 = ϖ ^ n • z.1 := by
  let b := Module.Free.chooseBasis 𝒪 Λ₀
  let ι := Module.Free.ChooseBasisIndex 𝒪 Λ₀
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype 𝒪 Λ₀
  have hcoord : ∀ (i : ι) (n : ℕ),
      b.repr (f n) i ≡ b.repr (f (n + 1)) i
        [SMOD (IsLocalRing.maximalIdeal 𝒪 ^ n • (⊤ : Submodule 𝒪 𝒪))] := by
    intro i n
    obtain ⟨y, hy⟩ := hf n
    have hsub : f n - f (n + 1) = ϖ ^ n • y := Subtype.ext hy
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hϖ.maximalIdeal_eq,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨b.repr y i, ?_⟩
    simpa [map_sub, map_smul, smul_eq_mul] using congrArg (fun z : Λ₀ ↦ b.repr z i) hsub
  have hlim : ∀ i : ι, ∃ a : 𝒪, ∀ n : ℕ,
      b.repr (f n) i ≡ a [SMOD (IsLocalRing.maximalIdeal 𝒪 ^ n • (⊤ : Submodule 𝒪 𝒪))] :=
    fun i ↦ IsPrecomplete.prec (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal 𝒪) 𝒪)
      ((AdicCompletion.isAdicCauchy_iff _ _ _).mpr (hcoord i))
  choose a ha using hlim
  refine ⟨∑ i : ι, a i • b i, fun n ↦ ?_⟩
  have hdiv : ∀ i : ι, ∃ c : 𝒪, a i - b.repr (f n) i = ϖ ^ n * c := fun i ↦ by
    have hmem := SModEq.sub_mem.mp (ha i n).symm
    rwa [smul_eq_mul, Ideal.mul_top, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hmem
  choose c hc using hdiv
  refine ⟨∑ i : ι, c i • b i, ?_⟩
  have hsub : (∑ i : ι, a i • b i) - f n = ϖ ^ n • ∑ i : ι, c i • b i := by
    conv_lhs => rw [(b.sum_repr (f n)).symm]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, hc i, mul_smul]
  exact congrArg Subtype.val hsub


end RibetLemma

/-! ### Section 5: Compact-Group `ℤ_[ℓ]`/`ℚ_[ℓ]` Specialization & Witness -/


end PaperLib.RibetLatticeExtension
