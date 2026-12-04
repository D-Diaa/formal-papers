module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P1.ArchSector
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P1.IdeleNormOne
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P1.SmoothLogMap
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

/-!
# Fundamental Domain for the Multiplicative Action of `Kˣ` on `GL₁(𝔸_K)¹`

This module assembles the construction and full fundamental-domain theory for the left translation
action of a number field's multiplicative group `Kˣ` on the norm-one idele group
`GL₁(𝔸_K)¹ = normOneIdeles K`.

The theory proceeds in five stages (re-exported from the submodules under
`PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P1`):

1. **Archimedean norm and logarithm (`InfiniteUnits`)**: the archimedean idele norm
   `infiniteNorm K : (InfiniteAdeleRing K)ˣ →* ℝ≥0ˣ`, its closed norm-one kernel
   `infiniteNormOne K`, the surjective proper continuous homomorphism
   `logMapFun K : (InfiniteAdeleRing K)ˣ → (InfinitePlace K → ℝ)` with continuous exponential
   section `expSectionFun K`, the trace-zero hyperplane `logHyperplane K`, and the topological
   group isomorphism `logKerEquiv K : logKer K ≃ₜ* CompactLogKernel K` identifying `ker L` with
   `(μ₂)^{r₁} × U(1)^{r₂}`.
2. **Smooth Lie group structure and submersion (`SmoothLogMap`)**: the `C^ω` Lie group structure on
   `(InfiniteAdeleRing K)ˣ` and its embedded compact Lie subgroup `logKer K`, the `C^ω` Lie group
   diffeomorphism `logKerDiffeomorph K`, and the proper `C^ω` submersion property
   `isProperMap_and_isSubmersion_logMapFun`.
3. **Regulator lattice and fundamental parallelotope (`Regulator`)**: the regulator homomorphism
   `regulatorHom K : Additive (𝓞 K)ˣ →+ logHyperplane K`, discreteness, closedness, and
   cocompactness of `regSubgroup K`, identification of its kernel with the finite cyclic torsion
   subgroup `NumberField.Units.torsion K`, finite generation and rank `r₁ + r₂ - 1` of
   `(𝓞 K)ˣ ⧸ torsion K`, and relative compactness, nonempty interior, disjoint tiling, and
   measurability of the fundamental parallelotope `logParallelotopeOf b`.
4. **Archimedean angular sectors and `E₀` (`ArchSector`)**: the half-open sector `archSectorSet v₀`
   selecting `arg(ι_{v₀}(g_{v₀})) ∈ [0, 2π / w_K)` (reducing to positive real coordinates when `v₀`
   is real and `w_K = 2`, and polar angle in `[0, 2π / w_K)` when `v₀` is complex), its open
   interior `archSectorOpen v₀`, and the archimedean fundamental domain
   `archFundamentalDomainOf b v₀ ⊆ infiniteNormOne K` for the diagonal action of `(𝓞 K)ˣ`.
5. **Norm-one ideles and idelic lifting (`IdeleNormOne`)**: the topological splitting
   `ideleProdEquiv K`, compactness and openness of `FiniteAdeleRing.integralUnits (𝓞 K) K`, the
   open group embedding `mkNormOneIdele K`, surjectivity of
   `ideleNormOneToClassGroup K : normOneIdeles K →* ClassGroup (𝓞 K)` with normalized ideal class
   representatives `classRep K`, and general lifting from archimedean to idelic fundamental domains.

Combining these components defines the idelic fundamental domain
`idelicFundamentalDomainOf b v₀ g := ⋃ c, g c · (E₀ × 𝒪̂_Kˣ) ⊆ normOneIdeles K` (and its canonical
specialization `idelicFundamentalDomain K v₀`), which is relatively compact, has nonempty interior,
is Borel measurable, covers `normOneIdeles K` disjointly under left translation by `Kˣ`, forms a
`MeasureTheory.IsFundamentalDomain` for `principalNormOneSubgroup K`, and maps bijectively onto the
norm-one idele class group `IdeleClassGroup.normOne K`.

## Main definitions

* `NumberField.AdelicAnalysis.logAmbientEquivFin`: continuous `ℝ`-linear isomorphism
  `(InfinitePlace K → ℝ) ≃L[ℝ] (Fin (r₁ + r₂) → ℝ)`.
* `NumberField.AdelicAnalysis.idelicFundamentalBlockOf`,
  `NumberField.AdelicAnalysis.idelicFundamentalBlock`: the product block `E₀ × 𝒪̂_Kˣ` inside
  `normOneIdeles K`.
* `NumberField.AdelicAnalysis.idelicFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.idelicFundamentalDomain`: the idelic fundamental domain
  `E_K¹ ⊆ normOneIdeles K`.

## Main results

* `NumberField.AdelicAnalysis.isCompact_closure_idelicFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.isCompact_closure_idelicFundamentalDomain`,
  `NumberField.AdelicAnalysis.isCompact_closure_coe_idelicFundamentalDomain`: relative compactness
  of `E_K¹` in `normOneIdeles K` and in `IdeleGroup (𝓞 K) K`.
* `NumberField.AdelicAnalysis.nonempty_interior_idelicFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.nonempty_interior_idelicFundamentalDomain`: `E_K¹` has nonempty
  interior in `normOneIdeles K`.
* `NumberField.AdelicAnalysis.existsUnique_principal_mul_mem_idelicFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.principal_mul_idelicFundamentalDomain`,
  `NumberField.AdelicAnalysis.iUnion_principal_mul_idelicFundamentalDomain`,
  `NumberField.AdelicAnalysis.disjoint_principal_mul_idelicFundamentalDomain`,
  `NumberField.AdelicAnalysis.pairwise_disjoint_principal_mul_idelicFundamentalDomain`: exact
  covering and disjointness under the left translation action of `Kˣ`.
* `NumberField.AdelicAnalysis.measurableSet_idelicFundamentalDomain`,
  `NumberField.AdelicAnalysis.isFundamentalDomain_idelicFundamentalDomain`: Borel measurability and
  measure-theoretic fundamental-domain property.
* `NumberField.AdelicAnalysis.bijective_normOneQuotientMap_restrict_idelicFundamentalDomain`: the
  quotient map `GL₁(𝔸_K)¹ → C_K¹` restricts to a bijection on `E_K¹`.
* `NumberField.AdelicAnalysis.exists_idelicFundamentalDomain`: existential summary theorem for any
  number field `K`.
* `NumberField.AdelicAnalysis.rat_idelicFundamentalDomain_witness` and
  `NumberField.AdelicAnalysis.cyclotomicFive_idelicFundamentalDomain_witness`: concrete witnesses
  exercising both the real-place (`ℚ`) and totally complex positive-unit-rank
  (`CyclotomicField 5 ℚ`) regimes.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16 and Chapter XV.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §7 and Chapter VI, §1.
* A. Weil, *Basic Number Theory*, Chapter IV, §§3–4.
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace Set Topology

namespace NumberField.AdelicAnalysis

section CoordinateIsomorphism

variable (K : Type*) [Field K] [NumberField K]

/-- Choosing an enumeration of the `r₁ + r₂` archimedean places induces a continuous `ℝ`-linear
isomorphism `(InfinitePlace K → ℝ) ≃L[ℝ] (Fin (r₁ + r₂) → ℝ)`. -/
def logAmbientEquivFin :
    (InfinitePlace K → ℝ) ≃L[ℝ]
      (Fin (NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K) → ℝ) :=
  let e : InfinitePlace K ≃
      Fin (NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K) :=
    (Fintype.equivFin (InfinitePlace K)).trans
      (finCongr (NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K))
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) e

end CoordinateIsomorphism

section IdelicFundamentalDomain

variable {K : Type*} [Field K] [NumberField K]

/-- The archimedean-integral idelic block `E₀ × 𝒪̂_Kˣ` inside `normOneIdeles K` associated to a
`ℤ`-basis `b` of `Additive ((𝓞 K)ˣ ⧸ torsion K)` and an archimedean place `v₀`. -/
def idelicFundamentalBlockOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) : Set (normOneIdeles K) :=
  idelicBlock (archFundamentalDomainOf b v₀)

variable (K) in
/-- The canonical archimedean-integral idelic block `E₀ × 𝒪̂_Kˣ` inside `normOneIdeles K` for a
chosen archimedean place `v₀`. -/
def idelicFundamentalBlock (v₀ : InfinitePlace K) : Set (normOneIdeles K) :=
  idelicFundamentalBlockOf (NumberField.Units.basisModTorsion K) v₀

/-- The idelic fundamental domain `E_K¹ = ⋃ c, g c · (E₀ × 𝒪̂_Kˣ)` in `normOneIdeles K` determined
by a `ℤ`-basis `b` of `Additive ((𝓞 K)ˣ ⧸ torsion K)`, an archimedean place `v₀`, and ideal class
representatives `g : ClassGroup (𝓞 K) → normOneIdeles K`. -/
def idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) (g : ClassGroup (𝓞 K) → normOneIdeles K) : Set (normOneIdeles K) :=
  idelicDomainOf (archFundamentalDomainOf b v₀) g

variable (K) in
/-- The canonical idelic fundamental domain `E_K¹ ⊆ normOneIdeles K` associated to an archimedean
place `v₀`, Mathlib's fundamental unit basis `NumberField.Units.basisModTorsion K`, and the
normalized ideal class representatives `classRep K`. -/
def idelicFundamentalDomain (v₀ : InfinitePlace K) : Set (normOneIdeles K) :=
  idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀ (classRep K)

/-- Membership criterion for `idelicFundamentalDomainOf b v₀ g`. -/
theorem mem_idelicFundamentalDomainOf_iff
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) (g : ClassGroup (𝓞 K) → normOneIdeles K) {x : normOneIdeles K} :
    x ∈ idelicFundamentalDomainOf b v₀ g ↔
      ∃ c : ClassGroup (𝓞 K), ∃ y ∈ idelicFundamentalBlockOf b v₀, g c * y = x :=
  mem_idelicDomainOf_iff

/-- Membership criterion for `idelicFundamentalDomain K v₀`. -/
theorem mem_idelicFundamentalDomain_iff (v₀ : InfinitePlace K) {x : normOneIdeles K} :
    x ∈ idelicFundamentalDomain K v₀ ↔
      ∃ c : ClassGroup (𝓞 K), ∃ y ∈ idelicFundamentalBlock K v₀, classRep K c * y = x :=
  mem_idelicFundamentalDomainOf_iff (NumberField.Units.basisModTorsion K) v₀ (classRep K)

/-- If `g 1 = 1`, then the identity norm-one idele belongs to `idelicFundamentalDomainOf b v₀ g`. -/
theorem one_mem_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {g : ClassGroup (𝓞 K) → normOneIdeles K} (hg1 : g 1 = 1) :
    (1 : normOneIdeles K) ∈ idelicFundamentalDomainOf b v₀ g :=
  one_mem_idelicDomainOf (one_mem_archFundamentalDomainOf b v₀) hg1

/-- The identity norm-one idele belongs to `idelicFundamentalDomain K v₀`. -/
theorem one_mem_idelicFundamentalDomain (v₀ : InfinitePlace K) :
    (1 : normOneIdeles K) ∈ idelicFundamentalDomain K v₀ :=
  one_mem_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀ classRep_one

/-- `idelicFundamentalDomainOf b v₀ g` is relatively compact in `normOneIdeles K`. -/
theorem isCompact_closure_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) (g : ClassGroup (𝓞 K) → normOneIdeles K) :
    IsCompact (closure (idelicFundamentalDomainOf b v₀ g)) :=
  isCompact_closure_idelicDomainOf g (isCompact_closure_archFundamentalDomainOf b v₀)

/-- `idelicFundamentalDomain K v₀` is relatively compact in `normOneIdeles K`. -/
theorem isCompact_closure_idelicFundamentalDomain (v₀ : InfinitePlace K) :
    IsCompact (closure (idelicFundamentalDomain K v₀)) :=
  isCompact_closure_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀ (classRep K)

/-- The image of `idelicFundamentalDomainOf b v₀ g` in `IdeleGroup (𝓞 K) K` is relatively
compact. -/
theorem isCompact_closure_coe_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) (g : ClassGroup (𝓞 K) → normOneIdeles K) :
    IsCompact (closure ((Subtype.val : normOneIdeles K → IdeleGroup (𝓞 K) K) ''
      idelicFundamentalDomainOf b v₀ g)) :=
  isCompact_closure_coe_idelicDomainOf g (isCompact_closure_archFundamentalDomainOf b v₀)

/-- The image of `idelicFundamentalDomain K v₀` in `IdeleGroup (𝓞 K) K` is relatively compact. -/
theorem isCompact_closure_coe_idelicFundamentalDomain (v₀ : InfinitePlace K) :
    IsCompact (closure ((Subtype.val : normOneIdeles K → IdeleGroup (𝓞 K) K) ''
      idelicFundamentalDomain K v₀)) :=
  isCompact_closure_coe_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀
    (classRep K)

/-- `idelicFundamentalDomainOf b v₀ g` has nonempty interior in `normOneIdeles K`. -/
theorem nonempty_interior_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) (g : ClassGroup (𝓞 K) → normOneIdeles K) :
    (interior (idelicFundamentalDomainOf b v₀ g)).Nonempty :=
  nonempty_interior_idelicDomainOf g (nonempty_interior_archFundamentalDomainOf b v₀)

/-- `idelicFundamentalDomain K v₀` has nonempty interior in `normOneIdeles K`. -/
theorem nonempty_interior_idelicFundamentalDomain (v₀ : InfinitePlace K) :
    (interior (idelicFundamentalDomain K v₀)).Nonempty :=
  nonempty_interior_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀ (classRep K)

/-- Every norm-one idele admits a unique `ξ : Kˣ` translating it into
`idelicFundamentalDomainOf b v₀ g`. -/
theorem existsUnique_principal_mul_mem_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c)
    (x : normOneIdeles K) :
    ∃! ξ : Kˣ, principalNormOneEmbedding K ξ * x ∈ idelicFundamentalDomainOf b v₀ g := by
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_principal_mul_mem_idelicDomainOf
    (existsUnique_unit_mul_mem_archFundamentalDomainOf b v₀) hg x
  obtain ⟨ξ, hξ⟩ := mem_principalNormOneSubgroup_iff.mp γ.2
  refine ⟨ξ, ?_, fun ξ' hξ' ↦ ?_⟩
  · change principalNormOneEmbedding K ξ * x ∈ idelicDomainOf (archFundamentalDomainOf b v₀) g
    rwa [hξ]
  · let γ' : principalNormOneSubgroup K :=
      ⟨principalNormOneEmbedding K ξ', mem_principalNormOneSubgroup_iff.mpr ⟨ξ', rfl⟩⟩
    have heq : γ' = γ := huniq γ' hξ'
    exact principalNormOneEmbedding_injective ((congrArg Subtype.val heq).trans hξ.symm)

/-- Every norm-one idele admits a unique `ξ : Kˣ` translating it into
`idelicFundamentalDomain K v₀`. -/
theorem existsUnique_principal_mul_mem_idelicFundamentalDomain
    (v₀ : InfinitePlace K) (x : normOneIdeles K) :
    ∃! ξ : Kˣ, principalNormOneEmbedding K ξ * x ∈ idelicFundamentalDomain K v₀ :=
  existsUnique_principal_mul_mem_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀
    ideleNormOneToClassGroup_classRep x

/-- Every norm-one idele decomposes as `principalNormOneEmbedding K ξ * e` for some `ξ : Kˣ` and
`e ∈ idelicFundamentalDomainOf b v₀ g`. -/
theorem principal_mul_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c)
    (x : normOneIdeles K) :
    ∃ ξ : Kˣ, ∃ e ∈ idelicFundamentalDomainOf b v₀ g, principalNormOneEmbedding K ξ * e = x := by
  obtain ⟨ξ, hξ, _⟩ := existsUnique_principal_mul_mem_idelicFundamentalDomainOf b v₀ hg x
  exact ⟨ξ⁻¹, principalNormOneEmbedding K ξ * x, hξ, by rw [map_inv, inv_mul_cancel_left]⟩

/-- Every norm-one idele decomposes as `principalNormOneEmbedding K ξ * e` for some `ξ : Kˣ` and
`e ∈ idelicFundamentalDomain K v₀`. -/
theorem principal_mul_idelicFundamentalDomain (v₀ : InfinitePlace K) (x : normOneIdeles K) :
    ∃ ξ : Kˣ, ∃ e ∈ idelicFundamentalDomain K v₀, principalNormOneEmbedding K ξ * e = x :=
  principal_mul_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀
    ideleNormOneToClassGroup_classRep x

/-- The left `Kˣ`-translates of `idelicFundamentalDomainOf b v₀ g` cover `normOneIdeles K`. -/
theorem iUnion_principal_mul_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c) :
    (⋃ ξ : Kˣ, (principalNormOneEmbedding K ξ * ·) '' idelicFundamentalDomainOf b v₀ g) =
      Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  exact principal_mul_idelicFundamentalDomainOf b v₀ hg x

/-- The left `Kˣ`-translates of `idelicFundamentalDomain K v₀` cover `normOneIdeles K`. -/
theorem iUnion_principal_mul_idelicFundamentalDomain (v₀ : InfinitePlace K) :
    (⋃ ξ : Kˣ, (principalNormOneEmbedding K ξ * ·) '' idelicFundamentalDomain K v₀) = Set.univ :=
  iUnion_principal_mul_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀
    ideleNormOneToClassGroup_classRep

/-- For every `ξ ∈ Kˣ \ {1}`, the translate `ξ · E_K¹` is disjoint from `E_K¹`. -/
theorem disjoint_principal_mul_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c)
    {ξ : Kˣ} (hξ : ξ ≠ 1) :
    Disjoint ((principalNormOneEmbedding K ξ * ·) '' idelicFundamentalDomainOf b v₀ g)
      (idelicFundamentalDomainOf b v₀ g) :=
  disjoint_principal_mul_idelicDomainOf (existsUnique_unit_mul_mem_archFundamentalDomainOf b v₀) hg
    (mem_principalNormOneSubgroup_iff.mpr ⟨ξ, rfl⟩)
    (fun h ↦ hξ (principalNormOneEmbedding_injective (h.trans (map_one _).symm)))

/-- For every `ξ ∈ Kˣ \ {1}`, the translate `ξ · E_K¹` is disjoint from `E_K¹`. -/
theorem disjoint_principal_mul_idelicFundamentalDomain (v₀ : InfinitePlace K)
    {ξ : Kˣ} (hξ : ξ ≠ 1) :
    Disjoint ((principalNormOneEmbedding K ξ * ·) '' idelicFundamentalDomain K v₀)
      (idelicFundamentalDomain K v₀) :=
  disjoint_principal_mul_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀
    ideleNormOneToClassGroup_classRep hξ

/-- Distinct `Kˣ`-translates of `idelicFundamentalDomainOf b v₀ g` are pairwise disjoint. -/
theorem pairwise_disjoint_principal_mul_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c) :
    Pairwise fun ξ₁ ξ₂ : Kˣ ↦
      Disjoint ((principalNormOneEmbedding K ξ₁ * ·) '' idelicFundamentalDomainOf b v₀ g)
        ((principalNormOneEmbedding K ξ₂ * ·) '' idelicFundamentalDomainOf b v₀ g) := by
  intro ξ₁ ξ₂ hne
  let γ₁ : principalNormOneSubgroup K :=
    ⟨principalNormOneEmbedding K ξ₁, mem_principalNormOneSubgroup_iff.mpr ⟨ξ₁, rfl⟩⟩
  let γ₂ : principalNormOneSubgroup K :=
    ⟨principalNormOneEmbedding K ξ₂, mem_principalNormOneSubgroup_iff.mpr ⟨ξ₂, rfl⟩⟩
  exact pairwise_disjoint_principal_mul_idelicDomainOf
    (existsUnique_unit_mul_mem_archFundamentalDomainOf b v₀) hg
    (i := γ₁) (j := γ₂) fun h ↦ hne (principalNormOneEmbedding_injective (congrArg Subtype.val h))

/-- Distinct `Kˣ`-translates of `idelicFundamentalDomain K v₀` are pairwise disjoint. -/
theorem pairwise_disjoint_principal_mul_idelicFundamentalDomain (v₀ : InfinitePlace K) :
    Pairwise fun ξ₁ ξ₂ : Kˣ ↦
      Disjoint ((principalNormOneEmbedding K ξ₁ * ·) '' idelicFundamentalDomain K v₀)
        ((principalNormOneEmbedding K ξ₂ * ·) '' idelicFundamentalDomain K v₀) :=
  pairwise_disjoint_principal_mul_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀
    ideleNormOneToClassGroup_classRep

/-- `idelicFundamentalDomainOf b v₀ g` is Borel measurable in `normOneIdeles K`. -/
theorem measurableSet_idelicFundamentalDomainOf
    [MeasurableSpace (normOneIdeles K)] [BorelSpace (normOneIdeles K)]
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) (g : ClassGroup (𝓞 K) → normOneIdeles K) :
    MeasurableSet (idelicFundamentalDomainOf b v₀ g) := by
  let _ : MeasurableSpace (infiniteNormOne K) := borel (infiniteNormOne K)
  have _ : BorelSpace (infiniteNormOne K) := ⟨rfl⟩
  exact measurableSet_idelicDomainOf g (measurableSet_archFundamentalDomainOf b v₀)

/-- `idelicFundamentalDomain K v₀` is Borel measurable in `normOneIdeles K`. -/
theorem measurableSet_idelicFundamentalDomain
    [MeasurableSpace (normOneIdeles K)] [BorelSpace (normOneIdeles K)]
    (v₀ : InfinitePlace K) :
    MeasurableSet (idelicFundamentalDomain K v₀) :=
  measurableSet_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀ (classRep K)

/-- `idelicFundamentalDomainOf b v₀ g` is a measure-theoretic fundamental domain for the left
action of `principalNormOneSubgroup K` on `normOneIdeles K` with respect to any measure `μ`. -/
theorem isFundamentalDomain_idelicFundamentalDomainOf
    [MeasurableSpace (normOneIdeles K)] [BorelSpace (normOneIdeles K)]
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c)
    (μ : Measure (normOneIdeles K)) :
    IsFundamentalDomain (principalNormOneSubgroup K) (idelicFundamentalDomainOf b v₀ g) μ := by
  let _ : MeasurableSpace (infiniteNormOne K) := borel (infiniteNormOne K)
  have _ : BorelSpace (infiniteNormOne K) := ⟨rfl⟩
  exact isFundamentalDomain_idelicDomainOf (measurableSet_archFundamentalDomainOf b v₀)
    (existsUnique_unit_mul_mem_archFundamentalDomainOf b v₀) hg μ

/-- `idelicFundamentalDomain K v₀` is a measure-theoretic fundamental domain for the left action of
`principalNormOneSubgroup K` on `normOneIdeles K` with respect to any measure `μ`. -/
theorem isFundamentalDomain_idelicFundamentalDomain
    [MeasurableSpace (normOneIdeles K)] [BorelSpace (normOneIdeles K)]
    (v₀ : InfinitePlace K) (μ : Measure (normOneIdeles K)) :
    IsFundamentalDomain (principalNormOneSubgroup K) (idelicFundamentalDomain K v₀) μ :=
  isFundamentalDomain_idelicFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀
    ideleNormOneToClassGroup_classRep μ

/-- The quotient map `GL₁(𝔸_K)¹ → C_K¹` restricts to a bijection from
`idelicFundamentalDomainOf b v₀ g` onto `IdeleClassGroup.normOne K`. -/
theorem bijective_normOneQuotientMap_restrict_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c) :
    Function.Bijective
      ((idelicFundamentalDomainOf b v₀ g).domRestrict (normOneQuotientMap K)) :=
  bijective_normOneQuotientMap_restrict_idelicDomainOf
    (existsUnique_unit_mul_mem_archFundamentalDomainOf b v₀) hg

/-- The quotient map `GL₁(𝔸_K)¹ → C_K¹` restricts to a bijection from
`idelicFundamentalDomain K v₀` onto `IdeleClassGroup.normOne K`. -/
theorem bijective_normOneQuotientMap_restrict_idelicFundamentalDomain (v₀ : InfinitePlace K) :
    Function.Bijective ((idelicFundamentalDomain K v₀).domRestrict (normOneQuotientMap K)) :=
  bijective_normOneQuotientMap_restrict_idelicFundamentalDomainOf
    (NumberField.Units.basisModTorsion K) v₀ ideleNormOneToClassGroup_classRep

variable (K) in
/-- Every number field `K` admits a relatively compact subset `E ⊆ normOneIdeles K` with nonempty
interior whose left `Kˣ`-translates cover `normOneIdeles K` and are disjoint from `E` for every
`ξ ∈ Kˣ \ {1}`. -/
theorem exists_idelicFundamentalDomain :
    ∃ E : Set (normOneIdeles K),
      IsCompact (closure E) ∧
      (interior E).Nonempty ∧
      (⋃ ξ : Kˣ, (principalNormOneEmbedding K ξ * ·) '' E) = Set.univ ∧
      (∀ ξ : Kˣ, ξ ≠ 1 → Disjoint ((principalNormOneEmbedding K ξ * ·) '' E) E) := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact ⟨idelicFundamentalDomain K v₀,
    isCompact_closure_idelicFundamentalDomain v₀,
    nonempty_interior_idelicFundamentalDomain v₀,
    iUnion_principal_mul_idelicFundamentalDomain v₀,
    fun _ hξ ↦ disjoint_principal_mul_idelicFundamentalDomain v₀ hξ⟩

end IdelicFundamentalDomain

section ConcreteWitnesses

/-- Concrete real-place witness on `ℚ`: at the real infinite place `Rat.infinitePlace`, the
torsion order is `2`, the canonical idelic fundamental domain contains `1`, is relatively compact
with nonempty interior, and tiles `GL₁(𝔸_ℚ)¹` disjointly under left translation by `ℚˣ`. -/
theorem rat_idelicFundamentalDomain_witness :
    let v₀ : InfinitePlace ℚ := Rat.infinitePlace
    v₀.IsReal ∧
    NumberField.Units.torsionOrder ℚ = 2 ∧
    (1 : normOneIdeles ℚ) ∈ idelicFundamentalDomain ℚ v₀ ∧
    IsCompact (closure (idelicFundamentalDomain ℚ v₀)) ∧
    (interior (idelicFundamentalDomain ℚ v₀)).Nonempty ∧
    (⋃ ξ : ℚˣ, (principalNormOneEmbedding ℚ ξ * ·) '' idelicFundamentalDomain ℚ v₀) = Set.univ ∧
    (∀ ξ : ℚˣ, ξ ≠ 1 →
      Disjoint ((principalNormOneEmbedding ℚ ξ * ·) '' idelicFundamentalDomain ℚ v₀)
        (idelicFundamentalDomain ℚ v₀)) := by
  intro v₀
  have hv₀ : v₀.IsReal := Rat.isReal_infinitePlace
  exact ⟨hv₀,
    torsionOrder_eq_two_of_isReal hv₀,
    one_mem_idelicFundamentalDomain v₀,
    isCompact_closure_idelicFundamentalDomain v₀,
    nonempty_interior_idelicFundamentalDomain v₀,
    iUnion_principal_mul_idelicFundamentalDomain v₀,
    fun _ hξ ↦ disjoint_principal_mul_idelicFundamentalDomain v₀ hξ⟩

/-- Concrete totally complex, positive-unit-rank witness on `CyclotomicField 5 ℚ`: every infinite
place `v₀` is complex, the unit rank is `1`, the torsion order is divisible by `5` (hence `> 2`),
and `idelicFundamentalDomain (CyclotomicField 5 ℚ) v₀` is a relatively compact fundamental domain
with nonempty interior tiling `GL₁(𝔸_K)¹` disjointly under `Kˣ`. -/
theorem cyclotomicFive_idelicFundamentalDomain_witness
    (v₀ : InfinitePlace (CyclotomicField 5 ℚ)) :
    v₀.IsComplex ∧
    NumberField.Units.rank (CyclotomicField 5 ℚ) = 1 ∧
    5 ∣ NumberField.Units.torsionOrder (CyclotomicField 5 ℚ) ∧
    (1 : normOneIdeles (CyclotomicField 5 ℚ)) ∈
      idelicFundamentalDomain (CyclotomicField 5 ℚ) v₀ ∧
    IsCompact (closure (idelicFundamentalDomain (CyclotomicField 5 ℚ) v₀)) ∧
    (interior (idelicFundamentalDomain (CyclotomicField 5 ℚ) v₀)).Nonempty ∧
    (⋃ ξ : (CyclotomicField 5 ℚ)ˣ,
      (principalNormOneEmbedding (CyclotomicField 5 ℚ) ξ * ·) ''
        idelicFundamentalDomain (CyclotomicField 5 ℚ) v₀) = Set.univ ∧
    (∀ ξ : (CyclotomicField 5 ℚ)ˣ, ξ ≠ 1 →
      Disjoint ((principalNormOneEmbedding (CyclotomicField 5 ℚ) ξ * ·) ''
        idelicFundamentalDomain (CyclotomicField 5 ℚ) v₀)
        (idelicFundamentalDomain (CyclotomicField 5 ℚ) v₀)) := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) := by
    have : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩
    convert CyclotomicField.isCyclotomicExtension (n := 5) (K := ℚ)
    exact Subsingleton.elim _ _
  have hnr0 : NumberField.InfinitePlace.nrRealPlaces (CyclotomicField 5 ℚ) = 0 :=
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 5) (CyclotomicField 5 ℚ) (by decide)
  have hnc2 : NumberField.InfinitePlace.nrComplexPlaces (CyclotomicField 5 ℚ) = 2 := by
    have h := IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 5 (CyclotomicField 5 ℚ)
    have hphi : Nat.totient 5 = 4 := by decide
    simpa [hphi] using h
  have hv₀ : v₀.IsComplex := by
    rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
    intro hreal
    have hpos : 0 < NumberField.InfinitePlace.nrRealPlaces (CyclotomicField 5 ℚ) := by
      classical
      exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hreal⟩⟩
    omega
  have hrank : NumberField.Units.rank (CyclotomicField 5 ℚ) = 1 := by
    rw [units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one, hnr0, hnc2]
  have hdvd5 : 5 ∣ NumberField.Units.torsionOrder (CyclotomicField 5 ℚ) := by
    set ζ : CyclotomicField 5 ℚ := IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ)
    have hζ : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)
    have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (by decide)
    let ζO : 𝓞 (CyclotomicField 5 ℚ) := ⟨ζ, hζ_int⟩
    have hζO_pow : ζO ^ 5 = 1 := by
      apply (IsFractionRing.injective (𝓞 (CyclotomicField 5 ℚ)) (CyclotomicField 5 ℚ))
      rw [map_pow, map_one]
      exact hζ.pow_eq_one
    let u : (𝓞 (CyclotomicField 5 ℚ))ˣ :=
      { val := ζO
        inv := ζO ^ 4
        val_inv := by rw [← pow_succ', hζO_pow]
        inv_val := by rw [← pow_succ, hζO_pow] }
    have hu_tor : u ∈ NumberField.Units.torsion (CyclotomicField 5 ℚ) := by
      rw [mem_torsion_iff_exists_pow_eq_one]
      exact ⟨5, by decide, hζ.pow_eq_one⟩
    have hord_u : orderOf (⟨u, hu_tor⟩ : NumberField.Units.torsion (CyclotomicField 5 ℚ)) = 5 := by
      rw [← Subgroup.orderOf_coe, ← orderOf_units]
      change orderOf ζO = 5
      rw [← orderOf_injective
        (algebraMap (𝓞 (CyclotomicField 5 ℚ)) (CyclotomicField 5 ℚ)).toMonoidHom
        (IsFractionRing.injective _ _)]
      exact hζ.eq_orderOf.symm
    have hdvd : orderOf (⟨u, hu_tor⟩ : NumberField.Units.torsion (CyclotomicField 5 ℚ)) ∣
        NumberField.Units.torsionOrder (CyclotomicField 5 ℚ) :=
      orderOf_dvd_natCard _
    rwa [hord_u] at hdvd
  exact ⟨hv₀, hrank, hdvd5,
    one_mem_idelicFundamentalDomain v₀,
    isCompact_closure_idelicFundamentalDomain v₀,
    nonempty_interior_idelicFundamentalDomain v₀,
    iUnion_principal_mul_idelicFundamentalDomain v₀,
    fun _ hξ ↦ disjoint_principal_mul_idelicFundamentalDomain v₀ hξ⟩

end ConcreteWitnesses

end NumberField.AdelicAnalysis
