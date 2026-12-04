module

public import PaperLib.AlgebraicGeometry.Rigid.AdicTateInterop.AffinoidValuationBridge
public import PaperLib.AlgebraicGeometry.Rigid.CanonicalTopology
public import PaperLib.AlgebraicGeometry.Rigid.GRingedSpace
public import PaperLib.AlgebraicGeometry.Rigid.ModuleGluing
public import PaperLib.AlgebraicGeometry.Rigid.Space
public import PaperLib.AlgebraicGeometry.Rigid.StrongSite
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.LaurentCover.Module

/-!
# Rational Cover Refinement, Laurent Tate Acyclicity, and G-Ringed Space Module Gluing

This module completes the rigid-adic interoperability layer by bridging:

1. **Canonical-topology presheaf restrictions**: the `AffinoidSubdomain.presheaf` restriction
   homomorphism `canonicalPresheafRestrictHom` along any subdomain inclusion `U ≤ V` is
   compatible with the canonical-topology open embedding `Max(O_A(U)) ↪ Max(O_A(V))` and, on
   rational subdomains, with the `affinoidGRingedSpace` structure sheaf restriction
   (`canonicalTopology_presheaf_restriction_hom`).
2. **Admissible cover refinement**: every open cover of a rational subset in `Spa(A, A^+)` or
   `Cont(A)` refines to a finite cover by quasi-compact open rational subsets
   (`admissibleCover_refines_finiteRationalCover`, `exists_finite_contRationalFamily_refinement`),
   pulling back along `classicalMaxSpecToSpa` to a finite cover by classical rational domains
   (`admissibleCover_classicalMaxSpec_refines_finiteRationalDomain`) alongside finite subcovers
   for rigid weak and rational G-topologies (`weakGTopology_rationalCover_refines_finite`).
3. **Two-set Laurent cover Tate acyclicity bridge**: the adic two-set Laurent cover
   `{Spa(A, A°) ∩ {|f| ≤ 1}, Spa(A, A°) ∩ {|f| ≥ 1}}` pulls back along `classicalMaxSpecToSpa`
   to `{laurentLe f, laurentGe f}` and yields exact two-set Čech acyclicity and sheaf gluing for
   every `A`-module `M` (`laurentCover_twoSet_tateAcyclicity_bridge`), together with relative
   and structure-sheaf specializations.
4. **G-ringed space and module gluing cocycle equivalence**: for any `GRingedSpace` sheaf and
   specifically for `RationalSubdomain.strongModuleSheaf M` on `affinoidGRingedSpace K A`,
   sections over an admissible open `V` are in canonical bijection (and `K`-linear equivalence)
   with compatible pairwise-intersection cocycle data on any admissible cover `S`
   (`gRingedSpaceSheafCocycleEquiv`, `gRingedSpaceModuleGluingCocycleEquiv`,
   `gRingedSpace_moduleGluing_cocycle_equiv`), specialized to global sections `M` and the
   two-set Laurent cover.
5. **Non-degenerate witnesses**: verified on the 1-variable Tate algebra `T₁ = K⟨X₀⟩`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Topology
open scoped TensorProduct

universe u v w

namespace RigidGeometry.AdicTateInterop

open TauCeti

/-! ### Section 1: G-Ringed Space and Module Gluing Cocycle Structures -/

/-- Compatible section data (0-cocycles on pairwise intersections) for a sheaf `ℱ`
on a `GRingedSpace` `X` over a covering family `S : Set X.Opens` of an admissible open `V`. -/
@[ext]
structure GRingedSpaceSheafCocycle {K : Type v} [CommRing K]
    (X : GRingedSpace.{u, v} K)
    {C : Type w} [Category.{u} C] (s : C ⥤ Type u)
    (ℱ : Sheaf X.gTopology.grothendieckTopology C)
    {V : X.Opens} {S : Set X.Opens} (_hS : X.gTopology.Covers V S) where
  /-- The local section on each member `U ∈ S` of the admissible cover. -/
  sec : ∀ U : X.Opens, U ∈ S → s.obj (ℱ.obj.obj (op U))
  /-- Compatibility of local sections on pairwise intersections `U₁ ⊓ U₂`. -/
  compat : ∀ U₁ (h₁ : U₁ ∈ S) U₂ (h₂ : U₂ ∈ S),
    s.map (ℱ.obj.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op) (sec U₁ h₁) =
      s.map (ℱ.obj.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op) (sec U₂ h₂)

/-- Compatible section data (gluing cocycles) for an `A`-module `M` on the strong G-topology
of `affinoidGRingedSpace K A` over an admissible cover `S` of `V`. -/
@[ext]
structure ModuleGluingCocycle {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    {A : Type u} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (_hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S) where
  /-- The local module section on each admissible open `U ∈ S`. -/
  sec : ∀ U : StrongAdmissibleOpen K A, U ∈ S →
    ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.obj (op U) : Type u)
  /-- Agreement of local module sections on pairwise intersections `U₁ ⊓ U₂`. -/
  compat : ∀ U₁ (h₁ : U₁ ∈ S) U₂ (h₂ : U₂ ∈ S),
    ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.map
        (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op) (sec U₁ h₁) =
      ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.map
        (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op) (sec U₂ h₂)

/-! ### Section 2: Canonical-Topology Presheaf Restrictions -/

section CanonicalPresheaf

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A : Type u} [CommRing A] [Algebra K A]

/-- The canonical `K`-algebra restriction homomorphism `O_A(V) →ₐ[K] O_A(U)` associated to an
inclusion `U ≤ V` of affinoid subdomains of `Max(A)`. -/
noncomputable def canonicalPresheafRestrictHom {U V : AffinoidSubdomain K A} (h : U ≤ V) :
    V.sections →ₐ[K] U.sections :=
  AffinoidSubdomain.restrict h

theorem canonicalPresheafRestrictHom_def {U V : AffinoidSubdomain K A} (h : U ≤ V) :
    canonicalPresheafRestrictHom h = AffinoidSubdomain.restrict h := by
  rfl

@[simp]
theorem canonicalPresheafRestrictHom_apply {U V : AffinoidSubdomain K A} (h : U ≤ V)
    (s : V.sections) :
    canonicalPresheafRestrictHom h s = AffinoidSubdomain.restrict h s := by
  rfl

@[simp]
theorem canonicalPresheafRestrictHom_refl (U : AffinoidSubdomain K A) :
    canonicalPresheafRestrictHom (le_refl U) = AlgHom.id K U.sections :=
  AffinoidSubdomain.restrict_refl U

theorem canonicalPresheafRestrictHom_comp {U V W : AffinoidSubdomain K A}
    (hUV : U ≤ V) (hVW : V ≤ W) :
    (canonicalPresheafRestrictHom hUV).comp (canonicalPresheafRestrictHom hVW) =
      canonicalPresheafRestrictHom (hUV.trans hVW) :=
  AffinoidSubdomain.restrict_comp hUV hVW

theorem canonicalPresheafRestrictHom_toSections {U V : AffinoidSubdomain K A}
    (h : U ≤ V) (a : A) :
    canonicalPresheafRestrictHom h (V.toSections a) = U.toSections a :=
  AffinoidSubdomain.restrict_toSections h a

/-- The restriction morphism `AffinoidSubdomain.restrict h` induces an open embedding
`Max(O_A(U)) ↪ Max(O_A(V))` in the canonical rigid topology. -/
theorem isOpenEmbedding_maximalSpectrumComap_canonicalPresheafRestrictHom
    [Fact (IsAffinoidAlgebra K A)] {U V : AffinoidSubdomain K A} (h : U ≤ V) :
    @Topology.IsOpenEmbedding _ _
      (AffinoidSubdomain.canonicalTopology K U.sections)
      (AffinoidSubdomain.canonicalTopology K V.sections)
      ((AffinoidSubdomain.instFactIsAffinoidAlgebraSections U).out.maximalSpectrumComap
        (canonicalPresheafRestrictHom h)) :=
  (AffinoidSubdomain.isOpenEmbedding_maximalSpectrumComap_canonicalTopology
    (AffinoidSubdomain.isAffinoidSubdomainMap_restrict_comap h)).1

/-- **Canonical-topology presheaf restriction bridge**: for any inclusion `U ≤ V` of affinoid
subdomains of `Max(A)`:
1. both `U` and `V` are open in `AffinoidSubdomain.canonicalTopology K A`;
2. `canonicalPresheafRestrictHom h` induces an open embedding `Max(O_A(U)) ↪ Max(O_A(V))` in
   the canonical topology;
3. the presheaf restriction morphism `AffinoidSubdomain.presheaf.map (homOfLE h).op` is
   `CommAlgCat.ofHom (canonicalPresheafRestrictHom h)`;
4. for every `a : A`, `canonicalPresheafRestrictHom h (V.toSections a) = U.toSections a`. -/
theorem canonicalTopology_presheaf_restriction_hom
    [Fact (IsAffinoidAlgebra K A)] {U V : AffinoidSubdomain K A} (h : U ≤ V) :
    IsOpen[AffinoidSubdomain.canonicalTopology K A] (U : Set (MaximalSpectrum A)) ∧
      IsOpen[AffinoidSubdomain.canonicalTopology K A] (V : Set (MaximalSpectrum A)) ∧
      @Topology.IsOpenEmbedding _ _
        (AffinoidSubdomain.canonicalTopology K U.sections)
        (AffinoidSubdomain.canonicalTopology K V.sections)
        ((AffinoidSubdomain.instFactIsAffinoidAlgebraSections U).out.maximalSpectrumComap
          (canonicalPresheafRestrictHom h)) ∧
      (AffinoidSubdomain.presheaf (K := K) (A := A)).map (homOfLE h).op =
        CommAlgCat.ofHom (canonicalPresheafRestrictHom h) ∧
      ∀ a : A, canonicalPresheafRestrictHom h (V.toSections a) = U.toSections a :=
  ⟨AffinoidSubdomain.isOpen_canonicalTopology_coe U,
    AffinoidSubdomain.isOpen_canonicalTopology_coe V,
    isOpenEmbedding_maximalSpectrumComap_canonicalPresheafRestrictHom h,
    rfl,
    canonicalPresheafRestrictHom_toSections h⟩

/-- On rational subdomains `U ≤ V`, the structure sheaf restriction of `affinoidGRingedSpace K A`
is intertwined with `canonicalPresheafRestrictHom` by `strongStructureSheafToStrongAlgEquiv`. -/
theorem affinoidGRingedSpace_sheaf_map_eq_canonicalPresheafRestrictHom
    [Fact (IsAffinoidAlgebra K A)] {U V : RationalSubdomain K A} (h : U ≤ V)
    (s : (affinoidGRingedSpace K A).sheaf.obj.obj (op (StrongAdmissibleOpen.toStrong V))) :
    RationalSubdomain.strongStructureSheafToStrongAlgEquiv (K := K) (A := A) U
        ((affinoidGRingedSpace K A).sheaf.obj.map
          (homOfLE (StrongAdmissibleOpen.toStrong_le_iff.mpr h)).op s) =
      canonicalPresheafRestrictHom (RationalSubdomain.toAffinoidSubdomain.monotone h)
        (RationalSubdomain.strongStructureSheafToStrongAlgEquiv (K := K) (A := A) V s) :=
  RationalSubdomain.strongStructureSheafToStrongAlgEquiv_map (K := K) (A := A) h s

/-- For any rational subdomain `U`, `U` is clopen in the canonical topology on `Max(A)`. -/
theorem isClopen_canonicalTopology_rationalSubdomain
    [Fact (IsAffinoidAlgebra K A)] (U : RationalSubdomain K A) :
    @IsClopen _ (AffinoidSubdomain.canonicalTopology K A) (U : Set (MaximalSpectrum A)) :=
  AffinoidSubdomain.isClopen_canonicalTopology_of_isRationalDomain U.isRationalDomain

end CanonicalPresheaf

/-! ### Section 3: Admissible Cover Refinement by Finite Rational Covers -/

section CoverRefinement

/-- **Admissible cover finite rational refinement (`Spa`)**: in a Huber ring `A` with ring of
integral elements `A⁺`, every open cover `{Vᵢ}` of a rational subset `U ∈ spaRationalFamily A⁺`
admits a finite refinement by quasi-compact open rational subsets `W : Fin n → Set (Spa(A, A⁺))`
covering `U`. -/
theorem admissibleCover_refines_finiteRationalCover
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Huber.IsHuberRing A]
    {Aplus : Subring A} {U : Set (ValuationSpectrum.spa Aplus)}
    (hU : U ∈ ValuationSpectrum.spaRationalFamily Aplus)
    {ι : Type*} (V : ι → Set (ValuationSpectrum.spa Aplus))
    (hVopen : ∀ i, IsOpen (V i)) (hcover : U ⊆ ⋃ i, V i) :
    ∃ (n : ℕ) (W : Fin n → Set (ValuationSpectrum.spa Aplus)),
      (∀ j, W j ∈ ValuationSpectrum.spaRationalFamily Aplus) ∧
      (∀ j, IsOpen (W j) ∧ IsCompact (W j)) ∧
      (∀ j, ∃ i, W j ⊆ V i) ∧
      (⋃ j, W j) = U := by
  obtain ⟨F, hFrat, hFfin, hFref, hFunion⟩ :=
    ValuationSpectrum.exists_finite_spaRationalFamily_refinement hU V hVopen hcover
  classical
  let F' : Finset (Set (ValuationSpectrum.spa Aplus)) := hFfin.toFinset
  let e : Fin F'.card ≃ F' := F'.equivFin.symm
  refine ⟨F'.card, fun j ↦ (e j).1 ∩ U, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ValuationSpectrum.inter_mem_spaRationalFamily
      (hFrat (hFfin.mem_toFinset.mp (e j).2)) hU
  · intro j
    have hmem := ValuationSpectrum.inter_mem_spaRationalFamily
      (hFrat (hFfin.mem_toFinset.mp (e j).2)) hU
    exact ⟨(ValuationSpectrum.isTopologicalBasis_spaRationalFamily Aplus).isOpen hmem,
      ValuationSpectrum.isCompact_of_mem_spaRationalFamily hmem⟩
  · intro j
    obtain ⟨i, hi⟩ := hFref (e j).1 (hFfin.mem_toFinset.mp (e j).2)
    exact ⟨i, Set.inter_subset_left.trans hi⟩
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun _ ↦ Set.inter_subset_right
    · intro v hvU
      obtain ⟨W, hWF, hvW⟩ := Set.mem_sUnion.mp (hFunion hvU)
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨W, hFfin.mem_toFinset.mpr hWF⟩, ?_⟩
      simpa using And.intro hvW hvU

/-- **Admissible cover finite rational refinement (`Cont`)**: in a Huber ring `A`, every open
cover `{Vᵢ}` of a rational subset `U ∈ contRationalFamily A` in `Cont(A)` refines to a finite
cover by quasi-compact open rational subsets in `contRationalFamily A`. -/
theorem exists_finite_contRationalFamily_refinement
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Huber.IsHuberRing A]
    {U : Set (ValuationSpectrum.cont A)} (hU : U ∈ contRationalFamily A)
    {ι : Type*} (V : ι → Set (ValuationSpectrum.cont A))
    (hVopen : ∀ i, IsOpen (V i)) (hcover : U ⊆ ⋃ i, V i) :
    ∃ (n : ℕ) (W : Fin n → Set (ValuationSpectrum.cont A)),
      (∀ j, W j ∈ contRationalFamily A) ∧
      (∀ j, IsOpen (W j) ∧ IsCompact (W j)) ∧
      (∀ j, ∃ i, W j ⊆ V i) ∧
      (⋃ j, W j) = U := by
  have hUcomp : IsCompact U := isCompact_of_mem_contRationalFamily hU
  have hbasis := isTopologicalBasis_contRationalFamily (A := A)
  have hpt : ∀ v ∈ U, ∃ W ∈ contRationalFamily A, v ∈ W ∧ W ⊆ U ∧ ∃ i, W ⊆ V i := by
    intro v hvU
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hcover hvU)
    obtain ⟨B, hBmem, hvB, hBsub⟩ :=
      hbasis.exists_subset_of_mem_open hvi (hVopen i)
    refine ⟨B ∩ U, inter_mem_contRationalFamily hBmem hU, ⟨hvB, hvU⟩, Set.inter_subset_right,
      i, Set.inter_subset_left.trans hBsub⟩
  choose W hWmem hvW hWsubU hWref using hpt
  have hcov' : U ⊆ ⋃ (x : U), W x.1 x.2 := by
    intro v hv
    exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hvW v hv⟩
  obtain ⟨F, hFU⟩ := hUcomp.elim_finite_subcover (fun x : U ↦ W x.1 x.2)
    (fun x ↦ isOpen_of_mem_contRationalFamily (hWmem x.1 x.2)) hcov'
  classical
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun j ↦ W (e j).1.1 (e j).1.2,
    fun j ↦ hWmem (e j).1.1 (e j).1.2,
    fun j ↦ ⟨isOpen_of_mem_contRationalFamily (hWmem (e j).1.1 (e j).1.2),
      isCompact_of_mem_contRationalFamily (hWmem (e j).1.1 (e j).1.2)⟩,
    fun j ↦ hWref (e j).1.1 (e j).1.2, ?_⟩
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun j ↦ hWsubU (e j).1.1 (e j).1.2
  · intro v hv
    obtain ⟨x, hxF, hvx⟩ := Set.mem_iUnion₂.mp (hFU hv)
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxF⟩, ?_⟩
    simpa using hvx

/-- Pulling back an open cover of a rational subset `U ∈ spaRationalFamily A°` along
`classicalMaxSpecToSpa hA` yields a finite refinement by classical rational domains
(`IsRationalDomain K`) covering `classicalMaxSpecToSpa hA ⁻¹' U`. -/
theorem admissibleCover_classicalMaxSpec_refines_finiteRationalDomain
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type u} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra K A]
    (hA : IsAffinoidAlgebra K A)
    {U : Set (ValuationSpectrum.spa (Huber.powerBoundedSubring A))}
    (hU : U ∈ ValuationSpectrum.spaRationalFamily (Huber.powerBoundedSubring A))
    {ι : Type*} (V : ι → Set (ValuationSpectrum.spa (Huber.powerBoundedSubring A)))
    (hVopen : ∀ i, IsOpen (V i)) (hcover : U ⊆ ⋃ i, V i) :
    ∃ (n : ℕ) (D : Fin n → Set (MaximalSpectrum A)),
      (∀ j, IsRationalDomain K (D j)) ∧
      (∀ j, ∃ i, D j ⊆ classicalMaxSpecToSpa hA ⁻¹' V i) ∧
      (⋃ j, D j) = classicalMaxSpecToSpa hA ⁻¹' U := by
  have _ : Huber.IsTateRing A := Huber.IsTateRing.of_normedAlgebra K A
  obtain ⟨n, W, hWrat, _, hWref, hWunion⟩ :=
    admissibleCover_refines_finiteRationalCover hU V hVopen hcover
  refine ⟨n, fun j ↦ classicalMaxSpecToSpa hA ⁻¹' W j, ?_, ?_, ?_⟩
  · intro j
    exact isRationalDomain_preimage_classicalMaxSpec_of_mem_spaRationalFamily hA (hWrat j)
  · intro j
    obtain ⟨i, hi⟩ := hWref j
    exact ⟨i, Set.preimage_mono hi⟩
  · rw [← Set.preimage_iUnion, hWunion]

/-- Every covering family in `RationalSubdomain.rationalGTopology` (resp.
`AffinoidSubdomain.weakGTopology`) admits a finite subcover of rational (resp. affinoid)
subdomains. -/
theorem weakGTopology_rationalCover_refines_finite
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type u} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)] :
    (∀ (U : RationalSubdomain K A) (S : Set (RationalSubdomain K A)),
      (RationalSubdomain.rationalGTopology (K := K) (A := A)).Covers U S →
        ∃ (n : ℕ) (W : Fin n → RationalSubdomain K A),
          (∀ j, W j ∈ S) ∧
          (⋃ j, (W j : Set (MaximalSpectrum A))) = (U : Set (MaximalSpectrum A))) ∧
    (∀ (U : AffinoidSubdomain K A) (S : Set (AffinoidSubdomain K A)),
      (AffinoidSubdomain.weakGTopology (K := K) (A := A)).Covers U S →
        ∃ (n : ℕ) (W : Fin n → AffinoidSubdomain K A),
          (∀ j, W j ∈ S) ∧
          (⋃ j, (W j : Set (MaximalSpectrum A))) = (U : Set (MaximalSpectrum A))) := by
  classical
  constructor
  · intro U S hcov
    obtain ⟨_, R, hRS, hRfin, hRunion⟩ :=
      (RationalSubdomain.rationalGTopology_covers_iff (K := K) (A := A)).mp hcov
    let F : Finset (RationalSubdomain K A) := hRfin.toFinset
    let e : Fin F.card ≃ F := F.equivFin.symm
    refine ⟨F.card, fun j ↦ (e j).1,
      fun j ↦ hRS (hRfin.mem_toFinset.mp (e j).2), ?_⟩
    ext x
    rw [← hRunion, Set.mem_sUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨((e j).1 : Set (MaximalSpectrum A)),
        ⟨(e j).1, hRfin.mem_toFinset.mp (e j).2, rfl⟩, hj⟩
    · rintro ⟨_, ⟨W, hWR, rfl⟩, hxW⟩
      refine ⟨e.symm ⟨W, hRfin.mem_toFinset.mpr hWR⟩, ?_⟩
      simpa using hxW
  · intro U S hcov
    obtain ⟨_, R, hRS, hRfin, hRunion⟩ :=
      (AffinoidSubdomain.weakGTopology_covers_iff (K := K) (A := A)).mp hcov
    let F : Finset (AffinoidSubdomain K A) := hRfin.toFinset
    let e : Fin F.card ≃ F := F.equivFin.symm
    refine ⟨F.card, fun j ↦ (e j).1,
      fun j ↦ hRS (hRfin.mem_toFinset.mp (e j).2), ?_⟩
    ext x
    rw [← hRunion, Set.mem_sUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨((e j).1 : Set (MaximalSpectrum A)),
        ⟨(e j).1, hRfin.mem_toFinset.mp (e j).2, rfl⟩, hj⟩
    · rintro ⟨_, ⟨W, hWR, rfl⟩, hxW⟩
      refine ⟨e.symm ⟨W, hRfin.mem_toFinset.mpr hWR⟩, ?_⟩
      simpa using hxW

end CoverRefinement

/-! ### Section 4: Two-Set Laurent Cover Tate Acyclicity Bridge -/

section LaurentAdicPreimage

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A : Type u} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
variable [NormedAlgebra K A] [hA : Fact (IsAffinoidAlgebra K A)]

/-- On any affinoid algebra `A` equipped with a compatible non-Archimedean Banach-algebra norm,
the adic two-set Laurent cover `{|f| ≤ 1}, {|f| ≥ 1}` of `Spa(A, A°)` pulls back along
`classicalMaxSpecToSpa hA` to the classical Laurent subdomains `laurentLe f` and `laurentGe f`,
which form a `weakGTopology` cover of `⊤`. -/
theorem laurentCover_adic_classical_preimage_bridge (f : A) :
    classicalMaxSpecToSpa hA.out ⁻¹'
        (ValuationSpectrum.laurentCoverOpen (Huber.powerBoundedSubring A) f true :
          Set (ValuationSpectrum.spa (Huber.powerBoundedSubring A))) =
      ((PaperLib.AffinoidSubdomain.laurentLe (K := K) f : AffinoidSubdomain K A) :
        Set (MaximalSpectrum A)) ∧
    classicalMaxSpecToSpa hA.out ⁻¹'
        (ValuationSpectrum.laurentCoverOpen (Huber.powerBoundedSubring A) f false :
          Set (ValuationSpectrum.spa (Huber.powerBoundedSubring A))) =
      ((PaperLib.AffinoidSubdomain.laurentGe (K := K) f : AffinoidSubdomain K A) :
        Set (MaximalSpectrum A)) ∧
    (AffinoidSubdomain.weakGTopology (K := K) (A := A)).Covers ⊤
      {PaperLib.AffinoidSubdomain.laurentLe (K := K) f,
        PaperLib.AffinoidSubdomain.laurentGe (K := K) f} := by
  refine ⟨?_, ?_, PaperLib.AffinoidSubdomain.weakGTopology_covers_laurentPair f⟩
  · rw [classicalMaxSpecToSpa_preimage_laurentCoverOpen_true hA.out f]
    ext x
    simp
  · rw [classicalMaxSpecToSpa_preimage_laurentCoverOpen_false hA.out f]
    ext x
    simp

/-- **Two-set Laurent cover Tate acyclicity bridge**: for any affinoid `K`-algebra `A`, any
element `f : A`, and any `A`-module `M`, the two-set Laurent Čech complex
`0 → M → (L(f) ⊗_A M) × (G(f) ⊗_A M) → O(f) ⊗_A M → 0` is short exact, `M` satisfies unique
gluing on `{laurentLe f, laurentGe f}`, and the module presheaf `AffinoidSubdomain.modulePresheaf M`
is a sheaf for the two-set Laurent cover `{laurentLe f, laurentGe f}`. -/
theorem laurentCover_twoSet_tateAcyclicity_bridge
    (f : A) (M : Type u) [AddCommGroup M] [Module A M] :
    Function.Injective (LaurentCover.moduleAugmentation M f) ∧
      Function.Exact (LaurentCover.moduleAugmentation M f)
        (LaurentCover.moduleDiff M f) ∧
      Function.Surjective (LaurentCover.moduleDiff M f) ∧
      Presieve.IsSheafFor
        (AffinoidSubdomain.modulePresheaf (K := K) (A := A) M ⋙ forget (ModuleCat.{u} K))
        (GTopology.coverPresieve ⊤
          {PaperLib.AffinoidSubdomain.laurentLe (K := K) f,
            PaperLib.AffinoidSubdomain.laurentGe (K := K) f}) :=
  ⟨LaurentCover.moduleAugmentation_injective M hA.out f,
    LaurentCover.exact_moduleAugmentation_moduleDiff M f,
    LaurentCover.moduleDiff_surjective M f,
    AffinoidSubdomain.isSheafFor_modulePresheaf_laurentPair (K := K) (A := A) f M⟩

/-- Structure-sheaf specialization (`M = A`) of the two-set Laurent cover Tate acyclicity
bridge: short exactness of `0 → A → (L(f) ⊗_A A) × (G(f) ⊗_A A) → O(f) ⊗_A A → 0`. -/
theorem laurentCover_twoSet_structureSheaf_tateAcyclicity (f : A) :
    Function.Injective (LaurentCover.moduleAugmentation A f) ∧
      Function.Exact (LaurentCover.moduleAugmentation A f)
        (LaurentCover.moduleDiff A f) ∧
      Function.Surjective (LaurentCover.moduleDiff A f) ∧
      Presieve.IsSheafFor
        (AffinoidSubdomain.modulePresheaf (K := K) (A := A) A ⋙ forget (ModuleCat.{u} K))
        (GTopology.coverPresieve ⊤
          {PaperLib.AffinoidSubdomain.laurentLe (K := K) f,
            PaperLib.AffinoidSubdomain.laurentGe (K := K) f}) :=
  laurentCover_twoSet_tateAcyclicity_bridge (K := K) f A

end LaurentAdicPreimage

section LaurentAcyclicity

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A : Type u} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]

/-- Relative two-set Laurent Tate acyclicity on any affinoid subdomain `V` and element
`f : V.sections`: every `A`-module `M` satisfies unique gluing and the sheaf condition on the
relative Laurent pair `{V.relLaurentLe f, V.relLaurentGe f}`. -/
theorem laurentCover_twoSet_rel_tateAcyclicity
    (V : AffinoidSubdomain K A) (f : V.sections)
    (M : Type u) [AddCommGroup M] [Module A M] :
    (∀ (s₁ : (PaperLib.AffinoidSubdomain.relLaurentLe V f).moduleSections M)
       (s₂ : (PaperLib.AffinoidSubdomain.relLaurentGe V f).moduleSections M),
      AffinoidSubdomain.moduleRestrict
          (inf_le_left :
            PaperLib.AffinoidSubdomain.relLaurentLe V f ⊓
              PaperLib.AffinoidSubdomain.relLaurentGe V f ≤
              PaperLib.AffinoidSubdomain.relLaurentLe V f) M s₁ =
        AffinoidSubdomain.moduleRestrict
          (inf_le_right :
            PaperLib.AffinoidSubdomain.relLaurentLe V f ⊓
              PaperLib.AffinoidSubdomain.relLaurentGe V f ≤
              PaperLib.AffinoidSubdomain.relLaurentGe V f) M s₂ →
        ∃! s : V.moduleSections M,
          AffinoidSubdomain.moduleRestrict
            (PaperLib.AffinoidSubdomain.relLaurentLe_le V f) M s = s₁ ∧
          AffinoidSubdomain.moduleRestrict
            (PaperLib.AffinoidSubdomain.relLaurentGe_le V f) M s = s₂) ∧
    Presieve.IsSheafFor
      (AffinoidSubdomain.modulePresheaf (K := K) (A := A) M ⋙ forget (ModuleCat.{u} K))
      (GTopology.coverPresieve V
        {PaperLib.AffinoidSubdomain.relLaurentLe V f,
          PaperLib.AffinoidSubdomain.relLaurentGe V f}) :=
  ⟨fun s₁ s₂ h ↦ AffinoidSubdomain.existsUnique_moduleRestrict_relLaurentPair V f s₁ s₂ h,
    AffinoidSubdomain.isSheafFor_modulePresheaf_relLaurentPair V f M⟩

end LaurentAcyclicity

/-! ### Section 5: G-Ringed Space and Module Gluing Cocycle Equivalences -/

section GRingedSpaceCocycle

private lemma sheaf_restrict_comp_apply
    {K : Type v} [CommRing K] (X : GRingedSpace.{u, v} K)
    {C : Type w} [Category.{u} C] (s : C ⥤ Type u)
    (ℱ : Sheaf X.gTopology.grothendieckTopology C)
    {W U V : X.Opens} (hWU : W ≤ U) (hUV : U ≤ V)
    (y : s.obj (ℱ.obj.obj (op V))) :
    s.map (ℱ.obj.map (homOfLE hWU).op) (s.map (ℱ.obj.map (homOfLE hUV).op) y) =
      s.map (ℱ.obj.map (homOfLE (hWU.trans hUV)).op) y := by
  have h : (ℱ.obj ⋙ s).map (homOfLE hUV).op ≫ (ℱ.obj ⋙ s).map (homOfLE hWU).op =
      (ℱ.obj ⋙ s).map (homOfLE (hWU.trans hUV)).op := by
    rw [← Functor.map_comp]
    rfl
  exact congrArg (fun f ↦ f y) h

/-- Canonical equivalence between sections of a sheaf `ℱ` on a `GRingedSpace` `X` over `V` and
compatible pairwise-intersection cocycle data `GRingedSpaceSheafCocycle X s ℱ hS` on any
admissible cover `hS : X.gTopology.Covers V S`. -/
noncomputable def gRingedSpaceSheafCocycleEquiv
    {K : Type v} [CommRing K] (X : GRingedSpace.{u, v} K)
    {C : Type w} [Category.{u} C] (s : C ⥤ Type u)
    [ReflectsLimitsOfSize.{u, u} s] [PreservesLimitsOfSize.{u, u} s]
    (ℱ : Sheaf X.gTopology.grothendieckTopology C)
    {V : X.Opens} {S : Set X.Opens} (hS : X.gTopology.Covers V S) :
    s.obj (ℱ.obj.obj (op V)) ≃ GRingedSpaceSheafCocycle X s ℱ hS :=
  Equiv.ofBijective
    (fun y ↦
      { sec := fun U hU ↦
          s.map (ℱ.obj.map (homOfLE (X.gTopology.subset hS U hU)).op) y
        compat := fun U₁ h₁ U₂ h₂ ↦
          (sheaf_restrict_comp_apply X s ℱ (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
            (X.gTopology.subset hS U₁ h₁) y).trans
            (sheaf_restrict_comp_apply X s ℱ (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
              (X.gTopology.subset hS U₂ h₂) y).symm })
    (by
      have hglue :=
        (PaperLib.GTopology.isSheaf_iff_forget_pairwise_intersections X.gTopology s ℱ.obj).mp
          ℱ.property V S hS
      constructor
      · intro y₁ y₂ hy
        have hsec : ∀ U (hU : U ∈ S),
            s.map (ℱ.obj.map (homOfLE (X.gTopology.subset hS U hU)).op) y₁ =
              s.map (ℱ.obj.map (homOfLE (X.gTopology.subset hS U hU)).op) y₂ := fun U hU ↦
          congrArg (fun c ↦ c.sec U hU) hy
        obtain ⟨z, _, hz⟩ := hglue
          (fun U hU ↦ s.map (ℱ.obj.map (homOfLE (X.gTopology.subset hS U hU)).op) y₂)
          (fun U₁ h₁ U₂ h₂ ↦
            (sheaf_restrict_comp_apply X s ℱ (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
              (X.gTopology.subset hS U₁ h₁) y₂).trans
              (sheaf_restrict_comp_apply X s ℱ (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
                (X.gTopology.subset hS U₂ h₂) y₂).symm)
        exact (hz y₁ hsec).trans (hz y₂ (fun _ _ ↦ rfl)).symm
      · intro c
        obtain ⟨y, hy, _⟩ := hglue c.sec c.compat
        refine ⟨y, ?_⟩
        ext U hU
        exact hy U hU)

@[simp]
theorem gRingedSpaceSheafCocycleEquiv_sec
    {K : Type v} [CommRing K] (X : GRingedSpace.{u, v} K)
    {C : Type w} [Category.{u} C] (s : C ⥤ Type u)
    [ReflectsLimitsOfSize.{u, u} s] [PreservesLimitsOfSize.{u, u} s]
    (ℱ : Sheaf X.gTopology.grothendieckTopology C)
    {V : X.Opens} {S : Set X.Opens} (hS : X.gTopology.Covers V S)
    (y : s.obj (ℱ.obj.obj (op V))) (U : X.Opens) (hU : U ∈ S) :
    (gRingedSpaceSheafCocycleEquiv X s ℱ hS y).sec U hU =
      s.map (ℱ.obj.map (homOfLE (X.gTopology.subset hS U hU)).op) y := by
  rfl

@[simp]
theorem gRingedSpaceSheafCocycleEquiv_symm_restrict
    {K : Type v} [CommRing K] (X : GRingedSpace.{u, v} K)
    {C : Type w} [Category.{u} C] (s : C ⥤ Type u)
    [ReflectsLimitsOfSize.{u, u} s] [PreservesLimitsOfSize.{u, u} s]
    (ℱ : Sheaf X.gTopology.grothendieckTopology C)
    {V : X.Opens} {S : Set X.Opens} (hS : X.gTopology.Covers V S)
    (c : GRingedSpaceSheafCocycle X s ℱ hS) (U : X.Opens) (hU : U ∈ S) :
    s.map (ℱ.obj.map (homOfLE (X.gTopology.subset hS U hU)).op)
        ((gRingedSpaceSheafCocycleEquiv X s ℱ hS).symm c) =
      c.sec U hU := by
  have h := congrArg (fun d ↦ d.sec U hU)
    ((gRingedSpaceSheafCocycleEquiv X s ℱ hS).apply_symm_apply c)
  exact h

end GRingedSpaceCocycle

section ModuleGluingCocycleAPI

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A : Type u} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]

noncomputable instance instAddCommGroupModuleGluingCocycle
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S) :
    AddCommGroup (ModuleGluingCocycle (K := K) (A := A) M hS) where
  zero :=
    { sec := fun _ _ ↦ 0
      compat := fun _ _ _ _ ↦ by simp }
  add c₁ c₂ :=
    { sec := fun U hU ↦ c₁.sec U hU + c₂.sec U hU
      compat := fun U₁ h₁ U₂ h₂ ↦ by simp [c₁.compat U₁ h₁ U₂ h₂, c₂.compat U₁ h₁ U₂ h₂] }
  neg c :=
    { sec := fun U hU ↦ -c.sec U hU
      compat := fun U₁ h₁ U₂ h₂ ↦ by simp [c.compat U₁ h₁ U₂ h₂] }
  sub c₁ c₂ :=
    { sec := fun U hU ↦ c₁.sec U hU - c₂.sec U hU
      compat := fun U₁ h₁ U₂ h₂ ↦ by simp [c₁.compat U₁ h₁ U₂ h₂, c₂.compat U₁ h₁ U₂ h₂] }
  nsmul n c :=
    { sec := fun U hU ↦ n • c.sec U hU
      compat := fun U₁ h₁ U₂ h₂ ↦ by simp [c.compat U₁ h₁ U₂ h₂] }
  zsmul n c :=
    { sec := fun U hU ↦ n • c.sec U hU
      compat := fun U₁ h₁ U₂ h₂ ↦ by simp [c.compat U₁ h₁ U₂ h₂] }
  add_assoc c₁ c₂ c₃ := by ext U hU; exact add_assoc _ _ _
  zero_add c := by ext U hU; exact zero_add _
  add_zero c := by ext U hU; exact add_zero _
  nsmul_zero c := by ext U hU; exact zero_nsmul _
  nsmul_succ n c := by ext U hU; exact succ_nsmul _ _
  zsmul_zero' c := by ext U hU; exact zero_zsmul _
  zsmul_succ' n c := by ext U hU; exact SubNegMonoid.zsmul_succ' n (c.sec U hU)
  zsmul_neg' n c := by ext U hU; exact SubNegMonoid.zsmul_neg' n (c.sec U hU)
  sub_eq_add_neg c₁ c₂ := by ext U hU; exact sub_eq_add_neg _ _
  neg_add_cancel c := by ext U hU; exact neg_add_cancel _
  add_comm c₁ c₂ := by ext U hU; exact add_comm _ _

noncomputable instance instModuleKModuleGluingCocycle
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S) :
    Module K (ModuleGluingCocycle (K := K) (A := A) M hS) where
  smul a c :=
    { sec := fun U hU ↦ a • c.sec U hU
      compat := fun U₁ h₁ U₂ h₂ ↦ by simp [c.compat U₁ h₁ U₂ h₂] }
  one_smul c := by ext U hU; exact one_smul K _
  mul_smul a b c := by ext U hU; exact mul_smul a b _
  smul_zero a := by ext U hU; exact smul_zero a
  smul_add a c₁ c₂ := by ext U hU; exact smul_add a _ _
  add_smul a b c := by ext U hU; exact add_smul a b _
  zero_smul c := by ext U hU; exact zero_smul K _

@[simp]
theorem moduleGluingCocycle_zero_sec
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S)
    (U : StrongAdmissibleOpen K A) (hU : U ∈ S) :
    (0 : ModuleGluingCocycle (K := K) (A := A) M hS).sec U hU = 0 := by
  rfl

@[simp]
theorem moduleGluingCocycle_add_sec
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S)
    (c₁ c₂ : ModuleGluingCocycle (K := K) (A := A) M hS)
    (U : StrongAdmissibleOpen K A) (hU : U ∈ S) :
    (c₁ + c₂).sec U hU = c₁.sec U hU + c₂.sec U hU := by
  rfl

@[simp]
theorem moduleGluingCocycle_smul_sec
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S)
    (a : K) (c : ModuleGluingCocycle (K := K) (A := A) M hS)
    (U : StrongAdmissibleOpen K A) (hU : U ∈ S) :
    (a • c).sec U hU = a • c.sec U hU := by
  rfl

/-- Canonical `K`-linear equivalence between sections of `RationalSubdomain.strongModuleSheaf M`
on an admissible open `V` of `affinoidGRingedSpace K A` and compatible gluing cocycles
`ModuleGluingCocycle M hS` over any strong-G-topology cover `hS` of `V`. -/
noncomputable def gRingedSpaceModuleGluingCocycleEquiv
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S) :
    ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.obj (op V) : Type u) ≃ₗ[K]
      ModuleGluingCocycle (K := K) (A := A) M hS := by
  let eG := gRingedSpaceSheafCocycleEquiv
    (affinoidGRingedSpace K A)
    (forget (ModuleCat.{u} K))
    (RationalSubdomain.strongModuleSheaf (K := K) (A := A) M)
    hS
  let toM : GRingedSpaceSheafCocycle (affinoidGRingedSpace K A) (forget (ModuleCat.{u} K))
      (RationalSubdomain.strongModuleSheaf (K := K) (A := A) M) hS ≃
      ModuleGluingCocycle (K := K) (A := A) M hS :=
    { toFun := fun c ↦ ⟨c.sec, c.compat⟩
      invFun := fun c ↦ ⟨c.sec, c.compat⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.obj (op V) : Type u) ≃
      ModuleGluingCocycle (K := K) (A := A) M hS := eG.trans toM
  refine
    { toEquiv := e
      map_add' := fun x y ↦ by
        ext U hU
        exact map_add
          ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.map
            (homOfLE ((RationalSubdomain.strongGTopology (K := K) (A := A)).subset hS U hU)).op).hom
          x y
      map_smul' := fun a x ↦ by
        ext U hU
        exact map_smul
          ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.map
            (homOfLE ((RationalSubdomain.strongGTopology (K := K) (A := A)).subset hS U hU)).op).hom
          a x }

@[simp]
theorem gRingedSpaceModuleGluingCocycleEquiv_sec
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S)
    (y : (RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.obj (op V))
    (U : StrongAdmissibleOpen K A) (hU : U ∈ S) :
    (gRingedSpaceModuleGluingCocycleEquiv M hS y).sec U hU =
      ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.map
        (homOfLE ((RationalSubdomain.strongGTopology (K := K) (A := A)).subset hS U hU)).op) y := by
  rfl

@[simp]
theorem gRingedSpaceModuleGluingCocycleEquiv_symm_restrict
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S)
    (c : ModuleGluingCocycle (K := K) (A := A) M hS)
    (U : StrongAdmissibleOpen K A) (hU : U ∈ S) :
    ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.map
        (homOfLE ((RationalSubdomain.strongGTopology (K := K) (A := A)).subset hS U hU)).op)
        ((gRingedSpaceModuleGluingCocycleEquiv M hS).symm c) =
      c.sec U hU := by
  have h := congrArg (fun d ↦ d.sec U hU)
    ((gRingedSpaceModuleGluingCocycleEquiv M hS).apply_symm_apply c)
  exact h

/-- **G-ringed space module gluing cocycle equivalence**: on `affinoidGRingedSpace K A`, for any
`A`-module `M` and any strong-G-topology admissible cover `hS` of `V`:
1. `gRingedSpaceModuleGluingCocycleEquiv M hS` is a `K`-linear bijection from sections over `V`
   to `ModuleGluingCocycle M hS`;
2. on every patch `U ∈ S`, evaluating the cocycle recovers restriction `V → U`;
3. every cocycle `c` glues uniquely to `(gRingedSpaceModuleGluingCocycleEquiv M hS).symm c`. -/
theorem gRingedSpace_moduleGluing_cocycle_equiv
    (M : Type u) [AddCommGroup M] [Module A M]
    {V : StrongAdmissibleOpen K A} {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers V S) :
    Function.Bijective (gRingedSpaceModuleGluingCocycleEquiv (K := K) (A := A) M hS) ∧
      (∀ (y : (RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.obj (op V))
         (U : StrongAdmissibleOpen K A) (hU : U ∈ S),
        (gRingedSpaceModuleGluingCocycleEquiv (K := K) (A := A) M hS y).sec U hU =
          ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.map
            (homOfLE ((RationalSubdomain.strongGTopology (K := K) (A := A)).subset hS U hU)).op)
            y) ∧
      (∀ c : ModuleGluingCocycle (K := K) (A := A) M hS,
        ∃! y : (RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.obj (op V),
          ∀ U (hU : U ∈ S),
            ((RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.map
              (homOfLE ((RationalSubdomain.strongGTopology (K := K) (A := A)).subset hS U hU)).op)
              y = c.sec U hU) := by
  refine ⟨(gRingedSpaceModuleGluingCocycleEquiv M hS).bijective,
    gRingedSpaceModuleGluingCocycleEquiv_sec M hS, ?_⟩
  intro c
  refine ⟨(gRingedSpaceModuleGluingCocycleEquiv M hS).symm c,
    gRingedSpaceModuleGluingCocycleEquiv_symm_restrict M hS c, ?_⟩
  intro y hy
  apply (gRingedSpaceModuleGluingCocycleEquiv M hS).injective
  rw [LinearEquiv.apply_symm_apply]
  ext U hU
  exact hy U hU

/-- Global sections `M` are additively equivalent to module gluing cocycles over any strong
admissible cover `hS` of `⊤` on `affinoidGRingedSpace K A`. -/
noncomputable def moduleEquivModuleGluingCocycleTop
    (M : Type u) [AddCommGroup M] [Module A M]
    {S : Set (StrongAdmissibleOpen K A)}
    (hS : (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers ⊤ S) :
    M ≃+ ModuleGluingCocycle (K := K) (A := A) M hS :=
  ((RationalSubdomain.strongGlobalModuleSectionsLinearEquiv (K := K) (A := A) M).symm.toAddEquiv
    ).trans (gRingedSpaceModuleGluingCocycleEquiv M hS).toAddEquiv

/-- The two-set Laurent cover `{toStrong (laurentLeRational f), toStrong (laurentGeRational f)}`
is a strong-G-topology cover of `⊤` on `affinoidGRingedSpace K A`. -/
theorem strongGTopology_covers_laurentPair (f : A) :
    (RationalSubdomain.strongGTopology (K := K) (A := A)).Covers ⊤
      {StrongAdmissibleOpen.toStrong (RationalSubdomain.laurentLeRational (K := K) f),
        StrongAdmissibleOpen.toStrong (RationalSubdomain.laurentGeRational (K := K) f)} := by
  have hrat : (RationalSubdomain.rationalGTopology (K := K) (A := A)).Covers ⊤
      {RationalSubdomain.laurentLeRational (K := K) f,
        RationalSubdomain.laurentGeRational (K := K) f} := by
    rw [RationalSubdomain.rationalGTopology_covers_iff_of_finite
      ((Set.finite_singleton _).insert _)]
    ext x
    simp only [Set.mem_sUnion, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_exists_and_eq_and]
    constructor
    · intro _; trivial
    · intro _
      rcases le_total (pointNorm K x f) 1 with hle | hge
      · refine ⟨RationalSubdomain.laurentLeRational (K := K) f, Or.inl rfl, ?_⟩
        rw [RationalSubdomain.coe_laurentLeRational]
        exact (PaperLib.AffinoidSubdomain.mem_laurentLe (K := K) (f := f) (x := x)).mpr hle
      · refine ⟨RationalSubdomain.laurentGeRational (K := K) f, Or.inr rfl, ?_⟩
        rw [RationalSubdomain.coe_laurentGeRational]
        exact (PaperLib.AffinoidSubdomain.mem_laurentGe (K := K) (f := f) (x := x)).mpr hge
  have hcov := (RationalSubdomain.strongToRationalId (K := K) (A := A)).covers_comap hrat
  simpa [Set.image_insert_eq, Set.image_singleton, RationalSubdomain.strongToRationalId_comap,
    StrongAdmissibleOpen.toStrong_top] using hcov

/-- Specialization of `moduleEquivModuleGluingCocycleTop` to the two-set Laurent cover
`{|f| ≤ 1}, {|f| ≥ 1}` on `affinoidGRingedSpace K A`. -/
noncomputable def gRingedSpaceModuleGluingLaurentPairEquiv
    (M : Type u) [AddCommGroup M] [Module A M] (f : A) :
    M ≃+ ModuleGluingCocycle (K := K) (A := A) M
      (strongGTopology_covers_laurentPair (K := K) f) :=
  moduleEquivModuleGluingCocycleTop M (strongGTopology_covers_laurentPair (K := K) f)

end ModuleGluingCocycleAPI

/-! ### Section 6: Non-Degenerate Witnesses on the 1-Variable Tate Algebra -/

section NonDegenerateWitnesses

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local instance instFactIsAffinoidAlgebraTateRationalGluingBridge {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K
      (MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate

/-- On the 1-variable Tate algebra `T₁ = K⟨X₀⟩`, the two-set Laurent cover for `X₀` has a
non-trivial module gluing cocycle equivalence for `M = T₁` with `X₀ ≠ 0` mapping to a nonzero
cocycle. -/
theorem exists_nontrivial_laurentPair_gluing_witness_tateOne :
    let T₁ := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
    let X₀ : T₁ := ⟨MvPowerSeries.X 0, MvPowerSeries.isRestricted_X _ 0⟩
    ∃ c : ModuleGluingCocycle (K := K) (A := T₁) T₁
        (strongGTopology_covers_laurentPair (K := K) X₀),
      c ≠ 0 ∧
      (gRingedSpaceModuleGluingLaurentPairEquiv (K := K) T₁ X₀).symm c = X₀ := by
  intro T₁ X₀
  have hXne : X₀ ≠ 0 := by
    intro h0
    have hcoeff : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1) X₀.1 =
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1) (0 : MvPowerSeries (Fin 1) K) :=
      congrArg (fun p : T₁ ↦ MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1) p.1) h0
    simp [X₀] at hcoeff
  let e := gRingedSpaceModuleGluingLaurentPairEquiv (K := K) T₁ X₀
  refine ⟨e X₀, ?_, e.symm_apply_apply X₀⟩
  intro h0
  exact hXne (e.injective (h0.trans (map_zero e).symm))

/-- On the 1-variable Tate algebra `T₁ = K⟨X₀⟩`, the canonical-topology restriction along
`laurentLe X₀ ≤ ⊤` sends `⊤.toSections X₀` to `(laurentLe X₀).toSections X₀`, with both
subdomains open in `canonicalTopology K T₁`. -/
theorem exists_nontrivial_canonicalPresheafRestrictHom_witness_tateOne :
    let T₁ := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
    let X₀ : T₁ := ⟨MvPowerSeries.X 0, MvPowerSeries.isRestricted_X _ 0⟩
    let U : AffinoidSubdomain K T₁ := PaperLib.AffinoidSubdomain.laurentLe (K := K) X₀
    IsOpen[AffinoidSubdomain.canonicalTopology K T₁] (U : Set (MaximalSpectrum T₁)) ∧
      canonicalPresheafRestrictHom (le_top : U ≤ ⊤) ((⊤ : AffinoidSubdomain K T₁).toSections X₀) =
        U.toSections X₀ := by
  intro T₁ X₀ U
  have h := canonicalTopology_presheaf_restriction_hom (K := K) (A := T₁) (le_top : U ≤ ⊤)
  exact ⟨h.1, h.2.2.2.2 X₀⟩

end NonDegenerateWitnesses

end RigidGeometry.AdicTateInterop
