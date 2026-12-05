module

public import PaperLib.RepresentationTheory.SmoothAdmissible.Abelian
public import PaperLib.RepresentationTheory.SmoothAdmissible.AlgebraicHaar.Basic
public import PaperLib.RepresentationTheory.SmoothAdmissible.AlgebraicHaar.Frobenius
public import PaperLib.RepresentationTheory.SmoothAdmissible.AlgebraicHaar.QuotientIntegral
public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.OpenSubgroup
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Projective Generators and Enough Projectives in `Rep.Smooth`

This module proves exactness of `U`-invariants `M ↦ M^U` on smooth representations for compact open
subgroups `U` of `R`-invertible pro-order, constructs arbitrary small coproducts (`directSumCofan`)
and normalized left-averaging idempotents on `c-Ind_⊥^H (trivial A ⊥ V)`, establishes projectivity
of `c-Ind_U^H (trivial A U V)` and `rightRegularCcObj A H` (`C_c^∞(H, A)`) when `H` is
first-countable and nonarchimedean, and deduces `EnoughProjectives` and `HasExt` for
`Rep.Smooth.{u, v, max u v w} A H`.

## Main declarations

* `Representation.surjective_invariants_of_surjective_of_isProOrderInvertible`: taking
  `U`-invariants preserves surjections of smooth `A`-linear representations when
  `U.IsProOrderInvertible R`.
* `Rep.Smooth.epi_iff_surjective`, `Rep.Smooth.mono_iff_injective`: epimorphisms and monomorphisms
  in `Rep.Smooth A G` coincide with surjective and injective intertwining maps.
* `Rep.Smooth.compactSmoothIndOpenTrivialObj`, `Rep.Smooth.trivialIntertwiningEquivInvariants`,
  `Rep.Smooth.projective_compactSmoothInd_openSubgroup_trivial`,
  `Rep.Smooth.projective_compactSmoothInd_openSubgroup_trivial_self`: projectivity of
  `c-Ind_U^H (trivial A U V)` for pro-order-invertible open `U ≤ H` and projective `A`-modules `V`.
* `Representation.directSumLof`, `Rep.Smooth.directSumCofan`, `Rep.Smooth.directSumCofanIsColimit`,
  `Rep.Smooth.instIsClosedUnderCoproductsIsSmooth`, `Rep.Smooth.projective_directSumCofan_pt`:
  explicit arbitrary small coproducts in `Rep.Smooth A G` and preservation of projectivity.
* `Representation.exists_leftInvariant_openSubgroup_compactSmoothInd_bot`,
  `Representation.openTrivialToBot`, `Representation.leftAvgToOpenTrivial`,
  `Representation.leftAvgEnd`, `Representation.leftAvgEnd_eq_self_of_leftInv`,
  `Representation.leftAvgToOpenTrivial_comp_openTrivialToBot`,
  `Representation.leftAvgEnd_comp_of_le`: normalized left-averaging projections and idempotent
  absorption laws on `c-Ind_⊥^H (trivial A ⊥ V)`.
* `Rep.Smooth.compactSmoothIndBotTrivialObj`, `Rep.Smooth.rightRegularCcObj`,
  `Rep.Smooth.projective_compactSmoothIndBotTrivialObj`, `Rep.Smooth.projective_rightRegularCc`,
  `Rep.Smooth.exists_epi_directSum_compactSmoothIndBotTrivialObj`,
  `Rep.Smooth.enoughProjectives_repSmooth`, `Rep.Smooth.hasExt_repSmooth`: projectivity of
  `C_c^∞(H, A)`, projective generator presentation, `EnoughProjectives`, and `HasExt`.
-/

public section

open CategoryTheory Limits
open scoped DirectSum Pointwise Topology
universe u₀ u v w w'

/-! ### 1. Exactness of pro-order-invertible invariants and open-subgroup projectivity -/

namespace Representation
section ProOrderInvariants
variable {R : Type u₀} {A : Type u} {H : Type v} {M N : Type*}
  [CommRing R] [CommRing A] [Algebra R A] [Group H] [TopologicalSpace H]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
private theorem exists_normalCore_openSubgroup [IsTopologicalGroup H] {U : OpenSubgroup H}
    (hU : IsCompact (U : Set H)) (V₀ : OpenSubgroup H) :
    ∃ P : OpenSubgroup H, P ≤ V₀ ∧ P ≤ U ∧ (P.toSubgroup.subgroupOf U.toSubgroup).Normal := by
  set M₀ : Subgroup U.toSubgroup := (V₀.toSubgroup.subgroupOf U.toSubgroup).normalCore
  have hM : IsOpen (M₀ : Set U.toSubgroup) :=
    isOpen_normalCore_of_isOpen_subgroup hU _ (V₀.isOpen.preimage continuous_subtype_val)
  let P : OpenSubgroup H := ⟨M₀.map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ hM⟩
  have hPM : P.toSubgroup.subgroupOf U.toSubgroup = M₀ := SetLike.ext fun u ↦ by
    simp only [P, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨fun ⟨z, hz, hzu⟩ ↦ Subtype.ext hzu ▸ hz, fun hu ↦ ⟨u, hu, rfl⟩⟩
  exact ⟨P, fun x ⟨y, hy, hyx⟩ ↦ hyx ▸ Subgroup.mem_subgroupOf.mp (Subgroup.normalCore_le _ hy),
    fun x ⟨y, _, hyx⟩ ↦ hyx ▸ y.2, hPM ▸ Subgroup.normalCore_normal _⟩

/-- Taking `U`-invariants `M ↦ M^U` preserves surjections of smooth `A`-linear `H`-representations
whenever `U` has `R`-invertible pro-order (`U.IsProOrderInvertible R`). -/
theorem surjective_invariants_of_surjective_of_isProOrderInvertible [IsTopologicalGroup H]
    {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R)
    {ρ : Representation A H M} {σ : Representation A H N} (hρ : ρ.IsSmooth)
    {f : IntertwiningMap ρ σ} (hf : Function.Surjective f) :
    Function.Surjective (f.toLinearMap.restrict fun x (hx : x ∈ invariants (ρ.comp U.subtype)) ↦
      (mem_invariants (σ.comp U.subtype) (f x)).mpr fun u ↦ by
        simpa [IntertwiningMap.isIntertwining] using
          congrArg f ((mem_invariants (ρ.comp U.subtype) x).mp hx u)) := by
  rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := hf y
  obtain ⟨W, hWx⟩ := isSmooth_iff.mp hρ x
  obtain ⟨V, hVW, hVU, hV_norm⟩ := exists_normalCore_openSubgroup hU.isCompact W
  let VU : Subgroup U.toSubgroup := V.toSubgroup.subgroupOf U.toSubgroup
  have : VU.Normal := hV_norm
  have : VU.FiniteIndex :=
    finiteIndex_of_isOpen_subgroup hU.isCompact VU (V.isOpen.preimage continuous_subtype_val)
  let finQ : Fintype (U.toSubgroup ⧸ VU) := Fintype.ofFinite _
  have hunitR : IsUnit ((VU.index : ℕ) : R) := hU.isUnit_index V hVU
  let c : A := algebraMap R A ((hunitR.unit⁻¹ : Rˣ) : R)
  let term : U.toSubgroup ⧸ VU → M :=
    Quotient.lift (fun u : U.toSubgroup ↦ ρ (u : H) x) fun u₁ u₂ hrel ↦ by
      have hmem : (u₁ : H)⁻¹ * (u₂ : H) ∈ V := by
        simpa [VU, Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp hrel
      calc ρ (u₁ : H) x = ρ (u₁ : H) (ρ ((u₁ : H)⁻¹ * (u₂ : H)) x) := by rw [hWx _ (hVW hmem)]
        _ = ρ (u₂ : H) x := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  refine ⟨⟨c • ∑ q : U.toSubgroup ⧸ VU, term q, (mem_invariants _ _).mpr fun u₀ ↦ ?_⟩,
    Subtype.ext ?_⟩
  · change ρ (u₀ : H) (c • ∑ q : U.toSubgroup ⧸ VU, term q) = c • ∑ q : U.toSubgroup ⧸ VU, term q
    rw [map_smul, map_sum]; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk u₀)) _ _ fun q ↦
      Quotient.inductionOn q fun u ↦ ?_
    change ρ (u₀ : H) (ρ (u : H) x) = ρ ((u₀ * u : U.toSubgroup) : H) x
    rw [← mul_apply_eq_comp, ← map_mul]; rfl
  · change f (c • ∑ q : U.toSubgroup ⧸ VU, term q) = f x
    rw [map_smul, map_sum]
    have hterm_f : ∀ q : U.toSubgroup ⧸ VU, f (term q) = f x := fun q ↦
      Quotient.inductionOn q fun u ↦ (IntertwiningMap.isIntertwining _ _ f (u : H) x).trans
        ((mem_invariants (σ.comp U.subtype) (f x)).mp hy u)
    simp only [hterm_f, Finset.sum_const, Finset.card_univ]
    have hcard : @Fintype.card (U.toSubgroup ⧸ VU) finQ = VU.index :=
      (@Nat.card_eq_fintype_card (U.toSubgroup ⧸ VU) finQ).symm.trans
        (Subgroup.index_eq_card VU).symm
    have hmulR : (((hunitR.unit⁻¹ : Rˣ) : R) * (VU.index : R)) = 1 := by
      simpa only [IsUnit.unit_spec] using hunitR.val_inv_mul
    rw [hcard, ← Nat.cast_smul_eq_nsmul A VU.index (f x), smul_smul,
      show c * (VU.index : A) = 1 by
        dsimp only [c]; rw [← map_natCast (algebraMap R A) VU.index, ← map_mul, hmulR, map_one],
      one_smul]
end ProOrderInvariants
/-- Canonical `i`-th summand inclusion `V i → ⨁ j, V j` as a `G`-intertwining map. -/
@[expose] noncomputable def directSumLof {k G ι : Type*} [Semiring k] [Monoid G] [DecidableEq ι]
    {V : ι → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module k (V j)]
    (ρ : ∀ j, Representation k G (V j)) (i : ι) :
    IntertwiningMap (ρ i) (directSum ρ) where
  toLinearMap := DirectSum.lof k ι V i
  isIntertwining' _ := LinearMap.ext fun _ ↦ by simp [directSum_apply]

/-- Evaluation of `Representation.directSumLof` on `v : V i`. -/
@[simp, grind =]
theorem coe_directSumLof_apply {k G ι : Type*} [Semiring k] [Monoid G] [DecidableEq ι]
    {V : ι → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module k (V j)]
    (ρ : ∀ j, Representation k G (V j)) (i : ι) (v : V i) :
    directSumLof ρ i v = DirectSum.lof k ι V i v := rfl

@[simp]
theorem toLinearMap_directSumLof {k G ι : Type*} [Semiring k] [Monoid G] [DecidableEq ι]
    {V : ι → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module k (V j)]
    (ρ : ∀ j, Representation k G (V j)) (i : ι) :
    (directSumLof ρ i).toLinearMap = DirectSum.lof k ι V i := rfl
end Representation
namespace Rep.Smooth
section MorphismCharacterization
variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
/-- Epimorphisms in `Rep.Smooth A G` coincide with surjective intertwining maps. -/
theorem epi_iff_surjective {M N : Rep.Smooth.{u, v, w} A G} (f : M ⟶ N) :
    Epi f ↔ Function.Surjective f.hom.hom := by
  let P : ObjectProperty (Rep.{w} A G) := fun X ↦ X.ρ.IsSmooth
  have := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  exact ⟨fun _ ↦ (Rep.epi_iff_surjective f.hom).mp (inferInstanceAs (Epi (P.ι.map f))),
    fun hf ↦ P.ι.epi_of_epi_map ((Rep.epi_iff_surjective f.hom).mpr hf)⟩

/-- Monomorphisms in `Rep.Smooth A G` coincide with injective intertwining maps. -/
theorem mono_iff_injective {M N : Rep.Smooth.{u, v, w} A G} (f : M ⟶ N) :
    Mono f ↔ Function.Injective f.hom.hom := by
  let P : ObjectProperty (Rep.{w} A G) := fun X ↦ X.ρ.IsSmooth
  have := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  exact ⟨fun _ ↦ (Rep.mono_iff_injective f.hom).mp (inferInstanceAs (Mono (P.ι.map f))),
    fun hf ↦ P.ι.mono_of_mono_map ((Rep.mono_iff_injective f.hom).mpr hf)⟩
end MorphismCharacterization
section OpenSubgroupProjective
variable {R : Type u₀} {A : Type u} {H : Type v}
  [CommRing R] [CommRing A] [Algebra R A]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
/-- The compactly induced representation `c-Ind_U^H (trivial A U V)` from an open subgroup `U ≤ H`
bundled as an object of `Rep.Smooth A H`. -/
@[expose] def compactSmoothIndOpenTrivialObj (U : OpenSubgroup H) (V : Type w)
    [AddCommGroup V] [Module A V] : Rep.Smooth.{u, v, max v w} A H :=
  ⟨Rep.of (Representation.compactSmoothInd U.toSubgroup
      (Representation.trivial A U.toSubgroup V)),
    Representation.isSmooth_compactSmoothInd _ _⟩

/-- Unfolding definition of `Rep.Smooth.compactSmoothIndOpenTrivialObj`. -/
theorem compactSmoothIndOpenTrivialObj_def (U : OpenSubgroup H) (V : Type w)
    [AddCommGroup V] [Module A V] :
    (compactSmoothIndOpenTrivialObj (A := A) U V).obj =
      Rep.of (Representation.compactSmoothInd U.toSubgroup
        (Representation.trivial A U.toSubgroup V)) := rfl

/-- Intertwining maps from `trivial A G V` into a `G`-representation `ρ` identify `A`-linearly
with `A`-linear maps from `V` into the `G`-invariants `invariants ρ`. -/
@[expose] noncomputable def trivialIntertwiningEquivInvariants {G : Type*} [Group G]
    (V : Type*) [AddCommGroup V] [Module A V] {M : Type*} [AddCommGroup M] [Module A M]
    (ρ : Representation A G M) :
    Representation.IntertwiningMap (Representation.trivial A G V) ρ ≃ₗ[A]
      (V →ₗ[A] ρ.invariants) where
  toFun f := f.toLinearMap.codRestrict ρ.invariants fun v ↦
    (Representation.mem_invariants ρ (f v)).mpr fun g ↦ by
      simpa [Representation.IntertwiningMap.isIntertwining] using
        (congrArg (· v) (f.isIntertwining' g)).symm
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl
  invFun l :=
    { toLinearMap := ρ.invariants.subtype.comp l
      isIntertwining' g := LinearMap.ext fun v ↦ by
        simpa using ((Representation.mem_invariants ρ (l v : M)).mp (l v).2 g).symm }
  left_inv _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := LinearMap.ext fun _ ↦ Subtype.ext rfl

@[simp, grind =]
theorem coe_trivialIntertwiningEquivInvariants_apply {G : Type*} [Group G]
    (V : Type*) [AddCommGroup V] [Module A V] {M : Type*} [AddCommGroup M] [Module A M]
    (ρ : Representation A G M)
    (f : Representation.IntertwiningMap (Representation.trivial A G V) ρ) (v : V) :
    ((trivialIntertwiningEquivInvariants V ρ f v : ρ.invariants) : M) = f v := by
  simp [trivialIntertwiningEquivInvariants]

@[simp, grind =]
theorem coe_trivialIntertwiningEquivInvariants_symm_apply {G : Type*} [Group G]
    (V : Type*) [AddCommGroup V] [Module A V] {M : Type*} [AddCommGroup M] [Module A M]
    (ρ : Representation A G M) (l : V →ₗ[A] ρ.invariants) (v : V) :
    (trivialIntertwiningEquivInvariants V ρ).symm l v = (l v : M) := by
  simp [trivialIntertwiningEquivInvariants]

/-- Whenever `U ≤ H` is an open subgroup of `R`-invertible pro-order and `V` is a projective
`A`-module, `compactSmoothIndOpenTrivialObj U V` is projective in `Rep.Smooth A H`. -/
theorem projective_compactSmoothInd_openSubgroup_trivial {U : OpenSubgroup H}
    (hU : U.IsProOrderInvertible R) (V : Type w) [AddCommGroup V] [Module A V]
    [Module.Projective A V] :
    Projective (compactSmoothIndOpenTrivialObj (A := A) U V) := by
  refine ⟨fun {E X} φ π hπ ↦ ?_⟩
  have htriv : (Representation.trivial A U.toSubgroup V).IsSmooth :=
    Representation.isSmooth_iff.mpr fun _ ↦ ⟨⊤, fun _ _ ↦ rfl⟩
  let eE := (Representation.compactSmoothIndFrobeniusEquiv U htriv E.obj.ρ).trans
    (trivialIntertwiningEquivInvariants V (E.obj.ρ.comp U.subtype))
  let eX := (Representation.compactSmoothIndFrobeniusEquiv U htriv X.obj.ρ).trans
    (trivialIntertwiningEquivInvariants V (X.obj.ρ.comp U.subtype))
  let πInv : Representation.invariants (E.obj.ρ.comp U.subtype) →ₗ[A]
      Representation.invariants (X.obj.ρ.comp U.subtype) :=
    π.hom.hom.toLinearMap.restrict fun x hx ↦
      (Representation.mem_invariants (X.obj.ρ.comp U.subtype) (π.hom.hom x)).mpr fun u ↦ by
        simpa [Representation.IntertwiningMap.isIntertwining] using
          congrArg π.hom.hom ((Representation.mem_invariants (E.obj.ρ.comp U.subtype) x).mp hx u)
  obtain ⟨lLift, hlLift⟩ := Module.projective_lifting_property πInv (eX φ.hom.hom)
    (Representation.surjective_invariants_of_surjective_of_isProOrderInvertible hU E.property
      ((epi_iff_surjective π).mp hπ))
  refine ⟨ObjectProperty.homMk (Rep.ofHom (eE.symm lLift)), hom_ext_apply fun F ↦
    congrArg (· F) (eX.injective <| LinearMap.ext fun v ↦ Subtype.ext ?_)⟩
  exact (show ((eX (π.hom.hom.comp (eE.symm lLift)) v :
      Representation.invariants (X.obj.ρ.comp U.subtype)) : X.obj.V) =
      (πInv (lLift v) : X.obj.V) by
    simp [eX, eE, πInv, Representation.compactSmoothIndFrobeniusEquiv_apply,
      Representation.IntertwiningMap.comp_apply]).trans
    (congrArg Subtype.val (LinearMap.congr_fun hlLift v))

/-- Specialization: `c-Ind_U^H (trivial A U A)` is projective in `Rep.Smooth A H` whenever `U`
has `R`-invertible pro-order. -/
theorem projective_compactSmoothInd_openSubgroup_trivial_self {U : OpenSubgroup H}
    (hU : U.IsProOrderInvertible R) :
    Projective (compactSmoothIndOpenTrivialObj (A := A) U A) :=
  projective_compactSmoothInd_openSubgroup_trivial hU A
end OpenSubgroupProjective

/-! ### 2. Arbitrary small coproducts (direct sums) in `Rep.Smooth A G` -/
section Coproducts
variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
/-- Explicit coproduct cocone in `Rep.Smooth A G` realized on `Representation.directSum`. -/
@[expose] noncomputable def directSumCofan {ι : Type w'} [DecidableEq ι]
    (X : ι → Rep.Smooth.{u, v, max w w'} A G) : Cofan X :=
  Cofan.mk ⟨Rep.of (Representation.directSum fun i ↦ (X i).obj.ρ),
      Representation.isSmooth_directSum_iff.mpr fun i ↦ (X i).property⟩
    fun i ↦ ObjectProperty.homMk (Rep.ofHom (Representation.directSumLof (fun j ↦ (X j).obj.ρ) i))

/-- `directSumCofan X` is a colimit cocone in `Rep.Smooth A G`. -/
noncomputable def directSumCofanIsColimit {ι : Type w'} [DecidableEq ι]
    (X : ι → Rep.Smooth.{u, v, max w w'} A G) : IsColimit (directSumCofan X) :=
  Cofan.IsColimit.mk (directSumCofan X)
    (fun s ↦ ObjectProperty.homMk <| Rep.ofHom
      { toLinearMap := DirectSum.toModule A ι s.pt.obj.V fun i ↦ (s.inj i).hom.hom.toLinearMap
        isIntertwining' g := by
          apply DirectSum.linearMap_ext A; intro i; ext v
          simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof,
            DirectSum.toModule_lof]
          exact Representation.IntertwiningMap.isIntertwining _ _ (s.inj i).hom.hom g v })
    (fun _ _ ↦ hom_ext_apply fun _ ↦ by
      simp [directSumCofan, ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp])
    (fun s m hm ↦ hom_ext_apply fun x ↦ by
      have hlin : m.hom.hom.toLinearMap =
          DirectSum.toModule A ι s.pt.obj.V fun j ↦ (s.inj j).hom.hom.toLinearMap := by
        apply DirectSum.linearMap_ext A; intro i; ext v
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
        exact congrArg (fun f : X i ⟶ s.pt ↦ f.hom.hom v) (hm i)
      exact congrArg (fun φ : (⨁ j, (X j).obj.V) →ₗ[A] s.pt.obj.V ↦ φ x) hlin)

/-- Smooth representations in `Rep.{w} A G` are closed under `w`-small coproducts, giving
`HasColimitsOfShape (Discrete ι) (Rep.Smooth.{u, v, w} A G)` for all `ι : Type w`. -/
instance instIsClosedUnderCoproductsIsSmooth (ι : Type w) :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (fun M : Rep.{w} A G ↦ M.ρ.IsSmooth) (Discrete ι) :=
  ObjectProperty.IsClosedUnderColimitsOfShape.mk' <| by
    rintro _ ⟨F, hF⟩; classical
    let cS := directSumCofan.{u, v, w, w} fun i : ι ↦ (⟨F.obj ⟨i⟩, hF ⟨i⟩⟩ : Rep.Smooth A G)
    let ptRep : Rep.{w} A G := Rep.of (Representation.directSum fun i : ι ↦ (F.obj ⟨i⟩).ρ)
    let injRep (i : ι) : F.obj ⟨i⟩ ⟶ ptRep :=
      Rep.ofHom (Representation.directSumLof (fun j : ι ↦ (F.obj ⟨j⟩).ρ) i)
    let cc : Cocone F := { pt := ptRep, ι := Discrete.natTrans fun ⟨i⟩ ↦ injRep i }
    let hc : IsColimit (Cofan.mk ptRep injRep) :=
      Cofan.IsColimit.mk _
        (fun s ↦ Rep.ofHom
          { toLinearMap := DirectSum.toModule A ι s.pt.V fun i ↦ (s.inj i).hom.toLinearMap
            isIntertwining' g := by
              apply DirectSum.linearMap_ext A; intro i; ext v
              simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof,
                DirectSum.toModule_lof]
              exact Representation.IntertwiningMap.isIntertwining _ _ (s.inj i).hom g v })
        (fun s i ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦ by
          change DirectSum.toModule A ι s.pt.V (fun j ↦ (s.inj j).hom.toLinearMap)
            (DirectSum.lof A ι (fun j ↦ (F.obj ⟨j⟩).V) i v) = (s.inj i).hom v
          rw [DirectSum.toModule_lof]; rfl)
        (fun s m hm ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <| by
          apply DirectSum.linearMap_ext A; intro i; ext v
          have hi : m.hom (DirectSum.lof A ι (fun j ↦ (F.obj ⟨j⟩).V) i v) = (s.inj i).hom v :=
            congrArg (fun f : F.obj ⟨i⟩ ⟶ s.pt ↦ f.hom v) (hm i)
          exact hi.trans (by
            change (s.inj i).hom v = DirectSum.toModule A ι s.pt.V
              (fun j ↦ (s.inj j).hom.toLinearMap) (DirectSum.lof A ι (fun j ↦ (F.obj ⟨j⟩).V) i v)
            rw [DirectSum.toModule_lof]; rfl))
    let hcc : IsColimit cc :=
      { desc s := hc.desc (Cofan.mk s.pt fun i ↦ s.ι.app ⟨i⟩)
        fac s := fun ⟨i⟩ ↦ hc.fac (Cofan.mk s.pt fun j ↦ s.ι.app ⟨j⟩) ⟨i⟩
        uniq s m hm := hc.uniq (Cofan.mk s.pt fun j ↦ s.ι.app ⟨j⟩) m fun ⟨j⟩ ↦ hm ⟨j⟩ }
    exact ObjectProperty.prop_of_iso (P := fun M : Rep.{w} A G ↦ M.ρ.IsSmooth)
      (colimit.isoColimitCocone ⟨cc, hcc⟩).symm cS.pt.property

/-- If every `X i` is projective in `Rep.Smooth A G`, then the explicit direct sum
`(directSumCofan X).pt` is projective in `Rep.Smooth A G`. -/
theorem projective_directSumCofan_pt {ι : Type w'} [DecidableEq ι]
    (X : ι → Rep.Smooth.{u, v, max w w'} A G) [∀ i, Projective (X i)] :
    Projective (directSumCofan X).pt :=
  ⟨fun {_ _} φ π _ ↦ ⟨Cofan.IsColimit.desc (directSumCofanIsColimit X)
    (fun i ↦ Projective.factorThru ((directSumCofan X).inj i ≫ φ) π),
    Cofan.IsColimit.hom_ext (directSumCofanIsColimit X) _ _ fun i ↦
      (Cofan.IsColimit.fac_assoc (directSumCofanIsColimit X) _ i _).trans
        (Projective.factorThru_comp ((directSumCofan X).inj i ≫ φ) π)⟩⟩
end Coproducts
end Rep.Smooth

/-! ### 3. Left-averaging idempotents, `rightRegularCc` projectivity, and `EnoughProjectives` -/
namespace Representation
section LeftInvariantHelper
variable {A : Type u} {H : Type v} {V : Type w}
  [CommRing A] [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  [AddCommGroup V] [Module A V]
/-- Every compactly supported right-smooth function `φ ∈ c-Ind_⊥^H (trivial A ⊥ V)` on a
nonarchimedean group `H` is also left-invariant under some open subgroup `N ≤ H`. -/
theorem exists_leftInvariant_openSubgroup_compactSmoothInd_bot
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V)) :
    ∃ N : OpenSubgroup H, ∀ n ∈ N, ∀ x : H, (φ : H → V) (n * x) = (φ : H → V) x := by
  obtain ⟨⟨_, W, hRW⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp φ.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun c : H ↦ (fun w : H ↦ c * w) '' (W : Set H))
    (fun c ↦ isOpenMap_mul_left c (W : Set H) W.isOpen)
    (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, 1, W.one_mem, mul_one c⟩)
  have hexN : ∀ t : Finset H, ∃ N : OpenSubgroup H, ∀ b ∈ t,
      N ≤ W.comap (MulAut.conj b⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj b⁻¹) := by
    classical
    intro t; induction t using Finset.induction_on with
    | empty => exact ⟨⊤, fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)⟩
    | insert b₀ s' _ ih =>
      obtain ⟨N', hN'⟩ := ih
      refine ⟨W.comap (MulAut.conj b₀⁻¹ : H →* H)
          (IsTopologicalGroup.continuous_conj b₀⁻¹) ⊓ N', fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact inf_le_left
      · exact le_trans inf_le_right (hN' b hb')
  obtain ⟨N, hNs⟩ := hexN s
  have hstep : ∀ y : H, y ∈ Function.support (φ : H → V) → ∀ m ∈ N,
      (φ : H → V) (m * y) = (φ : H → V) y := fun y hy m hm ↦ by
    rcases Set.mem_mul.mp (hsupp hy) with ⟨z, hz, c, hcC, rfl⟩
    rw [Subgroup.mem_bot.mp hz, one_mul]
    rcases Set.mem_iUnion₂.mp (hs hcC) with ⟨b, hbs, w, hwW, rfl⟩
    calc (φ : H → V) (m * (b * w)) = (φ : H → V) (b * ((b⁻¹ * m * b) * w)) := by group
      _ = (φ : H → V) b :=
          hRW _ (W.mul_mem ((OpenSubgroup.mem_comap_conj_inv W b m).mp (hNs b hbs hm)) hwW) b
      _ = (φ : H → V) (b * w) := (hRW w hwW b).symm
  refine ⟨N, fun n hn x ↦ ?_⟩
  by_cases hx : (φ : H → V) x = 0
  · by_cases hnx : (φ : H → V) (n * x) = 0
    · exact hnx.trans hx.symm
    · have := hstep (n * x) hnx n⁻¹ (N.inv_mem hn)
      rw [inv_mul_cancel_left, hx] at this; exact False.elim (hnx this.symm)
  · exact hstep x hx n hn

omit [NonarchimedeanGroup H] in
private theorem sum_quotient_out_fiber_openSubgroup {U M N : OpenSubgroup H} (hMN : M ≤ N)
    [Fintype (U.toSubgroup ⧸ M.toSubgroup.subgroupOf U.toSubgroup)]
    [Fintype (U.toSubgroup ⧸ N.toSubgroup.subgroupOf U.toSubgroup)]
    (hMnorm : (M.toSubgroup.subgroupOf U.toSubgroup).Normal)
    (hNnorm : (N.toSubgroup.subgroupOf U.toSubgroup).Normal) (f : U.toSubgroup → V)
    (hfN : ∀ (u : U.toSubgroup) (n : N.toSubgroup.subgroupOf U.toSubgroup), f (u * n.1) = f u) :
    ∃ d : ℕ, (M.toSubgroup.subgroupOf U.toSubgroup).index =
        (N.toSubgroup.subgroupOf U.toSubgroup).index * d ∧
      (∑ q : U.toSubgroup ⧸ M.toSubgroup.subgroupOf U.toSubgroup, f q.out) =
        d • ∑ i : U.toSubgroup ⧸ N.toSubgroup.subgroupOf U.toSubgroup, f i.out := by
  classical
  let MU : Subgroup U.toSubgroup := M.toSubgroup.subgroupOf U.toSubgroup
  let NU : Subgroup U.toSubgroup := N.toSubgroup.subgroupOf U.toSubgroup
  have : MU.Normal := hMnorm; have : NU.Normal := hNnorm
  let π : U.toSubgroup ⧸ MU →* U.toSubgroup ⧸ NU :=
    QuotientGroup.map MU NU (MonoidHom.id _) fun _ hx ↦ hMN hx
  let K : Subgroup (U.toSubgroup ⧸ MU) := π.ker
  let _ : Fintype K := Fintype.ofFinite K
  have hg : ∀ q : U.toSubgroup ⧸ MU, f q.out = f (π q).out := fun q ↦ by
    have hrel : (π q).out⁻¹ * q.out ∈ NU := by
      rw [← QuotientGroup.eq]; change QuotientGroup.mk (π q).out = π (QuotientGroup.mk q.out)
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
    conv_lhs => rw [show q.out = (π q).out * ((π q).out⁻¹ * q.out) by group]
    exact hfN (π q).out ⟨_, hrel⟩
  have hfib_card : ∀ i : U.toSubgroup ⧸ NU,
      Fintype.card {q : U.toSubgroup ⧸ MU // π q = i} = Fintype.card K := fun i ↦
    let q₀ : U.toSubgroup ⧸ MU := QuotientGroup.mk i.out
    have hπq₀ : π q₀ = i := QuotientGroup.out_eq' i
    Fintype.card_congr
      { toFun := fun q ↦ ⟨q₀⁻¹ * q.1, by simp [K, MonoidHom.mem_ker, hπq₀, q.2]⟩
        invFun := fun k ↦ ⟨q₀ * k.1, by simp [map_mul, hπq₀, MonoidHom.mem_ker.mp k.2]⟩
        left_inv := fun q ↦ Subtype.ext (mul_inv_cancel_left q₀ q.1)
        right_inv := fun k ↦ Subtype.ext (inv_mul_cancel_left q₀ k.1) }
  refine ⟨Fintype.card K, ?_, ?_⟩
  · have hcardM : Fintype.card (U.toSubgroup ⧸ MU) = MU.index :=
      Nat.card_eq_fintype_card.symm.trans (Subgroup.index_eq_card MU).symm
    have hcardN : Fintype.card (U.toSubgroup ⧸ NU) = NU.index :=
      Nat.card_eq_fintype_card.symm.trans (Subgroup.index_eq_card NU).symm
    have htot : Fintype.card (U.toSubgroup ⧸ MU) =
        ∑ i : U.toSubgroup ⧸ NU, Fintype.card {q : U.toSubgroup ⧸ MU // π q = i} := by
      rw [← Finset.card_univ]; simp_rw [Fintype.card_subtype]
      exact Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _
    rw [← hcardM, ← hcardN, htot]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · simp_rw [hg]
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (U.toSubgroup ⧸ MU)))
      (g := π) (t := (Finset.univ : Finset (U.toSubgroup ⧸ NU)))
      (fun _ _ ↦ Finset.mem_univ _) (fun q ↦ f (π q).out)).symm
    refine h1.trans ((Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.smul_sum.symm)
    calc ∑ q ∈ (Finset.univ : Finset (U.toSubgroup ⧸ MU)).filter (fun q ↦ π q = i), f (π q).out
        = ∑ q ∈ (Finset.univ : Finset (U.toSubgroup ⧸ MU)).filter (fun q ↦ π q = i), f i.out :=
          Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
      _ = ((Finset.univ : Finset (U.toSubgroup ⧸ MU)).filter (fun q ↦ π q = i)).card • f i.out :=
          Finset.sum_const (f i.out)
      _ = Fintype.card K • f i.out := by rw [← Fintype.card_subtype, hfib_card i]

/-- Canonical `H`-equivariant inclusion `c-Ind_U^H (trivial A U V) → c-Ind_⊥^H (trivial A ⊥ V)`
for a compact open subgroup `U ≤ H` (identity on underlying functions `H → V`). -/
@[expose] def openTrivialToBot {U : OpenSubgroup H} (hUc : IsCompact (U : Set H)) :
    IntertwiningMap
      (compactSmoothInd U.toSubgroup (trivial A U.toSubgroup V))
      (compactSmoothInd (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V)) where
  toLinearMap :=
    { toFun := fun f ↦ ⟨(f : H → V), by
        obtain ⟨⟨_, W, hRW⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp f.2
        exact mem_compactSmoothIndSubmodule_iff.mpr
          ⟨⟨fun b x ↦ by simp [Subgroup.mem_bot.mp b.2], W, hRW⟩,
            (U : Set H) * C, hUc.mul hC, fun x hx ↦
              Set.mem_mul.mpr ⟨1, Subgroup.mem_bot.mpr rfl, x, hsupp hx, one_mul x⟩⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl

@[simp, grind =]
theorem coe_openTrivialToBot_apply {U : OpenSubgroup H} (hUc : IsCompact (U : Set H))
    (f : compactSmoothIndSubmodule U.toSubgroup (trivial A U.toSubgroup V)) (x : H) :
    (openTrivialToBot hUc f : H → V) x = (f : H → V) x := rfl
end LeftInvariantHelper
section LeftAveraging
variable {R : Type u₀} {A : Type u} {H : Type v} {V : Type w}
  [CommRing R] [CommRing A] [Algebra R A]
  [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  [AddCommGroup V] [Module A V]
private noncomputable def leftAvgAt {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R)
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V))
    (N : OpenSubgroup H) (hNU : N ≤ U) (x : H) : V :=
  let NU : Subgroup U.toSubgroup := N.toSubgroup.subgroupOf U.toSubgroup
  have : NU.FiniteIndex :=
    finiteIndex_of_isOpen_subgroup hU.isCompact NU (N.isOpen.preimage continuous_subtype_val)
  let _ : Fintype (U.toSubgroup ⧸ NU) := Fintype.ofFinite _
  let hunit : IsUnit ((NU.index : ℕ) : R) := hU.isUnit_index N hNU
  algebraMap R A ((hunit.unit⁻¹ : Rˣ) : R) •
    ∑ q : U.toSubgroup ⧸ NU, (φ : H → V) ((q.out : H)⁻¹ * x)

private theorem leftAvgAt_sum_eq_of_section {U N : OpenSubgroup H} (hU : IsCompact (U : Set H))
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V))
    (hφN : ∀ n ∈ N, ∀ x : H, (φ : H → V) (n * x) = (φ : H → V) x)
    (e : U.toSubgroup ⧸ N.toSubgroup.subgroupOf U.toSubgroup ≃
      U.toSubgroup ⧸ N.toSubgroup.subgroupOf U.toSubgroup)
    (uRep : U.toSubgroup ⧸ N.toSubgroup.subgroupOf U.toSubgroup → U.toSubgroup)
    (huRep : ∀ q, (QuotientGroup.mk (uRep q) :
      U.toSubgroup ⧸ N.toSubgroup.subgroupOf U.toSubgroup) = e q) (x : H) :
    let NU : Subgroup U.toSubgroup := N.toSubgroup.subgroupOf U.toSubgroup
    have : NU.FiniteIndex :=
      finiteIndex_of_isOpen_subgroup hU NU (N.isOpen.preimage continuous_subtype_val)
    let _ : Fintype (U.toSubgroup ⧸ NU) := Fintype.ofFinite _
    (∑ q : U.toSubgroup ⧸ NU, (φ : H → V) (((uRep q : U.toSubgroup) : H)⁻¹ * x)) =
      ∑ q : U.toSubgroup ⧸ NU, (φ : H → V) ((q.out : H)⁻¹ * x) := by
  let NU : Subgroup U.toSubgroup := N.toSubgroup.subgroupOf U.toSubgroup
  have : NU.FiniteIndex :=
    finiteIndex_of_isOpen_subgroup hU NU (N.isOpen.preimage continuous_subtype_val)
  let _ : Fintype (U.toSubgroup ⧸ NU) := Fintype.ofFinite _
  refine Fintype.sum_equiv e _ _ fun q ↦ ?_
  have hmemN : ((e q).out : H)⁻¹ * ((uRep q : U.toSubgroup) : H) ∈ N := by
    change ((e q).out : U.toSubgroup)⁻¹ * uRep q ∈ NU
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', huRep q]
  exact (hφN _ hmemN _).symm.trans (congrArg (φ : H → V) (by group))

private theorem leftAvgAt_eq_of_le {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R)
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V))
    {M N : OpenSubgroup H} (hMN : M ≤ N) (hNU : N ≤ U)
    (hMnorm : (M.toSubgroup.subgroupOf U.toSubgroup).Normal)
    (hNnorm : (N.toSubgroup.subgroupOf U.toSubgroup).Normal)
    (hφN : ∀ n ∈ N, ∀ x : H, (φ : H → V) (n * x) = (φ : H → V) x) (x : H) :
    leftAvgAt hU φ M (le_trans hMN hNU) x = leftAvgAt hU φ N hNU x := by
  dsimp only [leftAvgAt]
  let MU : Subgroup U.toSubgroup := M.toSubgroup.subgroupOf U.toSubgroup
  let NU : Subgroup U.toSubgroup := N.toSubgroup.subgroupOf U.toSubgroup
  have : MU.FiniteIndex :=
    finiteIndex_of_isOpen_subgroup hU.isCompact MU (M.isOpen.preimage continuous_subtype_val)
  have : NU.FiniteIndex :=
    finiteIndex_of_isOpen_subgroup hU.isCompact NU (N.isOpen.preimage continuous_subtype_val)
  let _ : Fintype (U.toSubgroup ⧸ MU) := Fintype.ofFinite _
  let _ : Fintype (U.toSubgroup ⧸ NU) := Fintype.ofFinite _
  obtain ⟨d, hidx, hsum⟩ := sum_quotient_out_fiber_openSubgroup hMN hMnorm hNnorm
    (fun u : U.toSubgroup ↦ (φ : H → V) ((u : H)⁻¹ * x)) fun u n ↦ by
      simpa [mul_assoc] using hφN ((n.1 : U.toSubgroup) : H)⁻¹ (N.inv_mem n.2) ((u : H)⁻¹ * x)
  rw [hsum, ← Nat.cast_smul_eq_nsmul A d, smul_smul, ← map_natCast (algebraMap R A) d, ← map_mul]
  congr 2
  have huM : IsUnit ((MU.index : ℕ) : R) := hU.isUnit_index M (le_trans hMN hNU)
  have huN : IsUnit ((NU.index : ℕ) : R) := hU.isUnit_index N hNU
  apply huN.mul_right_cancel
  have hidxR : (MU.index : R) = (NU.index : R) * (d : R) := by rw [hidx, Nat.cast_mul]
  have h2 : ((huM.unit⁻¹ : Rˣ) : R) * (MU.index : R) = 1 := by
    simpa only [IsUnit.unit_spec] using huM.val_inv_mul
  have h3 : ((huN.unit⁻¹ : Rˣ) : R) * (NU.index : R) = 1 := by
    simpa only [IsUnit.unit_spec] using huN.val_inv_mul
  calc (((huM.unit⁻¹ : Rˣ) : R) * (d : R)) * (NU.index : R)
      = ((huM.unit⁻¹ : Rˣ) : R) * ((NU.index : R) * (d : R)) := by ring
    _ = ((huN.unit⁻¹ : Rˣ) : R) * (NU.index : R) := by rw [← hidxR, h2, h3]

private theorem leftAvgAt_eq {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R)
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V))
    {N₁ N₂ : OpenSubgroup H} (hN₁U : N₁ ≤ U) (hN₂U : N₂ ≤ U)
    (hN₁norm : (N₁.toSubgroup.subgroupOf U.toSubgroup).Normal)
    (hN₂norm : (N₂.toSubgroup.subgroupOf U.toSubgroup).Normal)
    (hφ₁ : ∀ n ∈ N₁, ∀ x : H, (φ : H → V) (n * x) = (φ : H → V) x)
    (hφ₂ : ∀ n ∈ N₂, ∀ x : H, (φ : H → V) (n * x) = (φ : H → V) x) (x : H) :
    leftAvgAt hU φ N₁ hN₁U x = leftAvgAt hU φ N₂ hN₂U x := by
  obtain ⟨M, hM_le, _, hMnorm⟩ := exists_normalCore_openSubgroup hU.isCompact (N₁ ⊓ N₂)
  exact (leftAvgAt_eq_of_le hU φ (le_trans hM_le inf_le_left) hN₁U hMnorm hN₁norm hφ₁ x).symm.trans
    (leftAvgAt_eq_of_le hU φ (le_trans hM_le inf_le_right) hN₂U hMnorm hN₂norm hφ₂ x)

private noncomputable def leftAvgChoose (U : OpenSubgroup H) (hU : IsCompact (U : Set H))
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V)) :
    OpenSubgroup H :=
  (exists_normalCore_openSubgroup hU
    (exists_leftInvariant_openSubgroup_compactSmoothInd_bot φ).choose).choose

private theorem leftAvgChoose_spec (U : OpenSubgroup H) (hU : IsCompact (U : Set H))
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V)) :
    leftAvgChoose U hU φ ≤ U ∧
      ((leftAvgChoose U hU φ).toSubgroup.subgroupOf U.toSubgroup).Normal ∧
      ∀ n ∈ leftAvgChoose U hU φ, ∀ y : H, (φ : H → V) (n * y) = (φ : H → V) y :=
  let h := (exists_normalCore_openSubgroup hU
    (exists_leftInvariant_openSubgroup_compactSmoothInd_bot φ).choose).choose_spec
  ⟨h.2.1, h.2.2, fun n hn y ↦
    (exists_leftInvariant_openSubgroup_compactSmoothInd_bot φ).choose_spec n (h.1 hn) y⟩

/-- Normalized left-averaging projection from `c-Ind_⊥^H (trivial A ⊥ V)` onto
`c-Ind_U^H (trivial A U V)` for a pro-order-invertible compact open subgroup `U ≤ H`. -/
noncomputable def leftAvgToOpenTrivial {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R) :
    IntertwiningMap
      (compactSmoothInd (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V))
      (compactSmoothInd U.toSubgroup (trivial A U.toSubgroup V)) := by
  let avgFun : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V) →
      H → V := fun φ x ↦
    leftAvgAt hU φ (leftAvgChoose U hU.isCompact φ) (leftAvgChoose_spec U hU.isCompact φ).1 x
  have havg_eq : ∀ (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V))
      (N : OpenSubgroup H) (hNU : N ≤ U) (hNnorm : (N.toSubgroup.subgroupOf U.toSubgroup).Normal)
      (_ : ∀ n ∈ N, ∀ y : H, (φ : H → V) (n * y) = (φ : H → V) y) (x : H),
      avgFun φ x = leftAvgAt hU φ N hNU x := fun φ N hNU hNnorm hφN x ↦
    let h := leftAvgChoose_spec U hU.isCompact φ
    leftAvgAt_eq hU φ h.1 hNU h.2.1 hNnorm h.2.2 hφN x
  have hex_norm : ∀ φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V),
      ∃ N : OpenSubgroup H, N ≤ U ∧ (N.toSubgroup.subgroupOf U.toSubgroup).Normal ∧
        ∀ n ∈ N, ∀ y : H, (φ : H → V) (n * y) = (φ : H → V) y :=
    fun φ ↦ ⟨leftAvgChoose U hU.isCompact φ, leftAvgChoose_spec U hU.isCompact φ⟩
  have hmem : ∀ φ, avgFun φ ∈
      compactSmoothIndSubmodule U.toSubgroup (trivial A U.toSubgroup V) := fun φ ↦ by
    obtain ⟨⟨_, W, hRW⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp φ.2
    obtain ⟨N, hNU, hNnorm, hφN⟩ := hex_norm φ
    refine mem_compactSmoothIndSubmodule_iff.mpr
      ⟨⟨fun u₀ x ↦ ?_, W, fun w hw x ↦ ?_⟩, C, hC, fun x hx ↦ ?_⟩
    · simp only [trivial_apply]
      rw [havg_eq φ N hNU hNnorm hφN _, havg_eq φ N hNU hNnorm hφN _]; dsimp only [leftAvgAt]
      congr 1; let NU : Subgroup U.toSubgroup := N.toSubgroup.subgroupOf U.toSubgroup
      have : NU.Normal := hNnorm
      have : NU.FiniteIndex :=
        finiteIndex_of_isOpen_subgroup hU.isCompact NU (N.isOpen.preimage continuous_subtype_val)
      let _ : Fintype (U.toSubgroup ⧸ NU) := Fintype.ofFinite _
      simp_rw [show ∀ q : U.toSubgroup ⧸ NU, (φ : H → V) ((q.out : H)⁻¹ * ((u₀ : H) * x)) =
          (φ : H → V) (((u₀⁻¹ * q.out : U.toSubgroup) : H)⁻¹ * x) from fun _ ↦ by simp [mul_assoc]]
      exact leftAvgAt_sum_eq_of_section hU.isCompact φ hφN
        (Equiv.mulLeft (QuotientGroup.mk u₀⁻¹)) (fun q ↦ u₀⁻¹ * q.out) (fun _ ↦ by simp) x
    · rw [havg_eq φ N hNU hNnorm hφN _, havg_eq φ N hNU hNnorm hφN _]; dsimp only [leftAvgAt]
      congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← mul_assoc, hRW w hw]
    · by_contra hnot; apply hx; rw [havg_eq φ N hNU hNnorm hφN x]; dsimp only [leftAvgAt]
      suffices ∀ q : U.toSubgroup ⧸ N.toSubgroup.subgroupOf U.toSubgroup,
          (φ : H → V) ((q.out : H)⁻¹ * x) = 0 by simp [this]
      intro q; by_contra hne
      rcases Set.mem_mul.mp (hsupp hne) with ⟨z, hz, c, hcC, heq⟩
      rw [Subgroup.mem_bot.mp hz, one_mul] at heq
      exact hnot (Set.mem_mul.mpr ⟨(q.out : H), q.out.2, c, hcC, by
        have := congrArg ((q.out : H) * ·) heq; simpa [mul_assoc] using this⟩)
  exact
    { toLinearMap :=
        { toFun := fun φ ↦ ⟨avgFun φ, hmem φ⟩
          map_add' := fun φ₁ φ₂ ↦ Subtype.ext <| funext fun x ↦ by
            obtain ⟨N₁, _, _, hφ₁⟩ := hex_norm φ₁; obtain ⟨N₂, _, _, hφ₂⟩ := hex_norm φ₂
            obtain ⟨N, hN_le, hNU, hNnorm⟩ := exists_normalCore_openSubgroup hU.isCompact (N₁ ⊓ N₂)
            have h1 : ∀ n ∈ N, ∀ y : H, (φ₁ : H → V) (n * y) = (φ₁ : H → V) y :=
              fun n hn y ↦ hφ₁ n ((le_trans hN_le inf_le_left) hn) y
            have h2 : ∀ n ∈ N, ∀ y : H, (φ₂ : H → V) (n * y) = (φ₂ : H → V) y :=
              fun n hn y ↦ hφ₂ n ((le_trans hN_le inf_le_right) hn) y
            have h12 : ∀ n ∈ N, ∀ y : H,
                ((φ₁ + φ₂ : compactSmoothIndSubmodule _ _) : H → V) (n * y) =
                ((φ₁ + φ₂ : compactSmoothIndSubmodule _ _) : H → V) y := fun n hn y ↦ by
              change (φ₁ : H → V) (n * y) + (φ₂ : H → V) (n * y) = (φ₁ : H → V) y + (φ₂ : H → V) y
              rw [h1 n hn y, h2 n hn y]
            change avgFun (φ₁ + φ₂) x = avgFun φ₁ x + avgFun φ₂ x
            rw [havg_eq (φ₁ + φ₂) N hNU hNnorm h12 x, havg_eq φ₁ N hNU hNnorm h1 x,
              havg_eq φ₂ N hNU hNnorm h2 x]
            dsimp only [leftAvgAt]; rw [← smul_add, ← Finset.sum_add_distrib]; rfl
          map_smul' := fun a φ ↦ Subtype.ext <| funext fun x ↦ by
            obtain ⟨N, hNU, hNnorm, h1⟩ := hex_norm φ
            have ha : ∀ n ∈ N, ∀ y : H,
                ((a • φ : compactSmoothIndSubmodule _ _) : H → V) (n * y) =
                ((a • φ : compactSmoothIndSubmodule _ _) : H → V) y := fun n hn y ↦ by
              change a • (φ : H → V) (n * y) = a • (φ : H → V) y; rw [h1 n hn y]
            change avgFun (a • φ) x = a • avgFun φ x
            rw [havg_eq (a • φ) N hNU hNnorm ha x, havg_eq φ N hNU hNnorm h1 x]
            dsimp only [leftAvgAt]; rw [smul_comm a]; congr 1
            exact (Finset.smul_sum (r := a)).symm }
      isIntertwining' := fun g ↦ LinearMap.ext fun φ ↦ Subtype.ext <| funext fun x ↦ by
        obtain ⟨N, hNU, hNnorm, h1⟩ := hex_norm φ
        have hg : ∀ n ∈ N, ∀ y : H,
            (compactSmoothInd (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V) g φ : H → V)
              (n * y) =
            (compactSmoothInd (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V) g φ : H → V) y :=
          fun n hn y ↦ by
            change (φ : H → V) ((n * y) * g) = (φ : H → V) (y * g); rw [mul_assoc, h1 n hn (y * g)]
        change avgFun (compactSmoothInd (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V) g φ) x =
          avgFun φ (x * g)
        rw [havg_eq _ N hNU hNnorm hg x, havg_eq φ N hNU hNnorm h1 (x * g)]
        dsimp only [leftAvgAt]; congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
        change (φ : H → V) (((q.out : H)⁻¹ * x) * g) = (φ : H → V) ((q.out : H)⁻¹ * (x * g))
        rw [mul_assoc] }

/-- Evaluation of `leftAvgToOpenTrivial` using any open normal subgroup `N` of `U` left-fixing
`φ`. -/
theorem coe_leftAvgToOpenTrivial_apply {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R)
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V))
    (N : OpenSubgroup H) (hNU : N ≤ U) (hNnorm : (N.toSubgroup.subgroupOf U.toSubgroup).Normal)
    (hφN : ∀ n ∈ N, ∀ x : H, (φ : H → V) (n * x) = (φ : H → V) x) (x : H) :
    let NU : Subgroup U.toSubgroup := N.toSubgroup.subgroupOf U.toSubgroup
    have : NU.FiniteIndex :=
      finiteIndex_of_isOpen_subgroup hU.isCompact NU (N.isOpen.preimage continuous_subtype_val)
    let _ : Fintype (U.toSubgroup ⧸ NU) := Fintype.ofFinite _
    let hunit : IsUnit ((NU.index : ℕ) : R) := hU.isUnit_index N hNU
    (leftAvgToOpenTrivial hU φ : H → V) x =
      algebraMap R A ((hunit.unit⁻¹ : Rˣ) : R) •
        ∑ q : U.toSubgroup ⧸ NU, (φ : H → V) ((q.out : H)⁻¹ * x) :=
  let h := leftAvgChoose_spec U hU.isCompact φ
  leftAvgAt_eq hU φ h.1 hNU h.2.1 hNnorm h.2.2 hφN x

/-- Left-averaging endomorphism `e_U = openTrivialToBot ∘ leftAvgToOpenTrivial` on
`c-Ind_⊥^H (trivial A ⊥ V)`. -/
noncomputable def leftAvgEnd {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R) :
    IntertwiningMap (compactSmoothInd (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V))
      (compactSmoothInd (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V)) :=
  (openTrivialToBot hU.isCompact).comp (leftAvgToOpenTrivial hU)

/-- If `φ` is already left-invariant under `U`, then `leftAvgEnd hU φ = φ`. -/
theorem leftAvgEnd_eq_self_of_leftInv {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R)
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) V))
    (hφU : ∀ u ∈ U, ∀ x : H, (φ : H → V) (u * x) = (φ : H → V) x) :
    leftAvgEnd hU φ = φ := by
  apply Subtype.ext; funext x
  have hnorm : (U.toSubgroup.subgroupOf U.toSubgroup).Normal := by
    rw [Subgroup.subgroupOf_self]; infer_instance
  change (leftAvgToOpenTrivial hU φ : H → V) x = (φ : H → V) x
  rw [coe_leftAvgToOpenTrivial_apply hU φ U le_rfl hnorm hφU x]
  let UU : Subgroup U.toSubgroup := U.toSubgroup.subgroupOf U.toSubgroup
  have : UU.Normal := hnorm
  have : UU.FiniteIndex :=
    finiteIndex_of_isOpen_subgroup hU.isCompact UU (U.isOpen.preimage continuous_subtype_val)
  let finQ : Fintype (U.toSubgroup ⧸ UU) := Fintype.ofFinite _
  have hterm : ∀ q : U.toSubgroup ⧸ UU, (φ : H → V) ((q.out : H)⁻¹ * x) = (φ : H → V) x :=
    fun q ↦ hφU (q.out : H)⁻¹ (U.inv_mem q.out.2) x
  simp only [hterm, Finset.sum_const, Finset.card_univ]
  have hidx : UU.index = 1 := by
    change (U.toSubgroup.subgroupOf U.toSubgroup).index = 1
    rw [Subgroup.subgroupOf_self, Subgroup.index_top]
  have hcard : @Fintype.card (U.toSubgroup ⧸ UU) finQ = 1 :=
    (@Nat.card_eq_fintype_card _ finQ).symm.trans ((Subgroup.index_eq_card UU).symm.trans hidx)
  have hu : IsUnit ((UU.index : ℕ) : R) := hU.isUnit_index U le_rfl
  have hunit1 : ((hu.unit⁻¹ : Rˣ) : R) = 1 := by
    have hmul : ((hu.unit⁻¹ : Rˣ) : R) * (UU.index : R) = 1 := by
      simpa only [IsUnit.unit_spec] using hu.val_inv_mul
    have hidxR : (UU.index : R) = 1 := by rw [hidx, Nat.cast_one]
    exact (mul_one ((hu.unit⁻¹ : Rˣ) : R)).symm.trans ((congrArg _ hidxR.symm).trans hmul)
  rw [hcard, one_smul, hunit1, map_one, one_smul]

/-- `leftAvgToOpenTrivial hU` is a left inverse to `openTrivialToBot hU.isCompact`. -/
theorem leftAvgToOpenTrivial_comp_openTrivialToBot {U : OpenSubgroup H}
    (hU : U.IsProOrderInvertible R) :
    (leftAvgToOpenTrivial (A := A) (V := V) hU).comp (openTrivialToBot hU.isCompact) =
      IntertwiningMap.id _ := by
  ext f x
  refine congrArg (fun g : compactSmoothIndSubmodule _ _ ↦ (g : H → V) x)
    (leftAvgEnd_eq_self_of_leftInv hU (openTrivialToBot hU.isCompact f) fun u hu y ↦ ?_)
  change (f : H → V) (((⟨u, hu⟩ : U.toSubgroup) : H) * y) = (f : H → V) y
  rw [compactSmoothIndSubmodule_apply_mul_left, trivial_apply]

/-- Composition law for nested pro-order-invertible open subgroups `W ≤ U`:
`e_U ∘ e_W = e_U` and `e_W ∘ e_U = e_U` (i.e., `e_U` absorbs finer averages on both sides). -/
theorem leftAvgEnd_comp_of_le {W U : OpenSubgroup H} (hU : U.IsProOrderInvertible R)
    (hWU : W ≤ U) :
    (leftAvgEnd (R := R) (A := A) (V := V) hU).comp (leftAvgEnd (hU.mono hWU)) =
        leftAvgEnd hU ∧
      (leftAvgEnd (R := R) (A := A) (V := V) (hU.mono hWU)).comp (leftAvgEnd hU) =
        leftAvgEnd hU := by
  have hW : W.IsProOrderInvertible R := hU.mono hWU
  refine ⟨?_, ?_⟩
  · ext φ x
    obtain ⟨N₁, hφ₁⟩ := exists_leftInvariant_openSubgroup_compactSmoothInd_bot φ
    obtain ⟨N₂, hφ₂⟩ := exists_leftInvariant_openSubgroup_compactSmoothInd_bot (leftAvgEnd hW φ)
    obtain ⟨P, hP_le, hPU, hPU_norm⟩ := exists_normalCore_openSubgroup hU.isCompact (N₁ ⊓ N₂ ⊓ W)
    have hPW : P ≤ W := le_trans hP_le inf_le_right
    have hPW_norm : (P.toSubgroup.subgroupOf W.toSubgroup).Normal :=
      ⟨fun p hp w ↦ hPU_norm.conj_mem ⟨(p : H), hPU hp⟩ hp ⟨(w : H), hWU w.2⟩⟩
    have hφP : ∀ p ∈ P, ∀ y : H, (φ : H → V) (p * y) = (φ : H → V) y :=
      fun p hp y ↦ hφ₁ p (le_trans hP_le (le_trans inf_le_left inf_le_left) hp) y
    have havgP : ∀ p ∈ P, ∀ y : H, (leftAvgEnd hW φ : H → V) (p * y) =
        (leftAvgEnd hW φ : H → V) y :=
      fun p hp y ↦ hφ₂ p (le_trans hP_le (le_trans inf_le_left inf_le_right) hp) y
    change (leftAvgToOpenTrivial hU (leftAvgEnd hW φ) : H → V) x =
      (leftAvgToOpenTrivial hU φ : H → V) x
    rw [coe_leftAvgToOpenTrivial_apply hU (leftAvgEnd hW φ) P hPU hPU_norm havgP x,
      coe_leftAvgToOpenTrivial_apply hU φ P hPU hPU_norm hφP x]
    let PU : Subgroup U.toSubgroup := P.toSubgroup.subgroupOf U.toSubgroup
    let PW : Subgroup W.toSubgroup := P.toSubgroup.subgroupOf W.toSubgroup
    have : PU.Normal := hPU_norm; have : PW.Normal := hPW_norm
    have : PU.FiniteIndex :=
      finiteIndex_of_isOpen_subgroup hU.isCompact PU (P.isOpen.preimage continuous_subtype_val)
    have : PW.FiniteIndex :=
      finiteIndex_of_isOpen_subgroup hW.isCompact PW (P.isOpen.preimage continuous_subtype_val)
    let _ : Fintype (U.toSubgroup ⧸ PU) := Fintype.ofFinite _
    let finW : Fintype (W.toSubgroup ⧸ PW) := Fintype.ofFinite _
    have huW : IsUnit ((PW.index : ℕ) : R) := hW.isUnit_index P hPW
    congr 1
    have hterm_expand : ∀ q : U.toSubgroup ⧸ PU,
        (leftAvgEnd hW φ : H → V) ((q.out : H)⁻¹ * x) =
          algebraMap R A ((huW.unit⁻¹ : Rˣ) : R) •
            ∑ r : W.toSubgroup ⧸ PW, (φ : H → V) ((r.out : H)⁻¹ * ((q.out : H)⁻¹ * x)) :=
      fun q ↦ coe_leftAvgToOpenTrivial_apply hW φ P hPW hPW_norm hφP ((q.out : H)⁻¹ * x)
    simp_rw [hterm_expand, ← Finset.smul_sum]; rw [Finset.sum_comm]
    let ιWU : W.toSubgroup ⧸ PW →* U.toSubgroup ⧸ PU :=
      QuotientGroup.map PW PU (Subgroup.inclusion hWU) fun _ hx ↦ hx
    have hinner_eq : ∀ r : W.toSubgroup ⧸ PW,
        (∑ q : U.toSubgroup ⧸ PU, (φ : H → V) ((r.out : H)⁻¹ * ((q.out : H)⁻¹ * x))) =
          ∑ q : U.toSubgroup ⧸ PU, (φ : H → V) ((q.out : H)⁻¹ * x) := fun r ↦
      (Finset.sum_congr rfl fun q _ ↦ congrArg (φ : H → V) (by
          change (r.out : H)⁻¹ * ((q.out : H)⁻¹ * x) = ((q.out : H) * (r.out : H))⁻¹ * x
          group)).trans
        (leftAvgAt_sum_eq_of_section hU.isCompact φ hφP (Equiv.mulRight (ιWU r))
          (fun q ↦ q.out * Subgroup.inclusion hWU r.out) (fun q ↦ by
            change QuotientGroup.mk q.out * ιWU (QuotientGroup.mk r.out) = q * ιWU r
            rw [QuotientGroup.out_eq', QuotientGroup.out_eq']) x)
    have hsum_const :
        (∑ r : W.toSubgroup ⧸ PW,
          ∑ q : U.toSubgroup ⧸ PU, (φ : H → V) ((r.out : H)⁻¹ * ((q.out : H)⁻¹ * x))) =
        @Fintype.card (W.toSubgroup ⧸ PW) finW •
          ∑ q : U.toSubgroup ⧸ PU, (φ : H → V) ((q.out : H)⁻¹ * x) :=
      ((Finset.sum_congr rfl fun r _ ↦ hinner_eq r).trans (Finset.sum_const _)).trans
        (by rw [@Finset.card_univ _ finW])
    have hcardW : @Fintype.card (W.toSubgroup ⧸ PW) finW = PW.index :=
      (@Nat.card_eq_fintype_card _ finW).symm.trans (Subgroup.index_eq_card PW).symm
    have hmulR : (((huW.unit⁻¹ : Rˣ) : R) * (PW.index : R)) = 1 := by
      simpa only [IsUnit.unit_spec] using huW.val_inv_mul
    rw [hsum_const, hcardW, ← Nat.cast_smul_eq_nsmul A PW.index, smul_smul,
      show algebraMap R A ((huW.unit⁻¹ : Rˣ) : R) * (PW.index : A) = 1 by
        rw [← map_natCast (algebraMap R A) PW.index, ← map_mul, hmulR, map_one],
      one_smul]
  · ext φ x
    refine congrArg (fun g : compactSmoothIndSubmodule _ _ ↦ (g : H → V) x)
      (leftAvgEnd_eq_self_of_leftInv hW (leftAvgEnd hU φ) fun w hw y ↦ ?_)
    change (leftAvgToOpenTrivial hU φ : H → V) (((⟨w, hWU hw⟩ : U.toSubgroup) : H) * y) =
      (leftAvgToOpenTrivial hU φ : H → V) y
    rw [compactSmoothIndSubmodule_apply_mul_left, trivial_apply]
end LeftAveraging
end Representation
namespace Rep.Smooth
section BotTrivialObjects
/-- Compactly supported smooth `V`-valued functions `c-Ind_⊥^H (trivial A ⊥ V)` bundled as an
object of `Rep.Smooth.{u, v, max v w} A H`. -/
@[expose] noncomputable def compactSmoothIndBotTrivialObj {A : Type u} [CommRing A]
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (V : Type w)
    [AddCommGroup V] [Module A V] : Rep.Smooth.{u, v, max v w} A H :=
  ⟨Rep.of (Representation.compactSmoothInd (⊥ : Subgroup H)
      (Representation.trivial A (⊥ : Subgroup H) V)),
    Representation.isSmooth_compactSmoothInd _ _⟩

/-- Unfolding definition of `compactSmoothIndBotTrivialObj`. -/
theorem compactSmoothIndBotTrivialObj_def {A : Type u} [CommRing A]
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (V : Type w) [AddCommGroup V] [Module A V] :
    (compactSmoothIndBotTrivialObj (A := A) H V).obj =
      Rep.of (Representation.compactSmoothInd (⊥ : Subgroup H)
        (Representation.trivial A (⊥ : Subgroup H) V)) := rfl

/-- The smooth right-regular representation `C_c^∞(H, A) = rightRegularCc H A` bundled as an object
of `Rep.Smooth.{u, v, max u v} A H`. -/
@[expose] noncomputable def rightRegularCcObj (A : Type u) [CommRing A]
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] :
    Rep.Smooth.{u, v, max u v} A H :=
  ⟨Rep.of (Representation.rightRegularCc H A), Representation.isSmooth_rightRegularCc H A⟩

/-- Unfolding definition of `rightRegularCcObj`. -/
theorem rightRegularCcObj_def (A : Type u) [CommRing A]
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] :
    (rightRegularCcObj A H).obj = Rep.of (Representation.rightRegularCc H A) := rfl
end BotTrivialObjects
section RightRegularProjective
private theorem exists_antitone_openSubgroup_basis {H : Type v} [Group H] [TopologicalSpace H]
    [NonarchimedeanGroup H] [FirstCountableTopology H] (U₀ : OpenSubgroup H) :
    ∃ U : ℕ → OpenSubgroup H, (∀ n, U n ≤ U₀) ∧ Antitone U ∧
      ∀ Ω : OpenSubgroup H, ∃ n, U n ≤ Ω := by
  obtain ⟨B, hB⟩ := (𝓝 (1 : H)).exists_antitone_basis
  choose V hV using fun n : ℕ ↦
    NonarchimedeanGroup.is_nonarchimedean (B n) (hB.toHasBasis.mem_of_mem True.intro (i := n))
  let U : ℕ → OpenSubgroup H := Nat.rec (U₀ ⊓ V 0) fun n Un ↦ Un ⊓ V (n + 1)
  have hU0 : ∀ n, U n ≤ U₀ := fun n ↦ by
    induction n with
    | zero => exact inf_le_left
    | succ _ ih => exact le_trans inf_le_left ih
  have hUV : ∀ n, U n ≤ V n := by rintro (_ | _) <;> exact inf_le_right
  refine ⟨U, hU0, antitone_nat_of_succ_le fun _ ↦ inf_le_left, fun Ω ↦ ?_⟩
  obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp (Ω.isOpen.mem_nhds Ω.one_mem)
  exact ⟨n, fun x hx ↦ hn (hV n (hUV n hx))⟩
variable {R : Type u₀} {A : Type u} {H : Type v}
  [CommRing R] [CommRing A] [Algebra R A] [Group H] [TopologicalSpace H]
private theorem deltaOrth_comp {C : Type*} [Category* C] [Preadditive C] {P₀ : C}
    (e : ℕ → (P₀ ⟶ P₀)) (he : ∀ m n : ℕ, e m ≫ e n = e (min m n)) :
    let δ : ℕ → (P₀ ⟶ P₀) := fun n ↦ match n with | 0 => e 0 | n + 1 => e (n + 1) - e n
    (∀ m n : ℕ, δ m ≫ δ n = if m = n then δ m else 0) ∧
      (∀ N : ℕ, (∑ k ∈ Finset.range (N + 1), δ k) = e N) ∧
      (∀ n : ℕ, δ n ≫ e n = δ n) := by
  refine ⟨fun m n ↦ ?_, fun N ↦ ?_, fun n ↦ ?_⟩
  · cases m <;> cases n
    · simp [he]
    · simp only [Preadditive.comp_sub, he, Nat.zero_min, sub_self, Nat.reduceEqDiff, ↓reduceIte]
    · simp only [Preadditive.sub_comp, he, Nat.min_zero, sub_self, Nat.succ_ne_zero, ↓reduceIte]
    · rename_i m n; by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte, Preadditive.sub_comp, Preadditive.comp_sub, he, min_self]
        rw [Nat.min_eq_right (Nat.le_succ m), Nat.min_eq_left (Nat.le_succ m)]; abel
      · have hne : m + 1 ≠ n + 1 := fun h ↦ hmn (Nat.succ.inj h)
        simp only [hne, ↓reduceIte, Preadditive.sub_comp, Preadditive.comp_sub, he]
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · rw [Nat.min_eq_left (Nat.succ_le_succ hlt.le), Nat.min_eq_left hlt,
            Nat.min_eq_left (le_trans hlt.le (Nat.le_succ n)), Nat.min_eq_left hlt.le]; abel
        · rw [Nat.min_eq_right (Nat.succ_le_succ hgt.le),
            Nat.min_eq_right (le_trans hgt.le (Nat.le_succ m)),
            Nat.min_eq_right hgt, Nat.min_eq_right hgt.le]; abel
  · induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; exact add_sub_cancel (e N) (e (N + 1))
  · cases n with
    | zero => simp [he]
    | succ n => simp only [Preadditive.sub_comp, he, min_self, Nat.min_eq_left (Nat.le_succ n)]

/-- For a first-countable nonarchimedean group `H` possessing an open subgroup `U₀` of
`R`-invertible pro-order and any projective `A`-module `V`, `c-Ind_⊥^H (trivial A ⊥ V)` splits via
left-averaging idempotents as a countable direct sum of retracts of `c-Ind_{U_n}^H (V_triv)` and is
therefore projective in `Rep.Smooth A H`. -/
theorem projective_compactSmoothIndBotTrivialObj [NonarchimedeanGroup H]
    [FirstCountableTopology H] {U₀ : OpenSubgroup H} (hU₀ : U₀.IsProOrderInvertible R)
    (V : Type w) [AddCommGroup V] [Module A V] [Module.Projective A V] :
    Projective (compactSmoothIndBotTrivialObj (A := A) H V) := by
  classical
  obtain ⟨U, hU0, hU_anti, hU_basis⟩ := exists_antitone_openSubgroup_basis U₀
  have hU_pro : ∀ n, (U n).IsProOrderInvertible R := fun n ↦ hU₀.mono (hU0 n)
  let P₀ : Rep.Smooth.{u, v, max v w} A H := compactSmoothIndBotTrivialObj (A := A) H V
  let e : ℕ → (P₀ ⟶ P₀) := fun n ↦
    ObjectProperty.homMk (Rep.ofHom (Representation.leftAvgEnd (V := V) (hU_pro n)))
  have he_comp : ∀ m n : ℕ, e m ≫ e n = e (min m n) := fun m n ↦ by
    rcases le_total m n with hmn | hnm
    · rw [min_eq_left hmn]; exact hom_ext_apply fun φ ↦ congrArg (· φ)
        (Representation.leftAvgEnd_comp_of_le (V := V) (hU_pro m) (hU_anti hmn)).2
    · rw [min_eq_right hnm]; exact hom_ext_apply fun φ ↦ congrArg (· φ)
        (Representation.leftAvgEnd_comp_of_le (V := V) (hU_pro n) (hU_anti hnm)).1
  let δ : ℕ → (P₀ ⟶ P₀) := fun n ↦ match n with | 0 => e 0 | n + 1 => e (n + 1) - e n
  obtain ⟨hδ_orth, hδ_sum, he_δ⟩ := deltaOrth_comp e he_comp
  let Q : ℕ → Rep.Smooth.{u, v, max v w} A H := fun n ↦ ofSubrepresentation P₀ (δ n).hom.hom.range
  let ιQ : ∀ n, Q n ⟶ P₀ := fun n ↦ ObjectProperty.homMk (Rep.ofHom (δ n).hom.hom.range.subtype)
  let πQ : ∀ n, P₀ ⟶ Q n := fun n ↦ ObjectProperty.homMk
    (Rep.ofHom ((δ n).hom.hom.codRestrict (δ n).hom.hom.range fun x ↦ ⟨x, rfl⟩))
  have hπ_val : ∀ (n : ℕ) (φ : P₀.obj.V), ((πQ n).hom.hom φ : (Q n).obj.V).1 = (δ n).hom.hom φ :=
    fun n φ ↦ Representation.IntertwiningMap.codRestrict_apply_coe (δ n).hom.hom _ _ φ
  have hι_val : ∀ (n : ℕ) (q : (Q n).obj.V), (ιQ n).hom.hom q = q.1 :=
    fun n q ↦ congrFun (Subrepresentation.coe_subtype (δ n).hom.hom.range) q
  have hπ_comp_ι : ∀ n, πQ n ≫ ιQ n = δ n :=
    fun n ↦ hom_ext_apply fun φ ↦ (hι_val n ((πQ n).hom.hom φ)).trans (hπ_val n φ)
  have hι_comp_π_self : ∀ n, ιQ n ≫ πQ n = 𝟙 (Q n) := fun n ↦ hom_ext_apply fun ⟨y, x, hxy⟩ ↦
    Subtype.ext <| by
      have h2 := congrArg (fun f : P₀ ⟶ P₀ ↦ f.hom.hom x) (hδ_orth n n)
      simp only [↓reduceIte, ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp,
        Representation.IntertwiningMap.comp_apply] at h2
      exact (hπ_val n _).trans ((congrArg (δ n).hom.hom (hι_val n ⟨y, x, hxy⟩)).trans
        ((congrArg (δ n).hom.hom hxy.symm).trans (h2.trans hxy)))
  have hι_comp_π_ne : ∀ {m n}, m ≠ n → ιQ m ≫ πQ n = 0 := fun {m n} hmn ↦
    hom_ext_apply fun ⟨y, x, hxy⟩ ↦ Subtype.ext <| by
      have h2 := congrArg (fun f : P₀ ⟶ P₀ ↦ f.hom.hom x) (hδ_orth m n)
      simp only [hmn, ↓reduceIte, ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp,
        Representation.IntertwiningMap.comp_apply] at h2
      exact (hπ_val n _).trans ((congrArg (δ n).hom.hom (hι_val m ⟨y, x, hxy⟩)).trans
        ((congrArg (δ n).hom.hom hxy.symm).trans h2))
  have hQ_proj : ∀ n, Projective (Q n) := fun n ↦ by
    let Pn : Rep.Smooth.{u, v, max v w} A H := compactSmoothIndOpenTrivialObj (A := A) (U n) V
    have : Projective Pn := projective_compactSmoothInd_openSubgroup_trivial (hU_pro n) V
    let fL : P₀ ⟶ Pn :=
      ObjectProperty.homMk (Rep.ofHom (Representation.leftAvgToOpenTrivial (V := V) (hU_pro n)))
    let fR : Pn ⟶ P₀ := ObjectProperty.homMk
      (Rep.ofHom (Representation.openTrivialToBot (V := V) (hU_pro n).isCompact))
    refine Retract.projective (Y := Pn) { i := ιQ n ≫ fL, r := fR ≫ πQ n, retract := ?_ }
    have hmid : fL ≫ fR = e n := hom_ext_apply fun _ ↦ rfl
    rw [Category.assoc, ← Category.assoc fL, hmid]
    refine hom_ext_apply fun ⟨y, x, hxy⟩ ↦ Subtype.ext ?_
    have h1 := congrArg (fun f : P₀ ⟶ P₀ ↦ f.hom.hom x) (he_δ n)
    have h2 := congrArg (fun f : P₀ ⟶ P₀ ↦ f.hom.hom x) (hδ_orth n n)
    simp only [↓reduceIte, ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply] at h1 h2
    exact (hπ_val n _).trans ((congrArg (fun z ↦ (δ n).hom.hom ((e n).hom.hom z))
      ((hι_val n ⟨y, x, hxy⟩).trans hxy.symm)).trans
      ((congrArg (δ n).hom.hom h1).trans (h2.trans hxy)))
  let c := directSumCofan.{u, v, max v w, 0} Q
  have : Projective c.pt := projective_directSumCofan_pt.{u, v, max v w, 0} Q
  let fromCofan : c.pt ⟶ P₀ := Cofan.IsColimit.desc (directSumCofanIsColimit Q) ιQ
  have hfin_supp : ∀ φ : P₀.obj.V, ∃ N : ℕ,
      (e N).hom.hom φ = φ ∧ ∀ m > N, (πQ m).hom.hom φ = 0 := fun φ ↦ by
    obtain ⟨Ω, hφΩ⟩ := Representation.exists_leftInvariant_openSubgroup_compactSmoothInd_bot φ
    obtain ⟨N, hUN⟩ := hU_basis Ω
    have he_ge : ∀ k ≥ N, (e k).hom.hom φ = φ := fun k hk ↦
      Representation.leftAvgEnd_eq_self_of_leftInv (hU_pro k) φ fun u hu x ↦
        hφΩ u (hUN (hU_anti hk hu)) x
    refine ⟨N, he_ge N le_rfl, fun m hm ↦ ?_⟩
    rcases m with _ | m
    · exact False.elim (Nat.not_lt_zero _ hm)
    · exact Subtype.ext ((hπ_val (m + 1) φ).trans (by
        change (e (m + 1)).hom.hom φ - (e m).hom.hom φ = 0
        rw [he_ge (m + 1) (Nat.le_succ_of_le (Nat.le_of_lt_succ hm)),
          he_ge m (Nat.le_of_lt_succ hm), sub_self]))
  let toCofanFun : P₀.obj.V → c.pt.obj.V := fun φ ↦
    ∑ k ∈ Finset.range ((hfin_supp φ).choose + 1), (c.inj k).hom.hom ((πQ k).hom.hom φ)
  have htoCofan_eq : ∀ (φ : P₀.obj.V) (M : ℕ), (∀ m > M, (πQ m).hom.hom φ = 0) →
      toCofanFun φ = ∑ k ∈ Finset.range (M + 1), (c.inj k).hom.hom ((πQ k).hom.hom φ) :=
    fun φ M hM ↦ by
      dsimp only [toCofanFun]; rcases le_total (hfin_supp φ).choose M with hle | hge
      · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun k _ hknot ↦ ?_
        rw [(hfin_supp φ).choose_spec.2 k
          (Nat.lt_of_not_ge fun h ↦ hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), map_zero]
      · symm; refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hge)) fun k _ hknot ↦ ?_
        rw [hM k (Nat.lt_of_not_ge fun h ↦ hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))),
          map_zero]
  let toCofanLin : P₀.obj.V →ₗ[A] c.pt.obj.V :=
    { toFun := toCofanFun
      map_add' := fun (φ ψ : P₀.obj.V) ↦ by
        let M := max (hfin_supp φ).choose (hfin_supp ψ).choose
        have hφM : ∀ m > M, (πQ m).hom.hom φ = 0 := fun m hm ↦
          (hfin_supp φ).choose_spec.2 m (lt_of_le_of_lt (le_max_left _ _) hm)
        have hψM : ∀ m > M, (πQ m).hom.hom ψ = 0 := fun m hm ↦
          (hfin_supp ψ).choose_spec.2 m (lt_of_le_of_lt (le_max_right _ _) hm)
        have haddM : ∀ m > M, (πQ m).hom.hom (φ + ψ) = 0 := fun m hm ↦ by
          rw [map_add, hφM m hm, hψM m hm, add_zero]
        rw [htoCofan_eq (φ + ψ) M haddM, htoCofan_eq φ M hφM, htoCofan_eq ψ M hψM,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun (a : A) (φ : P₀.obj.V) ↦ by
        have hφM := (hfin_supp φ).choose_spec.2
        have hsmulM : ∀ m > (hfin_supp φ).choose, (πQ m).hom.hom (a • φ) = 0 := fun m hm ↦ by
          rw [map_smul, hφM m hm, smul_zero]
        rw [htoCofan_eq (a • φ) _ hsmulM, htoCofan_eq φ _ hφM, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_smul] }
  let toCofan : P₀ ⟶ c.pt := ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := toCofanLin
      isIntertwining' := fun g ↦ LinearMap.ext fun (φ : P₀.obj.V) ↦ by
        have hφM := (hfin_supp φ).choose_spec.2
        change toCofanFun (P₀.obj.ρ g φ) = c.pt.obj.ρ g (toCofanFun φ)
        rw [htoCofan_eq (P₀.obj.ρ g φ) _ (fun m hm ↦ by
            rw [Representation.IntertwiningMap.isIntertwining, hφM m hm, map_zero]),
          htoCofan_eq φ _ hφM, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Representation.IntertwiningMap.isIntertwining,
            Representation.IntertwiningMap.isIntertwining] }
  refine Projective.of_iso ({ hom := toCofan, inv := fromCofan, hom_inv_id := ?_, inv_hom_id := ?_ }
    : P₀ ≅ c.pt).symm inferInstance
  · refine hom_ext_apply fun φ ↦ ?_
    change fromCofan.hom.hom (toCofanFun φ) = φ; dsimp only [toCofanFun]; rw [map_sum]
    simp_rw [show ∀ k : ℕ,
        fromCofan.hom.hom ((c.inj k).hom.hom ((πQ k).hom.hom φ)) = (δ k).hom.hom φ from
      fun k ↦ (congrArg (fun f : Q k ⟶ P₀ ↦ f.hom.hom ((πQ k).hom.hom φ))
        (Cofan.IsColimit.fac (directSumCofanIsColimit Q) ιQ k)).trans
        (congrArg (fun f : P₀ ⟶ P₀ ↦ f.hom.hom φ) (hπ_comp_ι k))]
    have hsum_eval : ∀ n : ℕ, (∑ k ∈ Finset.range n, (δ k).hom.hom φ) =
        (∑ k ∈ Finset.range n, δ k).hom.hom φ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; rfl
    rw [hsum_eval, congrArg (fun f : P₀ ⟶ P₀ ↦ f.hom.hom φ) (hδ_sum (hfin_supp φ).choose),
      (hfin_supp φ).choose_spec.1]
  · refine Cofan.IsColimit.hom_ext (directSumCofanIsColimit Q) _ _ fun n ↦ ?_
    rw [Category.comp_id]; refine hom_ext_apply fun q ↦ ?_
    have hfac : fromCofan.hom.hom ((c.inj n).hom.hom q) = (ιQ n).hom.hom q :=
      congrArg (fun f : Q n ⟶ P₀ ↦ f.hom.hom q)
        (Cofan.IsColimit.fac (directSumCofanIsColimit Q) ιQ n)
    change toCofanFun (fromCofan.hom.hom ((c.inj n).hom.hom q)) = (c.inj n).hom.hom q
    rw [hfac, htoCofan_eq ((ιQ n).hom.hom q) n (fun m hm ↦
        congrArg (fun f : Q n ⟶ Q m ↦ f.hom.hom q) (hι_comp_π_ne (ne_of_lt hm))),
      Finset.sum_eq_single n]
    · exact congrArg (c.inj n).hom.hom
        (congrArg (fun f : Q n ⟶ Q n ↦ f.hom.hom q) (hι_comp_π_self n))
    · intro k _ hkn
      have h0 : (πQ k).hom.hom ((ιQ n).hom.hom q) = 0 :=
        congrArg (fun f : Q n ⟶ Q k ↦ f.hom.hom q) (hι_comp_π_ne hkn.symm)
      rw [h0, map_zero]
    · intro hn; exact False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- The smooth right-regular representation `rightRegularCcObj A H` (`C_c^∞(H, A)`) is projective
in `Rep.Smooth.{u, v, max u v} A H` whenever `H` is a first-countable nonarchimedean group with an
open subgroup `U₀` of `R`-invertible pro-order. -/
theorem projective_rightRegularCc [NonarchimedeanGroup H] [FirstCountableTopology H]
    {U₀ : OpenSubgroup H} (hU₀ : U₀.IsProOrderInvertible R) :
    Projective (rightRegularCcObj A H) :=
  projective_compactSmoothIndBotTrivialObj hU₀ A

/-- Every smooth representation `M : Rep.Smooth.{u, v, max u v w} A H` is an epimorphic image of a
direct sum of copies of `compactSmoothIndBotTrivialObj H (ULift.{max u w} A)` indexed by `M.obj.V`,
assuming `H` is nonarchimedean and possesses an open subgroup `U₀` of `R`-invertible pro-order. -/
theorem exists_epi_directSum_compactSmoothIndBotTrivialObj [NonarchimedeanGroup H]
    {U₀ : OpenSubgroup H} (hU₀ : U₀.IsProOrderInvertible R)
    (M : Rep.Smooth.{u, v, max u v w} A H) [DecidableEq M.obj.V] :
    ∃ π : (directSumCofan (fun _ : M.obj.V ↦
        compactSmoothIndBotTrivialObj (A := A) H (ULift.{max u w} A))).pt ⟶ M, Epi π := by
  let V₀ := ULift.{max u w} A
  let P₀ : Rep.Smooth.{u, v, max u v w} A H := compactSmoothIndBotTrivialObj (A := A) H V₀
  have htriv_sm : ∀ U : OpenSubgroup H, (Representation.trivial A U.toSubgroup V₀).IsSmooth :=
    fun _ ↦ Representation.isSmooth_iff.mpr fun _ ↦ ⟨⊤, fun _ _ ↦ rfl⟩
  let mkPsi (m : M.obj.V) : Representation.IntertwiningMap
      (Representation.trivial A
        (U₀ ⊓ Classical.choose (Representation.isSmooth_iff.mp M.property m)).toSubgroup V₀)
      (M.obj.ρ.comp
        (U₀ ⊓ Classical.choose (Representation.isSmooth_iff.mp M.property m)).subtype) :=
    let hWm := Classical.choose_spec (Representation.isSmooth_iff.mp M.property m)
    { toLinearMap :=
        { toFun := fun a ↦ a.down • m
          map_add' := fun a b ↦ add_smul a.down b.down m
          map_smul' := fun r a ↦ by change (r * a.down) • m = r • a.down • m; rw [mul_smul] }
      isIntertwining' := fun u ↦ LinearMap.ext fun a ↦ by
        change a.down • m = M.obj.ρ (u : H) (a.down • m)
        rw [map_smul, hWm (u : H) u.2.2] }
  let compAt (m : M.obj.V) : P₀ ⟶ M :=
    let U : OpenSubgroup H := U₀ ⊓ Classical.choose (Representation.isSmooth_iff.mp M.property m)
    let Φ := (Representation.compactSmoothIndFrobeniusEquiv U (htriv_sm U) M.obj.ρ).symm (mkPsi m)
    ObjectProperty.homMk (Rep.ofHom (Φ.comp (Representation.leftAvgToOpenTrivial
      (hU₀.mono inf_le_left))))
  let π : (directSumCofan (fun _ : M.obj.V ↦ P₀)).pt ⟶ M :=
    Cofan.IsColimit.desc (directSumCofanIsColimit (fun _ : M.obj.V ↦ P₀)) compAt
  refine ⟨π, (epi_iff_surjective π).mpr fun m ↦ ?_⟩
  let U : OpenSubgroup H := U₀ ⊓ Classical.choose (Representation.isSmooth_iff.mp M.property m)
  have hU : U.IsProOrderInvertible R := hU₀.mono inf_le_left
  let f₀ := Representation.compactSmoothIndSingle U (htriv_sm U) (ULift.up (1 : A))
  let φ₀ := Representation.openTrivialToBot hU.isCompact f₀
  refine ⟨(directSumCofan (fun _ : M.obj.V ↦ P₀)).inj m |>.hom.hom φ₀,
    (congrArg (fun f : P₀ ⟶ M ↦ f.hom.hom φ₀)
      (Cofan.IsColimit.fac (directSumCofanIsColimit (fun _ : M.obj.V ↦ P₀)) compAt m)).trans ?_⟩
  have hret : Representation.leftAvgToOpenTrivial hU φ₀ = f₀ := congrArg (· f₀)
    (Representation.leftAvgToOpenTrivial_comp_openTrivialToBot (A := A) (V := V₀) hU)
  let eFrob := Representation.compactSmoothIndFrobeniusEquiv U (htriv_sm U) M.obj.ρ
  let Φ := eFrob.symm (mkPsi m)
  change Φ (Representation.leftAvgToOpenTrivial hU φ₀) = m; rw [hret]
  exact ((Representation.compactSmoothIndFrobeniusEquiv_apply U (htriv_sm U) M.obj.ρ Φ
    (ULift.up (1 : A))).symm.trans
    (congrArg (· (ULift.up (1 : A))) (eFrob.apply_symm_apply (mkPsi m)))).trans (one_smul A m)

/-- The abelian category `Rep.Smooth.{u, v, max u v w} A H` has enough projectives whenever `H`
is a first-countable nonarchimedean group possessing an open subgroup `U₀` of `R`-invertible
pro-order. -/
theorem enoughProjectives_repSmooth [NonarchimedeanGroup H] [FirstCountableTopology H]
    {U₀ : OpenSubgroup H} (hU₀ : U₀.IsProOrderInvertible R) :
    EnoughProjectives (Rep.Smooth.{u, v, max u v w} A H) := by
  classical
  refine ⟨fun M ↦ ?_⟩
  have : ∀ _ : M.obj.V,
      Projective (compactSmoothIndBotTrivialObj (A := A) H (ULift.{max u w} A)) :=
    fun _ ↦ projective_compactSmoothIndBotTrivialObj hU₀ (ULift.{max u w} A)
  have : Projective (directSumCofan (fun _ : M.obj.V ↦
      compactSmoothIndBotTrivialObj (A := A) H (ULift.{max u w} A))).pt :=
    projective_directSumCofan_pt _
  obtain ⟨π, _⟩ := exists_epi_directSum_compactSmoothIndBotTrivialObj hU₀ M
  exact ⟨{ p := _, f := π }⟩

/-- Consequently, `Rep.Smooth.{u, v, max u v w} A H` satisfies `HasExt.{max u v w}` whenever `H`
is a first-countable nonarchimedean group with an open subgroup `U₀` of `R`-invertible pro-order. -/
theorem hasExt_repSmooth [NonarchimedeanGroup H] [FirstCountableTopology H]
    {U₀ : OpenSubgroup H} (hU₀ : U₀.IsProOrderInvertible R) :
    HasExt.{max u v w} (Rep.Smooth.{u, v, max u v w} A H) := by
  have : EnoughProjectives (Rep.Smooth.{u, v, max u v w} A H) := enoughProjectives_repSmooth hU₀
  exact hasExt_of_enoughProjectives.{max u v w} (Rep.Smooth.{u, v, max u v w} A H)
end RightRegularProjective
end Rep.Smooth
