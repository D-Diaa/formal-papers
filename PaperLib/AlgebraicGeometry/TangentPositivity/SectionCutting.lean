module

public import PaperLib.AlgebraicGeometry.TangentPositivity.SnapperPositivity

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.TangentPositivity.SerreCriterion
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents

/-!
# Effective Cartier Cutting Bound for Snapper Degrees

On an `n`-dimensional integral proper variety `X` over an infinite field `K` with an ample
invertible sheaf `L`, this module proves an inductive cutting bound for `r` global sections
`t_0, …, t_{r-1} ∈ Γ(L, ⊤)`:

* `pointDeg K L η`: the top self-intersection degree `Δ_{L|_{Z_η}, …, L|_{Z_η}}(𝒪_{Z_η})` of
  the closure `Z_η` of a point `η ∈ X`.
* `pointDeg_pos`: `0 < pointDeg K L η` for every `η ∈ X`.
* `exists_cut_finset`: for any family of points `p : Fin m → X` lying in the common zero locus
  of `t_0, …, t_{r-1}`, there exists a finite set `S : Finset X` contained in the common zero
  locus of `t_0, …, t_{r-1}` whose points specialize to every `p a` and satisfy
  `∑ η ∈ S, pointDeg K L η ≤ Δ_{L, …, L}(𝒪_X)`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section PointDegree

private def pointDim {X : Scheme.{u}} (η : X) : ℕ :=
  ((topologicalKrullDim (closure ({η} : Set X))).unbotD 0).toNat

private lemma pointDim_spec {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] (η : X) :
    topologicalKrullDim (closure ({η} : Set X)) = (pointDim η : WithBot ℕ∞) := by
  have _ : IrreducibleSpace (closure ({η} : Set X)) :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_singleton.closure
  have _ : Nonempty (IrreducibleCloseds (closure ({η} : Set X))) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have hnonneg : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({η} : Set X)) :=
    Order.krullDim_nonneg
  have hle : topologicalKrullDim (closure ({η} : Set X)) ≤ topologicalKrullDim X :=
    (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
  have hne_top : topologicalKrullDim X ≠ ⊤ :=
    topologicalKrullDim_ne_top_of_locallyOfFiniteType (X ↘ Spec (.of K))
  cases hval : topologicalKrullDim (closure ({η} : Set X)) with
  | bot =>
    rw [hval] at hnonneg
    exact absurd hnonneg (by simp)
  | coe e =>
    cases e with
    | top =>
      rw [hval] at hle
      exact absurd (le_antisymm le_top hle) hne_top
    | coe m =>
      simp [pointDim, hval]

/-- The top Snapper self-intersection degree of `L` restricted to the integral subscheme
`closedPointClosure η`. -/
def pointDeg (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) (η : X) : ℤ :=
  snapperDiff K
    (List.replicate (pointDim η) ((InvertibleSheaf.pullback (closedPointClosureι η)).obj L))
    (𝟙_ (closedPointClosure η).Modules)

/-- For an ample invertible sheaf `L` on a proper `K`-scheme (`[Infinite K]`), every point
closure has strictly positive Snapper degree `pointDeg K L η`. -/
theorem pointDeg_pos (K : Type u) [Field K] [Infinite K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) (η : X) :
    0 < pointDeg K L η := by
  have _ : IsProper (closedPointClosure η ↘ Spec (.of K)) := by
    change IsProper (closedPointClosureι η ≫ (X ↘ Spec (.of K)))
    infer_instance
  have hLη : ((InvertibleSheaf.pullback (closedPointClosureι η)).obj L).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hL).pullback_of_isClosedImmersion
      (closedPointClosureι η)
  have hdim : topologicalKrullDim (closedPointClosure η) = (pointDim η : WithBot ℕ∞) :=
    (topologicalKrullDim_closedPointClosure η).trans (pointDim_spec (K := K) η)
  exact snapperDiff_replicate_pos_of_isAmple K hdim _ hLη

private lemma pointDeg_genericPoint (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] [IsIntegral X]
    {n : ℕ} (hdimX : topologicalKrullDim X = (n : WithBot ℕ∞)) (L : InvertibleSheaf X) :
    pointDeg K L (genericPoint X) = snapperDiff K (List.replicate n L) (𝟙_ X.Modules) := by
  have hdim_gen : pointDim (genericPoint X) = n := by
    have h1 : (pointDim (genericPoint X) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
      rw [← pointDim_spec (K := K) (genericPoint X), genericPoint_spec X,
        (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hdimX]
    exact_mod_cast h1
  dsimp only [pointDeg]
  rw [hdim_gen]
  let g := closedPointClosureι (genericPoint X)
  have hsurj_g : Function.Surjective g.base := by
    have hrange : Set.range g.base = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← genericPoint_spec X]
      exact g.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr
          ⟨genericPoint (closedPointClosure (genericPoint X)),
            closedPointClosureι_genericPoint (genericPoint X)⟩)
    exact Set.range_eq_univ.mp hrange
  have _ : Surjective g := ⟨hsurj_g⟩
  have _ : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  have _ : IsProper (closedPointClosure (genericPoint X) ↘ Spec (.of K)) := by
    change IsProper (g ≫ (X ↘ Spec (.of K)))
    infer_instance
  have _ : g.IsOver (Spec (.of K)) := ⟨rfl⟩
  let eUnit : (Scheme.Modules.pushforward g).obj
      (𝟙_ (closedPointClosure (genericPoint X)).Modules) ≅ 𝟙_ X.Modules :=
    pushforwardUnitIsoOfIsIso g
  rw [← snapperDiff_congr K _ eUnit, snapperDiff_pushforward_isAffineHom K g, List.map_replicate]

private lemma forall₂_replicate_same {α : Type*} {R : α → α → Prop} {a b : α} (h : R a b) :
    ∀ n : ℕ, List.Forall₂ R (List.replicate n a) (List.replicate n b)
  | 0 => List.Forall₂.nil
  | n + 1 => List.Forall₂.cons h (forall₂_replicate_same h n)

private lemma pointDeg_pullback_eq (K : Type u) [Field K] {Z X : Scheme.{u}}
    [Scheme.Over Z (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
    [IsProper (Z ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of K))]
    (L : InvertibleSheaf X) (ζ : Z) :
    pointDeg K L (i ζ) =
      pointDeg K ((InvertibleSheaf.pullback i).obj L) ζ := by
  obtain ⟨e, he⟩ := isIso_closedPointClosure_pullback i ζ
  have hdim_eq : pointDim (i ζ) = pointDim ζ := by
    have h1 : (pointDim (i ζ) : WithBot ℕ∞) = (pointDim ζ : WithBot ℕ∞) := by
      rw [← pointDim_spec (K := K) (i ζ), ← pointDim_spec (K := K) ζ,
        ← topologicalKrullDim_closedPointClosure (i ζ),
        ← topologicalKrullDim_closedPointClosure ζ]
      exact (TopCat.homeoOfIso
        (Scheme.forgetToTop.mapIso e.symm)).isHomeomorph.topologicalKrullDim_eq
    exact_mod_cast h1
  dsimp only [pointDeg]
  rw [hdim_eq]
  have _ : IsProper (closedPointClosure ζ ↘ Spec (.of K)) := by
    change IsProper (closedPointClosureι ζ ≫ (Z ↘ Spec (.of K)))
    infer_instance
  have _ : IsProper (closedPointClosure (i ζ) ↘ Spec (.of K)) := by
    change IsProper (closedPointClosureι (i ζ) ≫ (X ↘ Spec (.of K)))
    infer_instance
  have _ : e.hom.IsOver (Spec (.of K)) := ⟨by
    change e.hom ≫ (closedPointClosureι (i ζ) ≫ (X ↘ Spec (.of K))) =
      closedPointClosureι ζ ≫ (Z ↘ Spec (.of K))
    have hi : i ≫ (X ↘ Spec (.of K)) = Z ↘ Spec (.of K) :=
      (inferInstance : i.IsOver (Spec (.of K))).1
    rw [← Category.assoc, he, Category.assoc, hi]⟩
  have _ : IsAffineHom e.hom := inferInstance
  let eUnit : (Scheme.Modules.pushforward e.hom).obj (𝟙_ (closedPointClosure ζ).Modules) ≅
      𝟙_ (closedPointClosure (i ζ)).Modules :=
    pushforwardUnitIsoOfIsIso e.hom
  rw [← snapperDiff_congr K _ eUnit, snapperDiff_pushforward_isAffineHom K e.hom,
    List.map_replicate]
  refine snapperDiff_congr_list K ?_ _
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback e.hom).obj
        ((InvertibleSheaf.pullback (closedPointClosureι (i ζ))).obj L)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (closedPointClosureι ζ)).obj
        ((InvertibleSheaf.pullback i).obj L)) := by
    simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, he]
  exact forall₂_replicate_same
    (R := fun L₁ L₂ ↦ LineBundleClass.mk L₁ = LineBundleClass.mk L₂) hmk _

end PointDegree

section CuttingInduction

private lemma exists_topDim_specializes_of_effectiveCartier (K : Type u) [Field K]
    {Z : Scheme.{u}} [Z.Over (Spec (.of K))] [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    [IsIntegral Z] [IsLocallyNoetherian Z] {d : ℕ}
    (hdim : topologicalKrullDim Z = ((d + 1 : ℕ) : WithBot ℕ∞))
    {I : Z.IdealSheafData} (hI : I.IsEffectiveCartier) {z₀ : Z} (hz₀ : z₀ ∈ (I.support : Set Z)) :
    ∃ z ∈ (I.support : Set Z), z ⤳ z₀ ∧
      topologicalKrullDim (closure ({z} : Set Z)) = (d : WithBot ℕ∞) := by
  obtain ⟨U, hz₀U, a, ha, hIa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI z₀
  let hU : IsAffineOpen U.1 := U.2
  have _ : Nonempty (Spec Γ(Z, U)) := ⟨hU.isoSpec.hom ⟨z₀, hz₀U⟩⟩
  have _ : IsIntegral (Spec Γ(Z, U)) := isIntegral_of_isOpenImmersion hU.fromSpec
  have _ : IsLocallyNoetherian (Spec Γ(Z, U)) := isLocallyNoetherian_of_isOpenImmersion hU.fromSpec
  let a' : Γ(Spec Γ(Z, U), ⊤) := (Scheme.ΓSpecIso Γ(Z, U)).inv a
  have ha'0 : a' ≠ 0 := by
    intro h0
    have h0' : a = 0 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(Z, U)).inv).1
      (by simpa [a'] using h0)
    let x₀ : Spec Γ(Z, U) := hU.primeIdealOf ⟨z₀, hz₀U⟩
    have _ : Nontrivial Γ(Z, U) :=
      ⟨⟨0, 1, fun h01 ↦ x₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (h01 ▸ x₀.asIdeal.zero_mem) isUnit_one)⟩⟩
    exact zero_ne_one (ha (by simp [h0'] : a • (0 : Γ(Z, U)) = a • (1 : Γ(Z, U))))
  have hmem_iff (q : Spec Γ(Z, U)) :
      q ∈ (Spec Γ(Z, U)).zeroLocus {a'} ↔ hU.fromSpec q ∈ (I.support : Set Z) := by
    have hqU : hU.fromSpec q ∈ U.1 := by
      rw [← SetLike.mem_coe, ← hU.range_fromSpec]
      exact Set.mem_range_self q
    rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hqU, hIa,
      Scheme.mem_zeroLocus_iff, Scheme.mem_zeroLocus_iff]
    constructor
    · intro hq f hf hmem
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [Z.basicOpen_mul] at hmem
      exact hq a' (Set.mem_singleton a')
        (by rw [← hU.fromSpec_preimage_basicOpen']; exact hmem.1)
    · intro hq f hf hmem
      rw [Set.mem_singleton_iff] at hf
      subst hf
      rw [← hU.fromSpec_preimage_basicOpen'] at hmem
      exact hq a (Ideal.mem_span_singleton_self a) hmem
  let x' : Spec Γ(Z, U) := hU.primeIdealOf ⟨z₀, hz₀U⟩
  have hx'_zero : x' ∈ (Spec Γ(Z, U)).zeroLocus {a'} := by
    rw [hmem_iff, hU.fromSpec_primeIdealOf ⟨z₀, hz₀U⟩]
    exact hz₀
  obtain ⟨y', hy'_max, hy'_sp⟩ := Scheme.exists_maximal_mem_zeroLocus_specializes hx'_zero
  have hy'_coh : Order.coheight y' = 1 :=
    Scheme.coheight_eq_one_of_maximal_mem_zeroLocus ha'0 hy'_max
  let z : Z := hU.fromSpec y'
  have hz_supp : z ∈ (I.support : Set Z) := (hmem_iff y').mp hy'_max.prop
  have hz_sp : z ⤳ z₀ := by
    have h1 := hy'_sp.map hU.fromSpec.continuous
    rwa [hU.fromSpec_primeIdealOf ⟨z₀, hz₀U⟩] at h1
  have hz_coh : Order.coheight z = 1 :=
    (coheight_eq_of_isOpenImmersion hU.fromSpec (x := y')).trans hy'_coh
  have hform := coheight_add_height_eq_topologicalKrullDim K z
  rw [hz_coh, hdim, TauCeti.height_eq_topologicalKrullDim_closure_singleton] at hform
  have hz_dim : topologicalKrullDim (closure ({z} : Set Z)) = (d : WithBot ℕ∞) := by
    cases hval : topologicalKrullDim (closure ({z} : Set Z)) with
    | bot =>
      rw [hval, WithBot.add_bot] at hform
      exact absurd hform WithBot.bot_ne_coe
    | coe e =>
      rw [hval] at hform
      have he' : (1 : ℕ∞) + e = ((d + 1 : ℕ) : ℕ∞) := by exact_mod_cast hform
      cases e with
      | top =>
        have htop : (⊤ : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := by simpa using he'
        exact absurd htop (ENat.top_ne_natCast _)
      | coe m =>
        have hm : 1 + m = d + 1 := by exact_mod_cast he'
        exact_mod_cast (by omega : m = d)
  exact ⟨z, hz_supp, hz_sp, hz_dim⟩

private lemma nontrivial_unit_stalk' (Z : Scheme.{u}) (z : Z) :
    Nontrivial ((𝟙_ Z.Modules).presheaf.stalk z) := by
  let oneTop : Γ(𝟙_ Z.Modules, ⊤) := (1 : Γ(Z, ⊤))
  refine ⟨⟨(𝟙_ Z.Modules).presheaf.germ ⊤ z (Opens.mem_top z) oneTop, 0, fun h0 ↦ ?_⟩⟩
  rw [← map_zero ((𝟙_ Z.Modules).presheaf.germ ⊤ z (Opens.mem_top z)).hom] at h0
  obtain ⟨W, hzW, i, j, hij⟩ := (𝟙_ Z.Modules).presheaf.germ_eq z (Opens.mem_top z)
    (Opens.mem_top z) oneTop 0 h0
  have h10 : (1 : Γ(Z, W)) = (0 : Γ(Z, W)) := by
    have h1 : (𝟙_ Z.Modules).presheaf.map i.op oneTop = (1 : Γ(Z, W)) :=
      map_one (Z.presheaf.map i.op).hom
    have h2 : (𝟙_ Z.Modules).presheaf.map j.op (0 : Γ(𝟙_ Z.Modules, ⊤)) = (0 : Γ(Z, W)) :=
      map_zero (Z.presheaf.map j.op).hom
    exact h1.symm.trans (hij.trans h2)
  have hstalk := congrArg (Z.presheaf.germ W z hzW) h10
  rw [map_one, map_zero] at hstalk
  exact one_ne_zero hstalk

private lemma supportSet_pushforward_subscheme' {Z : Scheme.{u}} (I : Z.IdealSheafData) :
    supportSet ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) =
      (I.support : Set Z) := by
  have hunit : supportSet (𝟙_ I.subscheme.Modules) = Set.univ := by
    ext w
    simp only [Set.mem_univ, iff_true]
    exact nontrivial_unit_stalk' I.subscheme w
  rw [supportSet_pushforward_closedImmersion I.subschemeι (𝟙_ I.subscheme.Modules), hunit,
    Set.image_univ, Scheme.IdealSheafData.range_subschemeι]

private lemma length_stalk_ne_top_of_dim_eq_supportDim (K : Type u) [Field K]
    {Z : Scheme.{u}} [Z.Over (Spec (.of K))] [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    [IsLocallyNoetherian Z] (M : Z.Modules) [M.IsCoherent] {d : ℕ}
    (hM_dim : supportDim M ≤ (d : WithBot ℕ∞)) {z : Z}
    (hz_dim : topologicalKrullDim (closure ({z} : Set Z)) = (d : WithBot ℕ∞)) :
    Module.length (Z.presheaf.stalk z) (M.presheaf.stalk z) ≠ ⊤ := by
  refine length_stalk_ne_top_of_minimal_support M z fun y hyM hyz ↦ ?_
  by_contra hne
  have hcl_sub : closure ({z} : Set Z) ⊆ closure ({y} : Set Z) :=
    isClosed_closure.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hyz))
  have hy_not : y ∉ closure ({z} : Set Z) := fun hmem ↦
    hne (hyz.antisymm (specializes_iff_mem_closure.mpr hmem)).eq
  have hcl_subM : closure ({y} : Set Z) ⊆ supportSet M :=
    (isClosed_supportSet M).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hyM)
  let Zy := closedPointClosure y
  let iy := closedPointClosureι y
  let Sz : Set Zy := iy.base ⁻¹' closure ({z} : Set Z)
  have hSz_closed : IsClosed Sz := isClosed_closure.preimage iy.continuous
  have hgen_not : genericPoint Zy ∉ Sz := by
    change iy.base (genericPoint Zy) ∉ closure ({z} : Set Z)
    rwa [closedPointClosureι_genericPoint y]
  have hSz_dim : topologicalKrullDim Sz = topologicalKrullDim (closure ({z} : Set Z)) := by
    have hrange : iy.base '' Sz = closure ({z} : Set Z) := by
      rw [Set.image_preimage_eq_iff]
      have hy_mem : y ∈ Set.range iy.base :=
        ⟨genericPoint Zy, closedPointClosureι_genericPoint y⟩
      exact hcl_sub.trans
        (iy.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hy_mem))
    let e : Sz ≃ₜ closure ({z} : Set Z) :=
      ((iy.isClosedEmbedding.isEmbedding.comp
        Topology.IsEmbedding.subtypeVal).toHomeomorph).trans
        (Homeomorph.setCongr (by
          simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hrange))
    exact e.isHomeomorph.topologicalKrullDim_eq
  have _ : LocallyOfFiniteType (Zy ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (iy ≫ (Z ↘ Spec (.of K)))
    infer_instance
  have hlt := topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := K) hSz_closed hgen_not
  rw [hSz_dim, hz_dim, topologicalKrullDim_closedPointClosure y] at hlt
  have hle : topologicalKrullDim (closure ({y} : Set Z)) ≤ supportDim M :=
    (Topology.IsEmbedding.inclusion hcl_subM).isInducing.topologicalKrullDim_le
  exact not_lt_of_ge (hle.trans hM_dim) hlt

private lemma cut_step_single (K : Type u) [Field K] [Infinite K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) (t : Γ(L.obj, ⊤)) (η : X) :
    ∃ T : Finset X,
      (∑ ξ ∈ T, pointDeg K L ξ) ≤ pointDeg K L η ∧
      (∀ ξ ∈ T, η ⤳ ξ ∧ ξ ∉ L.obj.nonvanishingLocus t) ∧
      (∀ p : X, η ⤳ p → p ∉ L.obj.nonvanishingLocus t → ∃ ξ ∈ T, ξ ⤳ p) := by
  classical
  have _ : IsNoetherian (Spec (.of K)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have _ : IsLocallyNoetherian X := inferInstance
  by_cases hηt : η ∈ L.obj.nonvanishingLocus t
  · let Z := closedPointClosure η
    let ι := closedPointClosureι η
    have _ : IsProper (Z ↘ Spec (.of K)) := by
      change IsProper (ι ≫ (X ↘ Spec (.of K)))
      infer_instance
    have _ : IsNoetherian Z := isNoetherian_of_finiteType (Z ↘ Spec (.of K))
    have _ : IsLocallyNoetherian Z := inferInstance
    have _ : ι.IsOver (Spec (.of K)) := ⟨rfl⟩
    let LZ : InvertibleSheaf Z := (InvertibleSheaf.pullback ι).obj L
    have hLZ : LZ.IsAmple := by
      rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
      exact (InvertibleSheaf.isAmple_iff.mp hL).pullback_of_isClosedImmersion ι
    let tZ : Γ(LZ.obj, ⊤) := InvertibleSheaf.pullbackGlobalSection ι L t
    have hgen_nv : genericPoint Z ∈ LZ.obj.nonvanishingLocus tZ := by
      rw [InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection]
      change ι (genericPoint Z) ∈ L.obj.nonvanishingLocus t
      rwa [closedPointClosureι_genericPoint η]
    have htZ_ne : tZ ≠ 0 := by
      intro h0
      rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hgen_nv
      exact hgen_nv
    have hregZ : LZ.IsRegularSection tZ := InvertibleSheaf.isRegularSection_iff_ne_zero.mpr htZ_ne
    let IZ : Z.IdealSheafData := LZ.zeroLocusIdealSheaf tZ
    have hIZ : IZ.IsEffectiveCartier := hregZ.isEffectiveCartier_zeroLocusIdealSheaf
    have hZ_dim : topologicalKrullDim Z = (pointDim η : WithBot ℕ∞) :=
      (topologicalKrullDim_closedPointClosure η).trans (pointDim_spec (K := K) η)
    have hrange_ι : Set.range ι.base = closure ({η} : Set X) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        have hsp := (genericPoint_specializes w).map ι.continuous
        rw [closedPointClosureι_genericPoint η] at hsp
        exact specializes_iff_mem_closure.mp hsp
      · exact ι.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint Z, closedPointClosureι_genericPoint η⟩)
    by_cases hcase : pointDim η = 0 ∨ IZ = ⊤
    · refine ⟨∅, by rw [Finset.sum_empty]; exact le_of_lt (pointDeg_pos K L hL η),
        fun _ h ↦ (Finset.notMem_empty _ h).elim, fun p hηp hpt ↦ ?_⟩
      exfalso
      have hp_cl : p ∈ Set.range ι.base := by
        rw [hrange_ι]
        exact specializes_iff_mem_closure.mp hηp
      obtain ⟨z_p, hzp⟩ := hp_cl
      have hzp_not : z_p ∉ LZ.obj.nonvanishingLocus tZ := by
        rw [InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection]
        change ι z_p ∉ L.obj.nonvanishingLocus t
        rwa [hzp]
      have hzp_supp : z_p ∈ (IZ.support : Set Z) := by
        have hcompl := congrArg SetLike.coe (LZ.compl_support_zeroLocusIdealSheaf tZ)
        by_contra hnot
        have hmem : z_p ∈ (LZ.obj.nonvanishingLocus tZ : Set Z) := by
          rw [← hcompl]; exact hnot
        exact hzp_not hmem
      rcases hcase with hd0 | hIZ_top
      · have hne : z_p ≠ genericPoint Z := fun heq ↦ hzp_not (heq ▸ hgen_nv)
        let C₀ : IrreducibleCloseds Z :=
          ⟨closure ({z_p} : Set Z), isIrreducible_singleton.closure, isClosed_closure⟩
        let C₁ : IrreducibleCloseds Z :=
          ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩
        have hlt : C₀ < C₁ := by
          refine lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ ?_
          have hmem : genericPoint Z ∈ closure ({z_p} : Set Z) := by
            have := congrArg SetLike.coe heq
            change genericPoint Z ∈ (C₀ : Set Z)
            rw [this]
            exact Set.mem_univ _
          exact hne ((genericPoint_specializes z_p).antisymm
            (specializes_iff_mem_closure.mpr hmem)).eq.symm
        let seq : LTSeries (IrreducibleCloseds Z) :=
          RelSeries.fromListIsChain [C₀, C₁] (List.cons_ne_nil _ _) (by simp [hlt])
        have h1 : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
          rw [topologicalKrullDim]
          simpa [seq] using Order.LTSeries.length_le_krullDim seq
        rw [hZ_dim, hd0] at h1
        exact absurd (by exact_mod_cast h1 : 1 ≤ 0) (by omega)
      · rw [hIZ_top, Scheme.IdealSheafData.support_top] at hzp_supp
        exact hzp_supp
    · push Not at hcase
      obtain ⟨hd_ne0, hIZ_ne⟩ := hcase
      obtain ⟨d', hd'⟩ : ∃ d', pointDim η = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd_ne0
      have hZ_dim' : topologicalKrullDim Z = ((d' + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hZ_dim, hd']
      let MZ : Z.Modules := (Scheme.Modules.pushforward IZ.subschemeι).obj (𝟙_ IZ.subscheme.Modules)
      have _ : IsNoetherian IZ.subscheme := isNoetherian_of_finiteType IZ.subschemeι
      have _ : IsLocallyNoetherian IZ.subscheme := inferInstance
      have _ : (𝟙_ IZ.subscheme.Modules).IsCoherent := inferInstance
      have _ : MZ.IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite IZ.subschemeι (𝟙_ IZ.subscheme.Modules)
      have hMZ_dim : supportDim MZ = (d' : WithBot ℕ∞) :=
        supportDim_effectiveCartier_eq_pred K hZ_dim' hIZ hIZ_ne
      obtain ⟨TZ, hTZ_dim, hTZ_cov⟩ := exists_finset_topDim_supportSet MZ d' hMZ_dim.le
      let TZ' : Finset Z := TZ.filter (fun z ↦ z ∈ supportSet MZ)
      let T : Finset X := TZ'.image ι.base
      refine ⟨T, ?_, ?_, ?_⟩
      · rw [Finset.sum_image (fun a _ b _ hab ↦ ι.isClosedEmbedding.injective hab)]
        have hle1 : ∑ z ∈ TZ', pointDeg K L (ι z) ≤
            ∑ z ∈ TZ, (stalkLength MZ z : ℤ) *
              snapperDiff K
                ((List.replicate d' LZ).map (InvertibleSheaf.pullback (closedPointClosureι z)).obj)
                (𝟙_ (closedPointClosure z).Modules) := by
          calc ∑ z ∈ TZ', pointDeg K L (ι z)
              ≤ ∑ z ∈ TZ', (stalkLength MZ z : ℤ) *
                  snapperDiff K
                    ((List.replicate d' LZ).map
                      (InvertibleSheaf.pullback (closedPointClosureι z)).obj)
                    (𝟙_ (closedPointClosure z).Modules) := by
                refine Finset.sum_le_sum fun z hz ↦ ?_
                obtain ⟨hzTZ, hzM⟩ := Finset.mem_filter.mp hz
                rw [pointDeg_pullback_eq K ι L z, List.map_replicate]
                have hdim_z : pointDim z = d' := by
                  have h1 : (pointDim z : WithBot ℕ∞) = (d' : WithBot ℕ∞) :=
                    (pointDim_spec (K := K) z).symm.trans (hTZ_dim z hzTZ)
                  exact_mod_cast h1
                dsimp only [pointDeg]
                rw [hdim_z]
                have hfin := length_stalk_ne_top_of_dim_eq_supportDim K MZ hMZ_dim.le
                  (hTZ_dim z hzTZ)
                have hpos_len : 0 < stalkLength MZ z :=
                  (stalkLength_pos_iff_nontrivial_of_ne_top MZ z hfin).mpr hzM
                have hge1 : (1 : ℤ) ≤ (stalkLength MZ z : ℤ) := by exact_mod_cast hpos_len
                have hdimz : topologicalKrullDim (closedPointClosure z) = (d' : WithBot ℕ∞) :=
                  (topologicalKrullDim_closedPointClosure z).trans (hTZ_dim z hzTZ)
                have _ : IsProper (closedPointClosure z ↘ Spec (.of K)) := by
                  change IsProper (closedPointClosureι z ≫ (Z ↘ Spec (.of K)))
                  infer_instance
                have hLz_amp :
                    ((InvertibleSheaf.pullback (closedPointClosureι z)).obj LZ).IsAmple := by
                  rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
                  exact (InvertibleSheaf.isAmple_iff.mp hLZ).pullback_of_isClosedImmersion
                    (closedPointClosureι z)
                have hpos_deg := snapperDiff_replicate_pos_of_isAmple K hdimz _ hLz_amp
                calc snapperDiff K (List.replicate d'
                        ((InvertibleSheaf.pullback (closedPointClosureι z)).obj LZ))
                        (𝟙_ (closedPointClosure z).Modules)
                    = 1 * snapperDiff K (List.replicate d'
                        ((InvertibleSheaf.pullback (closedPointClosureι z)).obj LZ))
                        (𝟙_ (closedPointClosure z).Modules) := (one_mul _).symm
                  _ ≤ (stalkLength MZ z : ℤ) * snapperDiff K (List.replicate d'
                        ((InvertibleSheaf.pullback (closedPointClosureι z)).obj LZ))
                        (𝟙_ (closedPointClosure z).Modules) :=
                      mul_le_mul_of_nonneg_right hge1 (le_of_lt hpos_deg)
            _ ≤ ∑ z ∈ TZ, (stalkLength MZ z : ℤ) *
                  snapperDiff K
                    ((List.replicate d' LZ).map
                      (InvertibleSheaf.pullback (closedPointClosureι z)).obj)
                    (𝟙_ (closedPointClosure z).Modules) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
                intro z hzTZ _
                have hdimz : topologicalKrullDim (closedPointClosure z) = (d' : WithBot ℕ∞) :=
                  (topologicalKrullDim_closedPointClosure z).trans (hTZ_dim z hzTZ)
                have _ : IsProper (closedPointClosure z ↘ Spec (.of K)) := by
                  change IsProper (closedPointClosureι z ≫ (Z ↘ Spec (.of K)))
                  infer_instance
                have hLz_amp :
                    ((InvertibleSheaf.pullback (closedPointClosureι z)).obj LZ).IsAmple := by
                  rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
                  exact (InvertibleSheaf.isAmple_iff.mp hLZ).pullback_of_isClosedImmersion
                    (closedPointClosureι z)
                rw [List.map_replicate]
                exact mul_nonneg (Int.natCast_nonneg _)
                  (le_of_lt (snapperDiff_replicate_pos_of_isAmple K hdimz _ hLz_amp))
        have hsum_eq := snapperDiff_eq_sum_stalkLength_mul K LZ hLZ (List.replicate d' LZ)
          (List.length_replicate) TZ hTZ_dim MZ hMZ_dim.le hTZ_cov
        have hcons := snapperDiff_cons_eq_subscheme (k := K) LZ hLZ hIZ (List.replicate d' LZ)
        have hcongr : snapperDiff K (hIZ.divisorLineBundle :: List.replicate d' LZ) (𝟙_ Z.Modules) =
            snapperDiff K (LZ :: List.replicate d' LZ) (𝟙_ Z.Modules) :=
          snapperDiff_congr_list K
            (List.Forall₂.cons hregZ.mk_divisorLineBundle_zeroLocusIdealSheaf
              (forall₂_replicate_same
                (R := fun L₁ L₂ ↦ LineBundleClass.mk L₁ = LineBundleClass.mk L₂) rfl _))
            (𝟙_ Z.Modules)
        calc ∑ z ∈ TZ', pointDeg K L (ι z)
            ≤ snapperDiff K (List.replicate d' LZ) MZ := hsum_eq ▸ hle1
          _ = snapperDiff K (hIZ.divisorLineBundle :: List.replicate d' LZ) (𝟙_ Z.Modules) :=
              hcons.symm
          _ = snapperDiff K (LZ :: List.replicate d' LZ) (𝟙_ Z.Modules) := hcongr
          _ = pointDeg K L η := by
              dsimp only [pointDeg, LZ, Z, ι]
              rw [hd', List.replicate_succ]
      · intro ξ hξ
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hξ
        obtain ⟨_, hzM⟩ := Finset.mem_filter.mp hz
        refine ⟨?_, ?_⟩
        · have hsp := (genericPoint_specializes z).map ι.continuous
          rwa [closedPointClosureι_genericPoint η] at hsp
        · rw [supportSet_pushforward_subscheme'] at hzM
          have hcompl := congrArg SetLike.coe (LZ.compl_support_zeroLocusIdealSheaf tZ)
          intro hmem
          have hmemZ : z ∈ (LZ.obj.nonvanishingLocus tZ : Set Z) := by
            change z ∈ LZ.obj.nonvanishingLocus tZ
            rw [InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection]
            exact hmem
          rw [← hcompl] at hmemZ
          exact hmemZ hzM
      · intro p hηp hpt
        have hp_cl : p ∈ Set.range ι.base := by
          rw [hrange_ι]
          exact specializes_iff_mem_closure.mp hηp
        obtain ⟨z_p, hzp⟩ := hp_cl
        have hzp_supp : z_p ∈ (IZ.support : Set Z) := by
          have hcompl := congrArg SetLike.coe (LZ.compl_support_zeroLocusIdealSheaf tZ)
          by_contra hnot
          have hmem : z_p ∈ (LZ.obj.nonvanishingLocus tZ : Set Z) := by
            rw [← hcompl]; exact hnot
          change z_p ∈ LZ.obj.nonvanishingLocus tZ at hmem
          rw [InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection] at hmem
          exact hpt (hzp ▸ hmem)
        obtain ⟨z, hz_supp, hz_sp, hz_dim⟩ :=
          exists_topDim_specializes_of_effectiveCartier K hZ_dim' hIZ hzp_supp
        have hzM : z ∈ supportSet MZ := by
          rwa [supportSet_pushforward_subscheme']
        have hzTZ' : z ∈ TZ' := Finset.mem_filter.mpr ⟨hTZ_cov z hzM hz_dim, hzM⟩
        refine ⟨ι z, Finset.mem_image.mpr ⟨z, hzTZ', rfl⟩, ?_⟩
        simpa only [hzp] using hz_sp.map ι.continuous
  · refine ⟨{η}, by rw [Finset.sum_singleton], ?_,
      fun p hηp _ ↦ ⟨η, Finset.mem_singleton_self η, hηp⟩⟩
    intro ξ hξ
    rw [Finset.mem_singleton.mp hξ]
    exact ⟨specializes_rfl, hηt⟩

private lemma sum_biUnion_le_sum {α : Type*} [DecidableEq α] (S : Finset α)
    (T : α → Finset α) (f : α → ℤ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S.biUnion T, f x ≤ ∑ a ∈ S, ∑ x ∈ T a, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hle : ∑ x ∈ T a ∪ S.biUnion T, f x ≤ ∑ x ∈ T a, f x + ∑ x ∈ S.biUnion T, f x := by
      have hunion := Finset.sum_union_inter (s₁ := T a) (s₂ := S.biUnion T) (f := f)
      have hinter : 0 ≤ ∑ x ∈ T a ∩ S.biUnion T, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

/-- Cutting an integral proper variety `X` by `r` sections `t_0, …, t_{r-1}` of an ample
invertible sheaf `L` yields a finite set `S : Finset X` lying in their common zero locus,
specializing to any prescribed family `p : Fin m → X` in the common zero locus, and with total
Snapper degree `∑ η ∈ S, pointDeg K L η ≤ Δ_{L, …, L}(𝒪_X)`. -/
theorem exists_cut_finset (K : Type u) [Field K] [Infinite K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] [IsIntegral X]
    {n : ℕ} (hdimX : topologicalKrullDim X = (n : WithBot ℕ∞))
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    {r m : ℕ} (t : Fin r → Γ(L.obj, ⊤)) (p : Fin m → X)
    (hp_van : ∀ a j, p a ∉ L.obj.nonvanishingLocus (t j)) :
    ∀ j ≤ r, ∃ S : Finset X,
      (∑ η ∈ S, pointDeg K L η) ≤ snapperDiff K (List.replicate n L) (𝟙_ X.Modules) ∧
      (∀ η ∈ S, ∀ (i : Fin r), i.1 < j → η ∉ L.obj.nonvanishingLocus (t i)) ∧
      (∀ a : Fin m, ∃ η ∈ S, η ⤳ p a) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨{genericPoint X}, ?_, fun _ _ i hi ↦ (Nat.not_lt_zero i.1 hi).elim,
      fun a ↦ ⟨genericPoint X, Finset.mem_singleton_self _, genericPoint_specializes (p a)⟩⟩
    rw [Finset.sum_singleton, pointDeg_genericPoint K hdimX L]
  | succ j ih =>
    intro hjr
    obtain ⟨S, hS_sum, hS_van, hS_cov⟩ := ih (Nat.le_of_succ_le hjr)
    let jFin : Fin r := ⟨j, hjr⟩
    have hstep : ∀ η : X, ∃ T : Finset X,
        (∑ ξ ∈ T, pointDeg K L ξ) ≤ pointDeg K L η ∧
        (∀ ξ ∈ T, η ⤳ ξ ∧ ξ ∉ L.obj.nonvanishingLocus (t jFin)) ∧
        (∀ q : X, η ⤳ q → q ∉ L.obj.nonvanishingLocus (t jFin) → ∃ ξ ∈ T, ξ ⤳ q) :=
      fun η ↦ cut_step_single K L hL (t jFin) η
    choose T hT_sum hT_prop hT_cov using hstep
    refine ⟨S.biUnion T, ?_, ?_, ?_⟩
    · calc ∑ ξ ∈ S.biUnion T, pointDeg K L ξ
          ≤ ∑ η ∈ S, ∑ ξ ∈ T η, pointDeg K L ξ :=
            sum_biUnion_le_sum S T (pointDeg K L) (fun ξ ↦ le_of_lt (pointDeg_pos K L hL ξ))
        _ ≤ ∑ η ∈ S, pointDeg K L η := Finset.sum_le_sum fun η _ ↦ hT_sum η
        _ ≤ snapperDiff K (List.replicate n L) (𝟙_ X.Modules) := hS_sum
    · intro ξ hξ i hi
      obtain ⟨η, hηS, hξT⟩ := Finset.mem_biUnion.mp hξ
      obtain ⟨hηξ, hξj⟩ := hT_prop η ξ hξT
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · intro hmem
        exact hS_van η hηS i hlt (hηξ.mem_open (L.obj.nonvanishingLocus (t i)).isOpen hmem)
      · have hi_eq : i = jFin := Fin.ext heq
        rwa [hi_eq]
    · intro a
      obtain ⟨η, hηS, hηp⟩ := hS_cov a
      obtain ⟨ξ, hξT, hξp⟩ := hT_cov η (p a) hηp (hp_van a jFin)
      exact ⟨ξ, Finset.mem_biUnion.mpr ⟨η, hηS, hξT⟩, hξp⟩

end CuttingInduction

end AlgebraicGeometry

end
