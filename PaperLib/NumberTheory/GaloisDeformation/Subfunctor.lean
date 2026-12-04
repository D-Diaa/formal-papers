module

public import PaperLib.NumberTheory.GaloisDeformation.TangentSpace
public import Mathlib.CategoryTheory.Subfunctor.Image

import PaperLib.NumberTheory.GaloisDeformation.TruncatedPolynomial

/-!
# Deformation Subfunctors, Tangent Subspaces, and Orbit-Functor Separation of $(H_4)$

Building on `PaperLib.NumberTheory.GaloisDeformation.TangentSpace` and
`PaperLib.NumberTheory.GaloisDeformation.TruncatedPolynomial`, this module develops the
theory of fiber-product-closed deformation conditions on covariant functors $F : \mathcal{C}_\Lambda
\to \mathsf{Set}$ and constructs the explicit orbit functor $F_{\mathrm{orb}} : \mathcal{C}_k \to
\mathsf{Set}$ separating $(H_0) + (H_1) + (H_2) + (H_3)$ from Schlessinger's pro-representability
condition $(H_4)$:

1. **Subfunctor deformation conditions (`TauCeti.Deformation`)**: `IsDeformationCondition` and
   `IsStrongDeformationCondition` on `CategoryTheory.Subfunctor F`, inheritance of $(H_0)$,
   $(H_1)$, $(H_2)$, $(H_3)$, $(H_4)$, `HasSurjectivePullbackLifting`, and
   `PreservesSurjectivePullbacks` onto `D.toFunctor`, the $k$-linear tangent subspace
   `deformationTangentSubmodule D` ($D(k[\varepsilon]) \subseteq t_F$) and $k$-linear equivalence
   `subfunctorTangentLinearEquiv`, closure under arbitrary indexed intersections `⨅ i, D i` and
   natural-transformation preimages `E.preimage η` with exact tangent-subspace formulas, and
   non-vacuity witnesses (`⊤` vs `⊥`).
2. **Principal-unit maximal-ideal orbit functor (`TauCeti.Deformation`)**: the orbit setoid
   `maximalOrbitSetoid A` on $\mathfrak{m}_A$ modulo multiplication by principal units
   $1 + \mathfrak{m}_A$ ($x \sim y \iff \exists m \in \mathfrak{m}_A,\; y = (1 + m)x$), the
   covariant functor `maximalOrbitFunctor k`, instances `IsPredeformationFunctor` ($(H_0)$),
   `HasSurjectivePullbackLifting` (hence $(H_1)$), and `SatisfiesH2` ($(H_2)$), the $1$-dimensional
   $k$-linear tangent isomorphism `maximalOrbitTangentLinearEquiv : TangentSpace
   (maximalOrbitFunctor k) ≃ₗ[k] k` (hence $(H_3)$ with `finrank = 1`), and the small-extension
   counterexample `not_satisfiesH4_maximalOrbitFunctor : ¬ SatisfiesH4 (maximalOrbitFunctor k)`
   along $k[t]/(t^3) \twoheadrightarrow k[t]/(t^2)$.

## Main declarations

- `TauCeti.Deformation.IsDeformationCondition`, `TauCeti.Deformation.IsStrongDeformationCondition`,
  `TauCeti.Deformation.instIsPredeformationFunctorSubfunctor`,
  `TauCeti.Deformation.instSatisfiesH1Subfunctor`, `TauCeti.Deformation.instSatisfiesH2Subfunctor`,
  `TauCeti.Deformation.instSatisfiesH3Subfunctor`, `TauCeti.Deformation.instSatisfiesH4Subfunctor`,
  `TauCeti.Deformation.instHasSurjectivePullbackLiftingSubfunctor`,
  `TauCeti.Deformation.instPreservesSurjectivePullbacksSubfunctor`,
  `TauCeti.Deformation.deformationTangentSubmodule`,
  `TauCeti.Deformation.subfunctorTangentLinearEquiv`,
  `TauCeti.Deformation.instIsDeformationConditionIInf`,
  `TauCeti.Deformation.deformationTangentSubmodule_iInf`,
  `TauCeti.Deformation.instIsDeformationConditionPreimage`,
  `TauCeti.Deformation.instIsStrongDeformationConditionPreimage`,
  `TauCeti.Deformation.deformationTangentSubmodule_preimage`,
  `TauCeti.Deformation.not_isStrongDeformationCondition_bot`,
  `TauCeti.Deformation.exists_strongDeformationCondition_and_not_strongDeformationCondition`
- `TauCeti.Deformation.maximalOrbitSetoid`, `TauCeti.Deformation.maximalOrbitFunctor`,
  `TauCeti.Deformation.instIsPredeformationFunctorMaximalOrbitFunctor`,
  `TauCeti.Deformation.instHasSurjectivePullbackLiftingMaximalOrbitFunctor`,
  `TauCeti.Deformation.instSatisfiesH2MaximalOrbitFunctor`,
  `TauCeti.Deformation.maximalOrbitTangentLinearEquiv`,
  `TauCeti.Deformation.instSatisfiesH3MaximalOrbitFunctor`,
  `TauCeti.Deformation.finrank_tangentSpace_maximalOrbitFunctor`,
  `TauCeti.Deformation.not_satisfiesH4_maximalOrbitFunctor`
-/

public section

open CategoryTheory Limits IsLocalRing DualNumber TrivSqZeroExt Polynomial

namespace TauCeti.Deformation

/-! ### Subfunctor deformation conditions and tangent subspaces -/

section SubfunctorConditions

universe u v w

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- A subfunctor $D \subseteq F$ is a *deformation condition* (`IsDeformationCondition D`) if
$D(k)$ is nonempty and $D$ is closed under lifts along small extensions: whenever $g : A''
\twoheadrightarrow A$ is a small extension and $w \in F(A' \times_A A'')$ has projections in
$D(A')$ and $D(A'')$, one has $w \in D(A' \times_A A'')$. -/
class IsDeformationCondition {F : ArtinLocalAlg Λ k ⥤ Type w} (D : Subfunctor F) : Prop where
  /-- Nonemptiness of $D(k)$. -/
  nonempty_residue : (D.obj (ArtinLocalAlg.residue Λ k)).Nonempty
  /-- Pullback descent along small extensions. -/
  mem_pullback_of_isSmallExtension :
    ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
      (hg : ArtinLocalAlg.IsSmallExtension g)
      (w : F.obj (ArtinLocalAlg.pullback f g hg.surjective)),
      F.map (ArtinLocalAlg.pullbackFst f g hg.surjective) w ∈ D.obj A' →
      F.map (ArtinLocalAlg.pullbackSnd f g hg.surjective) w ∈ D.obj A'' →
      w ∈ D.obj (ArtinLocalAlg.pullback f g hg.surjective)

/-- Explicit characterization of `IsDeformationCondition`. -/
@[simp, grind =]
theorem isDeformationCondition_iff {F : ArtinLocalAlg Λ k ⥤ Type w} (D : Subfunctor F) :
    IsDeformationCondition D ↔
      (D.obj (ArtinLocalAlg.residue Λ k)).Nonempty ∧
      ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
        (hg : ArtinLocalAlg.IsSmallExtension g)
        (w : F.obj (ArtinLocalAlg.pullback f g hg.surjective)),
        F.map (ArtinLocalAlg.pullbackFst f g hg.surjective) w ∈ D.obj A' →
        F.map (ArtinLocalAlg.pullbackSnd f g hg.surjective) w ∈ D.obj A'' →
        w ∈ D.obj (ArtinLocalAlg.pullback f g hg.surjective) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Strong deformation condition (`IsStrongDeformationCondition D`): $D(k)$ is nonempty and $D$ is
closed under pullback descent along arbitrary surjective morphisms in $\mathcal{C}_\Lambda$. -/
class IsStrongDeformationCondition {F : ArtinLocalAlg Λ k ⥤ Type w} (D : Subfunctor F) : Prop where
  /-- Nonemptiness of $D(k)$. -/
  nonempty_residue : (D.obj (ArtinLocalAlg.residue Λ k)).Nonempty
  /-- Pullback descent along arbitrary surjective morphisms. -/
  mem_pullback_of_surjective :
    ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
      (hg : Function.Surjective g.hom.left.hom)
      (w : F.obj (ArtinLocalAlg.pullback f g hg)),
      F.map (ArtinLocalAlg.pullbackFst f g hg) w ∈ D.obj A' →
      F.map (ArtinLocalAlg.pullbackSnd f g hg) w ∈ D.obj A'' →
      w ∈ D.obj (ArtinLocalAlg.pullback f g hg)

/-- Explicit characterization of `IsStrongDeformationCondition`. -/
@[simp, grind =]
theorem isStrongDeformationCondition_iff {F : ArtinLocalAlg Λ k ⥤ Type w} (D : Subfunctor F) :
    IsStrongDeformationCondition D ↔
      (D.obj (ArtinLocalAlg.residue Λ k)).Nonempty ∧
      ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
        (hg : Function.Surjective g.hom.left.hom)
        (w : F.obj (ArtinLocalAlg.pullback f g hg)),
        F.map (ArtinLocalAlg.pullbackFst f g hg) w ∈ D.obj A' →
        F.map (ArtinLocalAlg.pullbackSnd f g hg) w ∈ D.obj A'' →
        w ∈ D.obj (ArtinLocalAlg.pullback f g hg) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every `IsStrongDeformationCondition` is an `IsDeformationCondition`. -/
instance instIsDeformationConditionOfStrong {F : ArtinLocalAlg Λ k ⥤ Type w} (D : Subfunctor F)
    [IsStrongDeformationCondition D] : IsDeformationCondition D where
  nonempty_residue := IsStrongDeformationCondition.nonempty_residue
  mem_pullback_of_isSmallExtension f g hg w h1 h2 :=
    IsStrongDeformationCondition.mem_pullback_of_surjective f g hg.surjective w h1 h2

/-- Positive witness: the top subfunctor `⊤ : Subfunctor F` of any predeformation functor is a
strong deformation condition (and hence a deformation condition). -/
instance instIsStrongDeformationConditionTop {F : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] : IsStrongDeformationCondition (⊤ : Subfunctor F) where
  nonempty_residue := ⟨residuePoint F, trivial⟩
  mem_pullback_of_surjective _ _ _ _ _ _ := trivial

/-- Negative witness: the bottom subfunctor `⊥ : Subfunctor F` is never a deformation condition
(including on nontrivial predeformation functors such as `maximalIdealFunctor`). -/
theorem not_isDeformationCondition_bot (F : ArtinLocalAlg Λ k ⥤ Type w) :
    ¬ IsDeformationCondition (⊥ : Subfunctor F) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty_residue

/-- Negative witness: the bottom subfunctor `⊥ : Subfunctor F` is never a strong deformation
condition (including on nontrivial predeformation functors such as `maximalIdealFunctor`). -/
theorem not_isStrongDeformationCondition_bot (F : ArtinLocalAlg Λ k ⥤ Type w) :
    ¬ IsStrongDeformationCondition (⊥ : Subfunctor F) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty_residue

/-- Concrete nontrivial witness: on `maximalIdealFunctor` (whose value at $k[\varepsilon]$ has
cardinality $|k| \ge 2$), `⊤` is a deformation condition whereas `⊥` is not a deformation
condition. -/
theorem exists_deformationCondition_and_not_deformationCondition :
    Nontrivial ((maximalIdealFunctor (Λ := Λ) (k := k)).obj (ArtinLocalAlg.dualNumbers Λ k)) ∧
    (∃ D : Subfunctor (maximalIdealFunctor (Λ := Λ) (k := k)), IsDeformationCondition D) ∧
    (∃ D : Subfunctor (maximalIdealFunctor (Λ := Λ) (k := k)), ¬ IsDeformationCondition D) := by
  refine ⟨?_, ⟨⊤, inferInstance⟩, ⟨⊥, not_isDeformationCondition_bot _⟩⟩
  let x1 : IsLocalRing.maximalIdeal (ArtinLocalAlg.dualNumbers Λ k).obj.left :=
    ⟨(ε : k[ε]), ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mpr (fst_inr k (1 : k))⟩
  exact ⟨⟨x1, (0 : IsLocalRing.maximalIdeal (ArtinLocalAlg.dualNumbers Λ k).obj.left),
    fun h ↦ DualNumber.eps_ne_zero (R := k) (congrArg Subtype.val h)⟩⟩

/-- Concrete nontrivial witness for `IsStrongDeformationCondition`: on `maximalIdealSeqFunctor`
(whose value at $k[\varepsilon]$ is nontrivial), `⊤` is a strong deformation condition, whereas the
subfunctor $A \mapsto \{s : \mathbb{N} \to \mathfrak{m}_A \mid s(0) = 0 \lor s(1) = 0\}$ is
nonempty at $k$ and nontrivial at $k[\varepsilon]$, yet fails `IsStrongDeformationCondition` along
the surjective augmentation $k[\varepsilon] \twoheadrightarrow k$. -/
theorem exists_strongDeformationCondition_and_not_strongDeformationCondition :
    Nontrivial ((maximalIdealSeqFunctor (Λ := Λ) (k := k)).obj (ArtinLocalAlg.dualNumbers Λ k)) ∧
    (∃ D : Subfunctor (maximalIdealSeqFunctor (Λ := Λ) (k := k)),
      IsStrongDeformationCondition D) ∧
    (∃ D : Subfunctor (maximalIdealSeqFunctor (Λ := Λ) (k := k)),
      (D.obj (ArtinLocalAlg.residue Λ k)).Nonempty ∧
      Nontrivial (D.obj (ArtinLocalAlg.dualNumbers Λ k)) ∧
      ¬ IsStrongDeformationCondition D) := by
  let D : Subfunctor (maximalIdealSeqFunctor (Λ := Λ) (k := k)) :=
    { obj := fun A ↦ { s : ℕ → IsLocalRing.maximalIdeal A.obj.left | (s 0).1 = 0 ∨ (s 1).1 = 0 }
      map := fun f s hs ↦ hs.imp
        (fun h ↦ by
          change f.hom.left.hom (s 0).1 = 0
          rw [h, map_zero])
        (fun h ↦ by
          change f.hom.left.hom (s 1).1 = 0
          rw [h, map_zero]) }
  let Dual := ArtinLocalAlg.dualNumbers Λ k
  let e : IsLocalRing.maximalIdeal Dual.obj.left :=
    ⟨(ε : k[ε]), ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mpr (fst_inr k (1 : k))⟩
  let s0 : ℕ → IsLocalRing.maximalIdeal Dual.obj.left := fun _ ↦ 0
  let s1 : ℕ → IsLocalRing.maximalIdeal Dual.obj.left := fun i ↦ if i = 0 then e else 0
  have hs01 : s1 ≠ s0 := fun h ↦
    DualNumber.eps_ne_zero (R := k) (congrArg Subtype.val (congrFun h 0))
  refine ⟨⟨⟨s1, s0, hs01⟩⟩, ⟨⊤, inferInstance⟩, ⟨D, ⟨fun _ ↦ 0, Or.inl rfl⟩,
    ⟨⟨⟨s1, Or.inr rfl⟩, ⟨s0, Or.inl rfl⟩, fun h ↦ hs01 (congrArg Subtype.val h)⟩⟩, ?_⟩⟩
  intro hStrong
  let π := ArtinLocalAlg.toResidue Dual
  have hπ : Function.Surjective π.hom.left.hom := ArtinLocalAlg.toResidue_surjective Dual
  have hε0 : π.hom.left.hom e.1 = π.hom.left.hom (0 : Dual.obj.left) := by
    rw [ArtinLocalAlg.toResidue_hom_left_hom_apply, ArtinLocalAlg.toResidue_hom_left_hom_apply,
      ArtinLocalAlg.augmentation_eq_zero_iff.mpr e.2, map_zero]
  let z1 : (ArtinLocalAlg.pullback π π hπ).obj.left := ⟨(e.1, 0), hε0⟩
  let z2 : (ArtinLocalAlg.pullback π π hπ).obj.left := ⟨(0, e.1), hε0.symm⟩
  have hz1 : z1 ∈ IsLocalRing.maximalIdeal (ArtinLocalAlg.pullback π π hπ).obj.left :=
    (ArtinLocalAlg.mem_maximalIdeal_pullback_iff hπ).mpr e.2
  have hz2 : z2 ∈ IsLocalRing.maximalIdeal (ArtinLocalAlg.pullback π π hπ).obj.left :=
    (ArtinLocalAlg.mem_maximalIdeal_pullback_iff hπ).mpr (Ideal.zero_mem _)
  let w : (maximalIdealSeqFunctor (Λ := Λ) (k := k)).obj (ArtinLocalAlg.pullback π π hπ) :=
    fun i ↦ if i = 0 then ⟨z1, hz1⟩ else if i = 1 then ⟨z2, hz2⟩ else 0
  have hw1 : (maximalIdealSeqFunctor (Λ := Λ) (k := k)).map (ArtinLocalAlg.pullbackFst π π hπ) w ∈
      D.obj Dual := Or.inr <| by
    change (ArtinLocalAlg.pullbackFst π π hπ).hom.left.hom z2 = 0
    exact ArtinLocalAlg.pullbackFst_hom_left_hom_apply π π hπ z2
  have hw2 : (maximalIdealSeqFunctor (Λ := Λ) (k := k)).map (ArtinLocalAlg.pullbackSnd π π hπ) w ∈
      D.obj Dual := Or.inl <| by
    change (ArtinLocalAlg.pullbackSnd π π hπ).hom.left.hom z1 = 0
    exact ArtinLocalAlg.pullbackSnd_hom_left_hom_apply π π hπ z1
  rcases hStrong.mem_pullback_of_surjective π π hπ w hw1 hw2 with h0 | h1
  · exact DualNumber.eps_ne_zero (R := k) (congrArg Prod.fst (congrArg Subtype.val h0))
  · exact DualNumber.eps_ne_zero (R := k) (congrArg Prod.snd (congrArg Subtype.val h1))

/-- When $F$ satisfies $(H_0)$, `residuePoint F` automatically lies in $D(k)$ for any deformation
condition $D \subseteq F$. -/
theorem residuePoint_mem_of_isDeformationCondition {F : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] (D : Subfunctor F) [IsDeformationCondition D] :
    residuePoint F ∈ D.obj (ArtinLocalAlg.residue Λ k) := by
  obtain ⟨x, hx⟩ := IsDeformationCondition.nonempty_residue (D := D)
  rwa [eq_residuePoint x] at hx

/-- Inheritance of $(H_0)$ (`IsPredeformationFunctor`) by `D.toFunctor`. -/
instance instIsPredeformationFunctorSubfunctor {F : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] (D : Subfunctor F) [IsDeformationCondition D] :
    IsPredeformationFunctor D.toFunctor where
  nonempty_residue := ⟨⟨residuePoint F, residuePoint_mem_of_isDeformationCondition D⟩⟩
  subsingleton_residue := ⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ Subtype.ext (Subsingleton.elim x y)⟩

private theorem injective_pullbackComparison_subfunctor {F : ArtinLocalAlg Λ k ⥤ Type w}
    (D : Subfunctor F) {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom)
    (hinj : Function.Injective (pullbackComparison F f g hg)) :
    Function.Injective (pullbackComparison D.toFunctor f g hg) :=
  fun _ _ h ↦ Subtype.ext <| hinj <| FiberProductSet.ext
    (congrArg Subtype.val (congrArg (fun p ↦ p.1.1) h))
    (congrArg Subtype.val (congrArg (fun p ↦ p.1.2) h))

private theorem surjective_pullbackComparison_subfunctor {F : ArtinLocalAlg Λ k ⥤ Type w}
    (D : Subfunctor F) {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom)
    (hsurj : Function.Surjective (pullbackComparison F f g hg))
    (hdesc : ∀ w : F.obj (ArtinLocalAlg.pullback f g hg),
      F.map (ArtinLocalAlg.pullbackFst f g hg) w ∈ D.obj A' →
      F.map (ArtinLocalAlg.pullbackSnd f g hg) w ∈ D.obj A'' →
      w ∈ D.obj (ArtinLocalAlg.pullback f g hg)) :
    Function.Surjective (pullbackComparison D.toFunctor f g hg) := by
  rintro ⟨⟨⟨u', hu'⟩, ⟨u'', hu''⟩⟩, huv⟩
  obtain ⟨w, hw⟩ := hsurj ⟨(u', u''), congrArg Subtype.val huv⟩
  have hw1 : F.map (ArtinLocalAlg.pullbackFst f g hg) w = u' := congrArg (fun p ↦ p.1.1) hw
  have hw2 : F.map (ArtinLocalAlg.pullbackSnd f g hg) w = u'' := congrArg (fun p ↦ p.1.2) hw
  exact ⟨⟨w, hdesc w (hw1.symm ▸ hu') (hw2.symm ▸ hu'')⟩,
    FiberProductSet.ext (Subtype.ext hw1) (Subtype.ext hw2)⟩

/-- Inheritance of $(H_1)$ (`SatisfiesH1`) by `D.toFunctor`. -/
instance instSatisfiesH1Subfunctor {F : ArtinLocalAlg Λ k ⥤ Type w}
    [SatisfiesH1 F] (D : Subfunctor F) [IsDeformationCondition D] :
    SatisfiesH1 D.toFunctor where
  surjective_pullbackComparison f g hg := by
    exact surjective_pullbackComparison_subfunctor D f g hg.surjective
      (SatisfiesH1.surjective_pullbackComparison (F := F) f g hg)
      (IsDeformationCondition.mem_pullback_of_isSmallExtension f g hg)

/-- Inheritance of $(H_2)$ (`SatisfiesH2`) by `D.toFunctor`. -/
instance instSatisfiesH2Subfunctor {F : ArtinLocalAlg Λ k ⥤ Type w}
    [SatisfiesH2 F] (D : Subfunctor F) [IsDeformationCondition D] :
    SatisfiesH2 D.toFunctor where
  bijective_dualNumbers A' := by
    have hbij := SatisfiesH2.bijective_dualNumbers (F := F) A'
    exact ⟨injective_pullbackComparison_subfunctor D _ _ _ hbij.1,
      surjective_pullbackComparison_subfunctor D _ _ _ hbij.2
        (IsDeformationCondition.mem_pullback_of_isSmallExtension
          (ArtinLocalAlg.toResidue A') (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
          ArtinLocalAlg.isSmallExtension_toResidue_dualNumbers)⟩

/-- Inheritance of $(H_4)$ (`SatisfiesH4`) by `D.toFunctor`. -/
instance instSatisfiesH4Subfunctor {F : ArtinLocalAlg Λ k ⥤ Type w}
    [SatisfiesH4 F] (D : Subfunctor F) [IsDeformationCondition D] :
    SatisfiesH4 D.toFunctor where
  bijective_self_smallExtension f hf := by
    have hbij := SatisfiesH4.bijective_self_smallExtension (F := F) f hf
    exact ⟨injective_pullbackComparison_subfunctor D f f hf.surjective hbij.1,
      surjective_pullbackComparison_subfunctor D f f hf.surjective hbij.2
        (IsDeformationCondition.mem_pullback_of_isSmallExtension f f hf)⟩

/-- Inheritance of `HasSurjectivePullbackLifting` under `IsStrongDeformationCondition`. -/
instance instHasSurjectivePullbackLiftingSubfunctor {F : ArtinLocalAlg Λ k ⥤ Type w}
    [HasSurjectivePullbackLifting F] (D : Subfunctor F) [IsStrongDeformationCondition D] :
    HasSurjectivePullbackLifting D.toFunctor where
  surjective_pullbackComparison f g hg := by
    exact surjective_pullbackComparison_subfunctor D f g hg
      (HasSurjectivePullbackLifting.surjective_pullbackComparison (F := F) f g hg)
      (IsStrongDeformationCondition.mem_pullback_of_surjective f g hg)

/-- Inheritance of `PreservesSurjectivePullbacks` under `IsStrongDeformationCondition`. -/
instance instPreservesSurjectivePullbacksSubfunctor {F : ArtinLocalAlg Λ k ⥤ Type w}
    [PreservesSurjectivePullbacks F] (D : Subfunctor F) [IsStrongDeformationCondition D] :
    PreservesSurjectivePullbacks D.toFunctor where
  bijective_pullbackComparison f g hg := by
    have hbij := PreservesSurjectivePullbacks.bijective_pullbackComparison (F := F) f g hg
    exact ⟨injective_pullbackComparison_subfunctor D f g hg hbij.1,
      surjective_pullbackComparison_subfunctor D f g hg hbij.2
        (IsStrongDeformationCondition.mem_pullback_of_surjective f g hg)⟩

/-- The $k$-linear tangent subspace $D(k[\varepsilon]) \subseteq t_F$ cut out by a deformation
condition $D \subseteq F$ when $F$ satisfies $(H_0)$ and $(H_2)$. -/
@[expose] noncomputable def deformationTangentSubmodule {F : ArtinLocalAlg Λ k ⥤ Type w}
    (D : Subfunctor F) [IsPredeformationFunctor F] [SatisfiesH2 F] [IsDeformationCondition D] :
    Submodule k (TangentSpace F) where
  carrier := { v : TangentSpace F | v.val ∈ D.obj (ArtinLocalAlg.dualNumbers Λ k) }
  zero_mem' := D.map (ArtinLocalAlg.fromResidueDualNumbers Λ k)
    (residuePoint_mem_of_isDeformationCondition D)
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    let w := (dualNumbersPairEquiv F (ArtinLocalAlg.dualNumbers Λ k)).symm
      (v₁.val, v₂.val)
    have hw1 : F.map (ArtinLocalAlg.pullbackFst _ _ _) w = v₁.val :=
      map_pullbackFst_dualNumbersPairEquiv_symm F _ _
    have hw2 : F.map (ArtinLocalAlg.pullbackSnd _ _ _) w = v₂.val :=
      map_pullbackSnd_dualNumbersPairEquiv_symm F _ _
    have hwD : w ∈ D.obj (ArtinLocalAlg.dualNumbersPullback Λ k) :=
      IsDeformationCondition.mem_pullback_of_isSmallExtension
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
        ArtinLocalAlg.isSmallExtension_toResidue_dualNumbers w (hw1.symm ▸ hv₁) (hw2.symm ▸ hv₂)
    exact D.map (ArtinLocalAlg.addDualNumbers Λ k) hwD
  smul_mem' c {v} hv := D.map (ArtinLocalAlg.scaleDualNumbers Λ c) hv

/-- Membership in `deformationTangentSubmodule D` via $D(k[\varepsilon])$. -/
@[simp, grind =] theorem mem_deformationTangentSubmodule_iff {F : ArtinLocalAlg Λ k ⥤ Type w}
    (D : Subfunctor F) [IsPredeformationFunctor F] [SatisfiesH2 F] [IsDeformationCondition D]
    {v : TangentSpace F} :
    v ∈ deformationTangentSubmodule D ↔
      v.val ∈ D.obj (ArtinLocalAlg.dualNumbers Λ k) := Iff.rfl

/-- The $k$-linear differential $d\iota : t_D \longrightarrow t_F$ of `D.ι` is injective. -/
theorem tangentLinearMap_subfunctor_ι_injective {F : ArtinLocalAlg Λ k ⥤ Type w}
    (D : Subfunctor F) [IsPredeformationFunctor F] [SatisfiesH2 F] [IsDeformationCondition D] :
    Function.Injective (tangentLinearMap D.ι) :=
  fun _ _ h ↦ TangentSpace.ext (Subtype.ext (congrArg TangentSpace.val h))

/-- The range of $d\iota : t_D \longrightarrow t_F$ equals `deformationTangentSubmodule D`. -/
@[simp] theorem range_tangentLinearMap_subfunctor_ι {F : ArtinLocalAlg Λ k ⥤ Type w}
    (D : Subfunctor F) [IsPredeformationFunctor F] [SatisfiesH2 F] [IsDeformationCondition D] :
    LinearMap.range (tangentLinearMap D.ι) = deformationTangentSubmodule D := by
  ext v
  simp only [LinearMap.mem_range, mem_deformationTangentSubmodule_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hv ↦ ⟨⟨⟨v.val, hv⟩⟩, ?_⟩⟩
  · rw [← hu]; exact u.val.2
  · ext; rfl

/-- Canonical $k$-linear isomorphism $t_D \simeq_k D(k[\varepsilon])$ between the intrinsic tangent
space of `D.toFunctor` and `deformationTangentSubmodule D`. -/
@[expose] noncomputable def subfunctorTangentLinearEquiv {F : ArtinLocalAlg Λ k ⥤ Type w}
    (D : Subfunctor F) [IsPredeformationFunctor F] [SatisfiesH2 F] [IsDeformationCondition D] :
    TangentSpace D.toFunctor ≃ₗ[k] deformationTangentSubmodule D :=
  (LinearEquiv.ofInjective (tangentLinearMap D.ι)
    (tangentLinearMap_subfunctor_ι_injective D)).trans
    (LinearEquiv.ofEq _ _ (range_tangentLinearMap_subfunctor_ι D))

/-- Forward evaluation of `subfunctorTangentLinearEquiv D` coerced to `TangentSpace F`. -/
@[simp, grind =] theorem subfunctorTangentLinearEquiv_apply_coe {F : ArtinLocalAlg Λ k ⥤ Type w}
    (D : Subfunctor F) [IsPredeformationFunctor F] [SatisfiesH2 F] [IsDeformationCondition D]
    (v : TangentSpace D.toFunctor) :
    (subfunctorTangentLinearEquiv D v : TangentSpace F) = tangentLinearMap D.ι v := rfl

/-- Underlying dual-number element of `(subfunctorTangentLinearEquiv D).symm w`. -/
@[simp, grind =]
theorem subfunctorTangentLinearEquiv_symm_apply_toDualNumbers {F : ArtinLocalAlg Λ k ⥤ Type w}
    (D : Subfunctor F) [IsPredeformationFunctor F] [SatisfiesH2 F] [IsDeformationCondition D]
    (w : deformationTangentSubmodule D) :
    ((subfunctorTangentLinearEquiv D).symm w).val = ⟨w.1.val, w.2⟩ := by
  apply Subtype.ext
  exact congrArg (fun x : deformationTangentSubmodule D ↦ x.1.val)
    ((subfunctorTangentLinearEquiv D).apply_symm_apply w)

/-- Inheritance of $(H_3)$ (`SatisfiesH3`) by `D.toFunctor` whenever $F$ satisfies $(H_0)$,
$(H_2)$, and $(H_3)$. -/
instance instSatisfiesH3Subfunctor {F : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F] [SatisfiesH3 F]
    (D : Subfunctor F) [IsDeformationCondition D] :
    SatisfiesH3 D.toFunctor where
  finite_tangentSpace :=
    have : Module.Finite k (deformationTangentSubmodule D) := inferInstance
    Module.Finite.equiv (subfunctorTangentLinearEquiv D).symm

/-- Closure of `IsDeformationCondition` under arbitrary indexed intersections `⨅ i, D i` when $F$
satisfies $(H_0)$. -/
instance instIsDeformationConditionIInf {F : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] {ι : Sort*} (D : ι → Subfunctor F)
    [∀ i, IsDeformationCondition (D i)] : IsDeformationCondition (⨅ i, D i) where
  nonempty_residue :=
    ⟨residuePoint F, by
      rw [Subfunctor.iInf_obj, Set.mem_iInter]
      exact fun i ↦ residuePoint_mem_of_isDeformationCondition (D i)⟩
  mem_pullback_of_isSmallExtension f g hg w h1 h2 := by
    rw [Subfunctor.iInf_obj, Set.mem_iInter] at h1 h2 ⊢
    exact fun i ↦ IsDeformationCondition.mem_pullback_of_isSmallExtension f g hg w (h1 i) (h2 i)

/-- Closure of `IsStrongDeformationCondition` under arbitrary indexed intersections `⨅ i, D i` when
$F$ satisfies $(H_0)$. -/
instance instIsStrongDeformationConditionIInf {F : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] {ι : Sort*} (D : ι → Subfunctor F)
    [∀ i, IsStrongDeformationCondition (D i)] : IsStrongDeformationCondition (⨅ i, D i) where
  nonempty_residue :=
    ⟨residuePoint F, by
      rw [Subfunctor.iInf_obj, Set.mem_iInter]
      exact fun i ↦ residuePoint_mem_of_isDeformationCondition (D i)⟩
  mem_pullback_of_surjective f g hg w h1 h2 := by
    rw [Subfunctor.iInf_obj, Set.mem_iInter] at h1 h2 ⊢
    exact fun i ↦ IsStrongDeformationCondition.mem_pullback_of_surjective f g hg w (h1 i) (h2 i)

/-- The tangent subspace of `⨅ i, D i` equals `⨅ i, deformationTangentSubmodule (D i)`. -/
@[simp] theorem deformationTangentSubmodule_iInf {F : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F] {ι : Sort*} (D : ι → Subfunctor F)
    [∀ i, IsDeformationCondition (D i)] :
    deformationTangentSubmodule (⨅ i, D i) = ⨅ i, deformationTangentSubmodule (D i) := by
  ext v; simp [Submodule.mem_iInf]

/-- Closure of `IsDeformationCondition` under contravariant pullback `E.preimage η` when $F$ and $G$
satisfy $(H_0)$. -/
instance instIsDeformationConditionPreimage {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [IsPredeformationFunctor G] (E : Subfunctor G) (η : F ⟶ G)
    [IsDeformationCondition E] :
    IsDeformationCondition (E.preimage η) where
  nonempty_residue :=
    ⟨residuePoint F, by
      change η.app _ (residuePoint F) ∈ E.obj _
      rw [eq_residuePoint (η.app _ (residuePoint F))]
      exact residuePoint_mem_of_isDeformationCondition E⟩
  mem_pullback_of_isSmallExtension f g hg w h1 h2 := by
    simp only [Subfunctor.preimage_obj, Set.mem_preimage] at h1 h2 ⊢
    rw [NatTrans.naturality_apply] at h1 h2
    exact IsDeformationCondition.mem_pullback_of_isSmallExtension f g hg (η.app _ w) h1 h2

/-- Closure of `IsStrongDeformationCondition` under contravariant pullback `E.preimage η` when $F$
and $G$ satisfy $(H_0)$. -/
instance instIsStrongDeformationConditionPreimage {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [IsPredeformationFunctor G] (E : Subfunctor G) (η : F ⟶ G)
    [IsStrongDeformationCondition E] :
    IsStrongDeformationCondition (E.preimage η) where
  nonempty_residue :=
    ⟨residuePoint F, by
      change η.app _ (residuePoint F) ∈ E.obj _
      rw [eq_residuePoint (η.app _ (residuePoint F))]
      exact residuePoint_mem_of_isDeformationCondition E⟩
  mem_pullback_of_surjective f g hg w h1 h2 := by
    simp only [Subfunctor.preimage_obj, Set.mem_preimage] at h1 h2 ⊢
    rw [NatTrans.naturality_apply] at h1 h2
    exact IsStrongDeformationCondition.mem_pullback_of_surjective f g hg (η.app _ w) h1 h2

/-- The tangent subspace of `E.preimage η` equals the preimage of `deformationTangentSubmodule E`
under `tangentLinearMap η`. -/
@[simp] theorem deformationTangentSubmodule_preimage {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F] [IsPredeformationFunctor G] [SatisfiesH2 G]
    (E : Subfunctor G) (η : F ⟶ G) [IsDeformationCondition E] :
    deformationTangentSubmodule (E.preimage η) =
      (deformationTangentSubmodule E).comap (tangentLinearMap η) := by
  ext; rfl

end SubfunctorConditions

/-! ### Principal-unit orbit functor separating $(H_1) + (H_2) + (H_3)$ from $(H_4)$ -/

section OrbitSetoid

/-- Equivalence relation on $\mathfrak{m}_A$ given by multiplication by principal units
$1 + \mathfrak{m}_A$: $x \sim y \iff \exists m \in \mathfrak{m}_A,\; y = (1 + m) x$. -/
@[expose] def maximalOrbitSetoid {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    (A : ArtinLocalAlg Λ k) : Setoid (IsLocalRing.maximalIdeal A.obj.left) where
  r x y := ∃ m : IsLocalRing.maximalIdeal A.obj.left, y.1 = (1 + m.1) * x.1
  iseqv :=
    { refl := fun x ↦ ⟨0, by simp⟩
      symm := fun {x y} ⟨m, hm⟩ ↦ by
        obtain ⟨u, hu⟩ : IsUnit (1 + m.1) := by
          rw [ArtinLocalAlg.isUnit_iff_augmentation_ne_zero, map_add, map_one,
            ArtinLocalAlg.augmentation_eq_zero_iff.mpr m.2, add_zero]
          exact one_ne_zero
        have hinv : (↑u⁻¹ : A.obj.left) - 1 = -(↑u⁻¹ * m.1) := by
          have h1 : (↑u⁻¹ : A.obj.left) * (1 + m.1) = 1 := hu ▸ u.inv_mul
          linear_combination h1
        refine ⟨⟨(↑u⁻¹ : A.obj.left) - 1,
          hinv ▸ neg_mem (Ideal.mul_mem_left _ _ m.2)⟩, ?_⟩
        rw [add_sub_cancel, hm, ← hu, ← mul_assoc, u.inv_mul, one_mul]
      trans := fun {_ _ _} ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨⟨m₁.1 + m₂.1 + m₂.1 * m₁.1,
        Ideal.add_mem _ (Ideal.add_mem _ m₁.2 m₂.2) (Ideal.mul_mem_left _ _ m₁.2)⟩,
        by rw [hm₂, hm₁]; ring⟩ }

/-- Explicit characterization of the principal-unit orbit relation on `maximalOrbitSetoid A`. -/
@[simp, grind =]
theorem maximalOrbitSetoid_rel_iff {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {A : ArtinLocalAlg Λ k} {x y : IsLocalRing.maximalIdeal A.obj.left} :
    (maximalOrbitSetoid A).r x y ↔
      ∃ m : IsLocalRing.maximalIdeal A.obj.left, y.1 = (1 + m.1) * x.1 := Iff.rfl

end OrbitSetoid

section MaximalOrbitFunctor

universe u

variable {k : Type u} [Field k]

variable (k) in
/-- The covariant orbit functor $F_{\mathrm{orb}} : \mathcal{C}_k \longrightarrow \mathsf{Set}$
sending $A$ to $\mathfrak{m}_A / (1 + \mathfrak{m}_A)$ and $f : A \to B$ to $[x] \mapsto [f(x)]$.
-/
@[expose] def maximalOrbitFunctor : ArtinLocalAlg k k ⥤ Type u where
  obj A := Quotient (maximalOrbitSetoid A)
  map {A B} f := TypeCat.ofHom <|
    Quotient.map (maximalIdealFunctor.map f) fun x y ⟨m, hm⟩ ↦
      ⟨maximalIdealFunctor.map f m, by
        change f.hom.left.hom y.1 = (1 + f.hom.left.hom m.1) * f.hom.left.hom x.1
        rw [hm, map_mul, map_add, map_one]⟩
  map_id _ := by ext q; exact Quotient.inductionOn q fun _ ↦ rfl
  map_comp _ _ := by ext q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- Functorial action of `maximalOrbitFunctor k` on orbit equivalence classes. -/
@[simp, grind =] theorem maximalOrbitFunctor_map_mk {A B : ArtinLocalAlg k k} (f : A ⟶ B)
    (x : IsLocalRing.maximalIdeal A.obj.left) :
    (maximalOrbitFunctor k).map f (Quotient.mk (maximalOrbitSetoid A) x) =
      Quotient.mk (maximalOrbitSetoid B) (maximalIdealFunctor.map f x) := rfl

/-- `maximalOrbitFunctor k` satisfies Condition $(H_0)$ since $\mathfrak{m}_k = \{0\}$. -/
instance instIsPredeformationFunctorMaximalOrbitFunctor :
    IsPredeformationFunctor (maximalOrbitFunctor k) where
  nonempty_residue := ⟨Quotient.mk (maximalOrbitSetoid (ArtinLocalAlg.residue k k)) 0⟩
  subsingleton_residue :=
    ⟨Quotient.ind₂ fun x y ↦ congrArg (Quotient.mk _)
      (@Subsingleton.elim _ instIsPredeformationFunctorMaximalIdealFunctor.2 x y)⟩

/-- `maximalOrbitFunctor k` satisfies `HasSurjectivePullbackLifting`, and hence Condition $(H_1)$.
-/
instance instHasSurjectivePullbackLiftingMaximalOrbitFunctor :
    HasSurjectivePullbackLifting (maximalOrbitFunctor k) where
  surjective_pullbackComparison {A' A'' A} f g hg := by
    rintro ⟨⟨q', q''⟩, hq⟩
    obtain ⟨x', rfl⟩ := Quotient.exists_rep q'
    obtain ⟨x'', rfl⟩ := Quotient.exists_rep q''
    have hrel : (maximalOrbitSetoid A).r (maximalIdealFunctor.map f x')
        (maximalIdealFunctor.map g x'') := Quotient.exact hq
    obtain ⟨m, hm⟩ := (maximalOrbitSetoid A).symm hrel
    obtain ⟨a'', ha''⟩ := hg m.1
    let m''_val : A''.obj.left := a'' - algebraMap k A''.obj.left (A''.augmentation a'')
    have hm''_mem : m''_val ∈ IsLocalRing.maximalIdeal A''.obj.left :=
      sub_algebraMap_augmentation_mem_maximalIdeal A'' a''
    have hgm'' : g.hom.left.hom m''_val = m.1 := by
      have haug0 : A''.augmentation a'' = 0 := by
        rw [← ArtinLocalAlg.augmentation_hom_apply g a'', ha'',
          ArtinLocalAlg.augmentation_eq_zero_iff.mpr m.2]
      change g.hom.left.hom (a'' - algebraMap k A''.obj.left (A''.augmentation a'')) = m.1
      rw [haug0, map_zero, sub_zero, ha'']
    let y'' : IsLocalRing.maximalIdeal A''.obj.left :=
      ⟨(1 + m''_val) * x''.1, Ideal.mul_mem_left _ _ x''.2⟩
    have hfg : f.hom.left.hom x'.1 = g.hom.left.hom y''.1 := by
      change f.hom.left.hom x'.1 = g.hom.left.hom ((1 + m''_val) * x''.1)
      rw [map_mul, map_add, map_one, hgm'']
      exact hm
    let z : (ArtinLocalAlg.pullback f g hg).obj.left := ⟨(x'.1, y''.1), hfg⟩
    have hz_mem : z ∈ IsLocalRing.maximalIdeal (ArtinLocalAlg.pullback f g hg).obj.left :=
      (ArtinLocalAlg.mem_maximalIdeal_pullback_iff hg).mpr x'.2
    refine ⟨Quotient.mk (maximalOrbitSetoid _) ⟨z, hz_mem⟩, FiberProductSet.ext ?_ ?_⟩
    · exact congrArg (Quotient.mk _)
        (Subtype.ext (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg z))
    · have hsnd_eq : maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd f g hg) ⟨z, hz_mem⟩ = y'' :=
        Subtype.ext (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg z)
      change Quotient.mk (maximalOrbitSetoid A'')
          (maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd f g hg) ⟨z, hz_mem⟩) =
        Quotient.mk (maximalOrbitSetoid A'') x''
      rw [hsnd_eq]
      exact (@Quotient.sound _ (maximalOrbitSetoid A'') x'' y'' ⟨⟨m''_val, hm''_mem⟩, rfl⟩).symm

/-- On $k[\varepsilon]$, two elements of $\mathfrak{m}_{k[\varepsilon]}$ lie in the same
$(1 + \mathfrak{m}_{k[\varepsilon]})$-orbit if and only if they are equal (because $\varepsilon^2
= 0$). -/
theorem maximalOrbitSetoid_dualNumbers_iff
    {x y : IsLocalRing.maximalIdeal (ArtinLocalAlg.dualNumbers k k).obj.left} :
    (maximalOrbitSetoid (ArtinLocalAlg.dualNumbers k k)).r x y ↔ x = y := by
  refine ⟨fun ⟨m, hm⟩ ↦ Subtype.ext ?_, fun h ↦ h ▸ (maximalOrbitSetoid _).refl x⟩
  let mv : k[ε] := m.1
  let xv : k[ε] := x.1
  let yv : k[ε] := y.1
  have hmx0 : mv * xv = 0 := by
    have hm0 : mv.fst = 0 := ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp m.2
    have hx0 : xv.fst = 0 := ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp x.2
    apply TrivSqZeroExt.ext
    · simp [hm0]
    · simp [hm0, hx0]
  have hm' : yv = (1 + mv) * xv := hm
  rw [add_mul, one_mul, hmx0, add_zero] at hm'
  exact hm'.symm

/-- `maximalOrbitFunctor k` satisfies Condition $(H_2)$ because principal units in
$1 + \mathfrak{m}_{A' \times_k k[\varepsilon]}$ act trivially on the $k[\varepsilon]$-factor. -/
instance instSatisfiesH2MaximalOrbitFunctor :
    SatisfiesH2 (maximalOrbitFunctor k) where
  bijective_dualNumbers A' := by
    refine ⟨?_, instHasSurjectivePullbackLiftingMaximalOrbitFunctor.surjective_pullbackComparison
      (ArtinLocalAlg.toResidue A') (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers k k))
      (ArtinLocalAlg.toResidue_surjective _)⟩
    intro q₁ q₂ h
    obtain ⟨w₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨w₂, rfl⟩ := Quotient.exists_rep q₂
    have h1 : (maximalOrbitSetoid A').r
        (maximalIdealFunctor.map (ArtinLocalAlg.pullbackFst _ _ _) w₁)
        (maximalIdealFunctor.map (ArtinLocalAlg.pullbackFst _ _ _) w₂) :=
      Quotient.exact (congrArg (fun p ↦ p.1.1) h)
    have h2 : maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd _ _ _) w₁ =
        maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd _ _ _) w₂ :=
      maximalOrbitSetoid_dualNumbers_iff.mp (Quotient.exact (congrArg (fun p ↦ p.1.2) h))
    obtain ⟨m', hm'⟩ := h1
    let D := ArtinLocalAlg.dualNumbers k k
    have hcond : (ArtinLocalAlg.toResidue A').hom.left.hom m'.1 =
        (ArtinLocalAlg.toResidue D).hom.left.hom (0 : D.obj.left) := by
      rw [ArtinLocalAlg.toResidue_hom_left_hom_apply, ArtinLocalAlg.toResidue_hom_left_hom_apply,
        ArtinLocalAlg.augmentation_eq_zero_iff.mpr m'.2, map_zero]
    let m_pb : (ArtinLocalAlg.pullback (ArtinLocalAlg.toResidue A') (ArtinLocalAlg.toResidue D)
        (ArtinLocalAlg.toResidue_surjective _)).obj.left := ⟨(m'.1, 0), hcond⟩
    have hm_pb_mem : m_pb ∈ IsLocalRing.maximalIdeal _ :=
      (ArtinLocalAlg.mem_maximalIdeal_pullback_iff _).mpr m'.2
    have hfst_eq : w₂.1.1.1 = (1 + m'.1) * w₁.1.1.1 := by
      have hm'_coe :
          ((maximalIdealFunctor.map (ArtinLocalAlg.pullbackFst _ _ _) w₂ :
            IsLocalRing.maximalIdeal A'.obj.left).1) =
          (1 + m'.1) *
            ((maximalIdealFunctor.map (ArtinLocalAlg.pullbackFst _ _ _) w₁ :
              IsLocalRing.maximalIdeal A'.obj.left).1) := hm'
      rwa [maximalIdealFunctor_map_coe, maximalIdealFunctor_map_coe,
        ArtinLocalAlg.pullbackFst_hom_left_hom_apply,
        ArtinLocalAlg.pullbackFst_hom_left_hom_apply] at hm'_coe
    have hsnd_eq : w₂.1.1.2 = (1 + (0 : D.obj.left)) * w₁.1.1.2 := by
      have h2_coe :
          ((maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd _ _ _) w₁ :
            IsLocalRing.maximalIdeal D.obj.left).1) =
          ((maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd _ _ _) w₂ :
            IsLocalRing.maximalIdeal D.obj.left).1) := congrArg Subtype.val h2
      rw [maximalIdealFunctor_map_coe, maximalIdealFunctor_map_coe,
        ArtinLocalAlg.pullbackSnd_hom_left_hom_apply,
        ArtinLocalAlg.pullbackSnd_hom_left_hom_apply] at h2_coe
      rw [add_zero, one_mul, h2_coe]
    exact @Quotient.sound _ (maximalOrbitSetoid _) w₁ w₂
      ⟨⟨m_pb, hm_pb_mem⟩, Subtype.ext (Prod.ext hfst_eq hsnd_eq)⟩

/-- Canonical quotient natural transformation $\mathfrak{m}_A \twoheadrightarrow
\mathfrak{m}_A / (1 + \mathfrak{m}_A)$ from `maximalIdealFunctor` to `maximalOrbitFunctor k`. -/
@[expose] def toMaximalOrbitNatTrans :
    maximalIdealFunctor (Λ := k) (k := k) ⟶ maximalOrbitFunctor k where
  app A := TypeCat.ofHom (Quotient.mk (maximalOrbitSetoid A))

/-- Componentwise evaluation of `toMaximalOrbitNatTrans` as the orbit quotient map. -/
@[simp, grind =] theorem toMaximalOrbitNatTrans_app_apply {A : ArtinLocalAlg k k}
    (x : IsLocalRing.maximalIdeal A.obj.left) :
    toMaximalOrbitNatTrans.app A x = Quotient.mk (maximalOrbitSetoid A) x := rfl

/-- The differential of `toMaximalOrbitNatTrans` is a bijection on tangent spaces (since principal
units act trivially on $\mathfrak{m}_{k[\varepsilon]}$). -/
theorem bijective_tangentLinearMap_toMaximalOrbitNatTrans :
    Function.Bijective (tangentLinearMap (toMaximalOrbitNatTrans (k := k))) :=
  ⟨fun _ _ h ↦ TangentSpace.ext (maximalOrbitSetoid_dualNumbers_iff.mp
      (Quotient.exact (congrArg TangentSpace.val h))),
   fun w ↦ let ⟨x, hx⟩ := Quotient.exists_rep w.val; ⟨⟨x⟩, TangentSpace.ext hx⟩⟩

variable (k) in
/-- Canonical $1$-dimensional $k$-linear isomorphism
$t_{F_{\mathrm{orb}}} \simeq_k k$ (`TangentSpace (maximalOrbitFunctor k) ≃ₗ[k] k`) sending
$[b\varepsilon]$ to $b$. -/
@[expose] noncomputable def maximalOrbitTangentLinearEquiv :
    TangentSpace (maximalOrbitFunctor k) ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (tangentLinearMap (toMaximalOrbitNatTrans (k := k)))
    bijective_tangentLinearMap_toMaximalOrbitNatTrans).symm.trans
    (maximalIdealTangentLinearEquiv (Λ := k) (k := k))

/-- Evaluation of `maximalOrbitTangentLinearEquiv k` on an orbit class as its dual-number `snd`. -/
@[simp, grind =] theorem maximalOrbitTangentLinearEquiv_apply_mk
    (x : IsLocalRing.maximalIdeal (ArtinLocalAlg.dualNumbers k k).obj.left) :
    maximalOrbitTangentLinearEquiv k ⟨Quotient.mk (maximalOrbitSetoid _) x⟩ =
      (x.1 : k[ε]).snd := by
  let e := LinearEquiv.ofBijective (tangentLinearMap (toMaximalOrbitNatTrans (k := k)))
    bijective_tangentLinearMap_toMaximalOrbitNatTrans
  have he : e.symm ⟨Quotient.mk (maximalOrbitSetoid _) x⟩ =
      (⟨x⟩ : TangentSpace (maximalIdealFunctor (Λ := k) (k := k))) :=
    e.injective (e.apply_symm_apply _)
  change maximalIdealTangentLinearEquiv (e.symm ⟨Quotient.mk (maximalOrbitSetoid _) x⟩) = _
  rw [he]
  rfl

/-- `maximalOrbitFunctor k` satisfies Condition $(H_3)$ (`Module.Finite k` on its tangent space). -/
instance instSatisfiesH3MaximalOrbitFunctor :
    SatisfiesH3 (maximalOrbitFunctor k) where
  finite_tangentSpace := Module.Finite.equiv (maximalOrbitTangentLinearEquiv k).symm

/-- The $k$-vector space dimension of `TangentSpace (maximalOrbitFunctor k)` equals $1$. -/
@[simp] theorem finrank_tangentSpace_maximalOrbitFunctor :
    Module.finrank k (TangentSpace (maximalOrbitFunctor k)) = 1 :=
  (maximalOrbitTangentLinearEquiv k).finrank_eq.trans (Module.finrank_self k)

variable (k) in
/-- Separation of $(H_4)$ from $(H_0) + (H_1) + (H_2) + (H_3)$: over every field $k$, the orbit
functor `maximalOrbitFunctor k` fails Condition $(H_4)$ because the comparison map on the
self-fiber product of the small extension $k[t]/(t^3) \twoheadrightarrow k[t]/(t^2)$ identifies
$[(t, t)]$ and $[(t + t^2, t)]$, which lie in distinct $(1 + \mathfrak{m}_{A' \times_A A'})$-orbits.
-/
theorem not_satisfiesH4_maximalOrbitFunctor :
    ¬ SatisfiesH4 (maximalOrbitFunctor k) := by
  intro hH4
  let A' := ArtinLocalAlg.truncatedPoly k 3
  let A := ArtinLocalAlg.truncatedPoly k 2
  let f : A' ⟶ A := ArtinLocalAlg.truncatedPolyCubeToSq k
  have hf : ArtinLocalAlg.IsSmallExtension f :=
    ArtinLocalAlg.isSmallExtension_truncatedPolyCubeToSq k
  let t : AdjoinRoot ((X : k[X]) ^ 3) := AdjoinRoot.root ((X : k[X]) ^ 3)
  let tA : A'.obj.left := t
  let t2A : A'.obj.left := tA * tA
  have ht2_mk : (t2A : AdjoinRoot ((X : k[X]) ^ 3)) = AdjoinRoot.mk ((X : k[X]) ^ 3) (X ^ 2) := by
    rw [pow_two, map_mul, AdjoinRoot.mk_X]
    rfl
  have ht_mem : tA ∈ IsLocalRing.maximalIdeal A'.obj.left :=
    ArtinLocalAlg.root_mem_maximalIdeal_truncatedPoly k 3
  have hft : f.hom.left.hom (tA + t2A) = f.hom.left.hom tA := by
    rw [map_add]
    have hft2 : f.hom.left.hom t2A = 0 := by
      change (ArtinLocalAlg.truncatedPolyCubeToSq k).hom.left.hom t2A =
        (0 : AdjoinRoot ((X : k[X]) ^ 2))
      rw [ht2_mk, ArtinLocalAlg.truncatedPolyCubeToSq_mk, AdjoinRoot.mk_self]
    rw [hft2, add_zero]
  let z₁_val : (ArtinLocalAlg.pullback f f hf.surjective).obj.left := ⟨(tA, tA), rfl⟩
  let z₂_val : (ArtinLocalAlg.pullback f f hf.surjective).obj.left := ⟨(tA + t2A, tA), hft⟩
  have hz₁_mem : z₁_val ∈ IsLocalRing.maximalIdeal _ :=
    (ArtinLocalAlg.mem_maximalIdeal_pullback_iff hf.surjective).mpr ht_mem
  have hz₂_mem : z₂_val ∈ IsLocalRing.maximalIdeal _ :=
    (ArtinLocalAlg.mem_maximalIdeal_pullback_iff hf.surjective).mpr
      (Ideal.add_mem _ ht_mem (Ideal.mul_mem_left _ tA ht_mem))
  let q₁ : (maximalOrbitFunctor k).obj (ArtinLocalAlg.pullback f f hf.surjective) :=
    Quotient.mk (maximalOrbitSetoid _) ⟨z₁_val, hz₁_mem⟩
  let q₂ : (maximalOrbitFunctor k).obj (ArtinLocalAlg.pullback f f hf.surjective) :=
    Quotient.mk (maximalOrbitSetoid _) ⟨z₂_val, hz₂_mem⟩
  have hcomp_eq : pullbackComparison (maximalOrbitFunctor k) f f hf.surjective q₁ =
      pullbackComparison (maximalOrbitFunctor k) f f hf.surjective q₂ := by
    apply FiberProductSet.ext
    · have hfst1 : maximalIdealFunctor.map (ArtinLocalAlg.pullbackFst f f hf.surjective)
          ⟨z₁_val, hz₁_mem⟩ = ⟨tA, ht_mem⟩ :=
        Subtype.ext (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f f hf.surjective z₁_val)
      have hfst2 : ((maximalIdealFunctor.map (ArtinLocalAlg.pullbackFst f f hf.surjective)
          ⟨z₂_val, hz₂_mem⟩ : IsLocalRing.maximalIdeal A'.obj.left).1) = tA + t2A :=
        ArtinLocalAlg.pullbackFst_hom_left_hom_apply f f hf.surjective z₂_val
      change Quotient.mk (maximalOrbitSetoid A')
          (maximalIdealFunctor.map (ArtinLocalAlg.pullbackFst f f hf.surjective)
            ⟨z₁_val, hz₁_mem⟩) =
        Quotient.mk (maximalOrbitSetoid A')
          (maximalIdealFunctor.map (ArtinLocalAlg.pullbackFst f f hf.surjective)
            ⟨z₂_val, hz₂_mem⟩)
      apply @Quotient.sound _ (maximalOrbitSetoid A')
      refine ⟨⟨tA, ht_mem⟩, ?_⟩
      rw [hfst2, hfst1]
      change tA + tA * tA = (1 + tA) * tA
      ring
    · have hsnd1 : maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd f f hf.surjective)
          ⟨z₁_val, hz₁_mem⟩ = ⟨tA, ht_mem⟩ :=
        Subtype.ext (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f f hf.surjective z₁_val)
      have hsnd2 : maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd f f hf.surjective)
          ⟨z₂_val, hz₂_mem⟩ = ⟨tA, ht_mem⟩ :=
        Subtype.ext (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f f hf.surjective z₂_val)
      change Quotient.mk (maximalOrbitSetoid A')
          (maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd f f hf.surjective)
            ⟨z₁_val, hz₁_mem⟩) =
        Quotient.mk (maximalOrbitSetoid A')
          (maximalIdealFunctor.map (ArtinLocalAlg.pullbackSnd f f hf.surjective)
            ⟨z₂_val, hz₂_mem⟩)
      rw [hsnd1, hsnd2]
  have hq_eq : q₁ = q₂ := (hH4.bijective_self_smallExtension f hf).1 hcomp_eq
  obtain ⟨m, hm⟩ := Quotient.exact hq_eq
  have hm1_eq : (m.1.1.1 : A'.obj.left) * tA = t2A := by
    have hfst : tA + t2A = (1 + m.1.1.1) * tA := congrArg Prod.fst (congrArg Subtype.val hm)
    linear_combination -hfst
  have hm2_eq : (m.1.1.2 : A'.obj.left) * tA = 0 := by
    have hsnd : tA = (1 + m.1.1.2) * tA := congrArg Prod.snd (congrArg Subtype.val hm)
    linear_combination -hsnd
  have hm_compat : f.hom.left.hom m.1.1.1 = f.hom.left.hom m.1.1.2 :=
    ArtinLocalAlg.pullback_map_fst_eq_map_snd f f hf.surjective m.1
  let m₁ : AdjoinRoot ((X : k[X]) ^ 3) := m.1.1.1
  let m₂ : AdjoinRoot ((X : k[X]) ^ 3) := m.1.1.2
  obtain ⟨p₁, hp₁⟩ := AdjoinRoot.mk_surjective m₁
  obtain ⟨p₂, hp₂⟩ := AdjoinRoot.mk_surjective m₂
  have hp₁_1_eq_p₂_1 : p₁.coeff 1 = p₂.coeff 1 := by
    have hm_compat' :
        (ArtinLocalAlg.truncatedPolyCubeToSq k).hom.left.hom
          (AdjoinRoot.mk ((X : k[X]) ^ 3) p₁) =
        (ArtinLocalAlg.truncatedPolyCubeToSq k).hom.left.hom
          (AdjoinRoot.mk ((X : k[X]) ^ 3) p₂) := by
      change f.hom.left.hom (AdjoinRoot.mk ((X : k[X]) ^ 3) p₁ : A'.obj.left) =
        f.hom.left.hom (AdjoinRoot.mk ((X : k[X]) ^ 3) p₂ : A'.obj.left)
      rw [hp₁, hp₂]
      exact hm_compat
    rw [ArtinLocalAlg.truncatedPolyCubeToSq_mk,
      ArtinLocalAlg.truncatedPolyCubeToSq_mk] at hm_compat'
    exact ArtinLocalAlg.coeff_eq_of_adjoinRoot_mk_X_pow_eq hm_compat' (by decide)
  have hp₂_1 : p₂.coeff 1 = 0 := by
    have hm2' : AdjoinRoot.mk ((X : k[X]) ^ 3) p₂ * AdjoinRoot.mk ((X : k[X]) ^ 3) X =
        AdjoinRoot.mk ((X : k[X]) ^ 3) 0 := by
      rw [hp₂, AdjoinRoot.mk_X, map_zero]
      exact hm2_eq
    rw [← map_mul] at hm2'
    have hc := ArtinLocalAlg.coeff_eq_of_adjoinRoot_mk_X_pow_eq hm2' (i := 2) (by decide)
    simpa [coeff_mul_X] using hc
  have hp₁_1 : p₁.coeff 1 = 1 := by
    have hm1' : AdjoinRoot.mk ((X : k[X]) ^ 3) p₁ * AdjoinRoot.mk ((X : k[X]) ^ 3) X =
        AdjoinRoot.mk ((X : k[X]) ^ 3) (X ^ 2) := by
      rw [hp₁, AdjoinRoot.mk_X, ← ht2_mk]
      exact hm1_eq
    rw [← map_mul] at hm1'
    have hc := ArtinLocalAlg.coeff_eq_of_adjoinRoot_mk_X_pow_eq hm1' (i := 2) (by decide)
    simpa [coeff_mul_X] using hc
  exact one_ne_zero (hp₁_1.symm.trans (hp₁_1_eq_p₂_1.trans hp₂_1))

end MaximalOrbitFunctor

end TauCeti.Deformation
