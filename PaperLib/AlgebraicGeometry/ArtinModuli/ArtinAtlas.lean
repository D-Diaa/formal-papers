module

public import PaperLib.AlgebraicGeometry.ArtinModuli.ArtinAxioms

import PaperLib.AlgebraicGeometry.Sites.Syntomic
import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.AlgebraicGeometry.Morphisms.Etale.UniversalHomeomorphism

/-!
# Smooth Atlases from Formal Smoothness and Finite-Field Versal Charts

Constructs smooth atlases for groupoid fppf stacks `𝒳 : SchPseudofunctor.{u}` from formal
smoothness and finite-field versal families:

1. **Smoothness of projections**: if `u ∈ 𝒳(U)` is formally smooth over a locally finitely
   presented scheme `U` and `𝒳` is a limit-preserving groupoid-valued pseudofunctor, then for every
   `t ∈ 𝒳(T)` and étale atlas `a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t`, the projection
   `W ⟶ T` is smooth (formal smoothness via étale lifting along first-order thickenings; local
   finite presentation via the filtered-colimit retract criterion).
2. **Smooth atlas assembly**: given finite-field formal versality, openness of formal smoothness,
   and small field isomorphism classes, gluing formally smooth affine charts over a `u`-small
   disjoint union `U = ∐ U_i` yields a locally finitely presented smooth stack atlas
   `StackSmoothAtlas 𝒳 u`, with surjectivity proved via limit preservation, openness of smooth
   maps, and Jacobson finiteness.

## Main declarations

- `TauCeti.AlgebraicGeometry.smooth_proj_of_isStackFormallySmooth`
- `TauCeti.AlgebraicGeometry.exists_lfp_stackSmoothAtlas_of_finiteField_versal`
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PaperLib.AlgebraicGeometry.ArtinModuli
open PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids IsoClass)
open scoped PaperLib.CategoryTheory.Pseudofunctor

attribute [local instance] uliftCategory

/-! ### 1. Basic Two-Fiber, Pseudofunctor-Coherence, and Étale-Atlas Helpers -/

section BasicHelpers

private noncomputable abbrev mcIso {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X) (h : g ≫ f = gf) :
    (𝒳.map gf.op.toLoc).toFunctor.obj M ≅
      (𝒳.map g.op.toLoc).toFunctor.obj ((𝒳.map f.op.toLoc).toFunctor.obj M) :=
  (Cat.Hom.toNatIso (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h]))).app M

private lemma mapComp'_hom_eq_of_eq {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) {gf gf' : Z ⟶ X}
    (h : gf = gf') (hgf : g ≫ f = gf) :
    (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← hgf]; rfl)).hom.toNatTrans.app M =
      eqToHom (by rw [h]) ≫
        (𝒳.mapComp' f.op.toLoc g.op.toLoc gf'.op.toLoc
          (by rw [← h, ← hgf]; rfl)).hom.toNatTrans.app M := by
  subst h; simp

private lemma mapComp'_inv_eq_of_eq {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) {gf gf' : Z ⟶ X}
    (h : gf = gf') (hgf : g ≫ f = gf) :
    (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← hgf]; rfl)).inv.toNatTrans.app M =
      (𝒳.mapComp' f.op.toLoc g.op.toLoc gf'.op.toLoc
        (by rw [← h, ← hgf]; rfl)).inv.toNatTrans.app M ≫ eqToHom (by rw [h]) := by
  subst h; simp

private lemma twoFiber_app_snd {𝒳 : SchPseudofunctor.{u}} {U T W S : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {t : 𝒳.obj (.mk (op T))}
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t) (g : S ⟶ W) :
    (a.app (op S) g).snd = g ≫ yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t) := by
  have h : (a ≫ twoFiberSnd 𝒳 u t).app (op S) g =
      (yoneda.map (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t))).app (op S) g := by
    rw [yoneda.map_preimage]
  exact h

private lemma etaleAtlas_pullback_fst_comp_proj {𝒳 : SchPseudofunctor.{u}} {U T W S : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {t : 𝒳.obj (.mk (op T))}
    {a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t} (ha : Spaces.EtaleAtlas a)
    (z : TwoFiberPoint 𝒳 u t S) :
    ha.relativelyRepresentable.fst' ((yonedaEquiv (F := twoFiberPresheaf 𝒳 u t)).symm z) ≫
        yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t) =
      ha.relativelyRepresentable.snd
        ((yonedaEquiv (F := twoFiberPresheaf 𝒳 u t)).symm z) ≫ z.snd := by
  let gz := (yonedaEquiv (F := twoFiberPresheaf 𝒳 u t)).symm z
  apply yoneda.map_injective
  calc yoneda.map (ha.relativelyRepresentable.fst' gz ≫ yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t))
      = yoneda.map (ha.relativelyRepresentable.fst' gz) ≫ a ≫ twoFiberSnd 𝒳 u t := by
        rw [Functor.map_comp, yoneda.map_preimage (a ≫ twoFiberSnd 𝒳 u t)]
    _ = (ha.relativelyRepresentable.fst gz ≫ a) ≫ twoFiberSnd 𝒳 u t := by
        rw [← Category.assoc, ha.relativelyRepresentable.map_fst']
    _ = (yoneda.map (ha.relativelyRepresentable.snd gz) ≫ gz) ≫ twoFiberSnd 𝒳 u t := by
        rw [ha.relativelyRepresentable.w]
    _ = yoneda.map (ha.relativelyRepresentable.snd gz) ≫ yoneda.map z.snd := by
        rw [Category.assoc]; congr 1
    _ = yoneda.map (ha.relativelyRepresentable.snd gz ≫ z.snd) := (Functor.map_comp _ _ _).symm

private lemma isFirstOrderThickening_specMap_of_sqZero {A' A : CommRingCat.{u}} (π : A' ⟶ A)
    (hsurj : Function.Surjective π.hom) (hsq : RingHom.ker π.hom ^ 2 = ⊥) :
    IsFirstOrderThickening (Spec.map π) :=
  (IsFirstOrderThickening.SpecMap_iff π hsurj).mpr (by simpa only [pow_two] using hsq)

/-- Every `TwoFiberPoint 𝒳 u t (Spec A')` lifts a `TwoFiberPoint` on `Spec A` along a square-zero
surjection when `u` is formally smooth. -/
private lemma exists_twoFiberPoint_lift_of_sqZero {𝒳 : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {t : 𝒳.obj (.mk (op T))}
    (hu : IsStackFormallySmooth 𝒳 u) {A' A : CommRingCat.{u}} (π : A' ⟶ A)
    (hsurj : Function.Surjective π.hom) (hsq : RingHom.ker π.hom ^ 2 = ⊥)
    (h' : Spec A' ⟶ T) (z : TwoFiberPoint 𝒳 u t (Spec A))
    (hsnd : z.snd = Spec.map π ≫ h') :
    ∃ z' : TwoFiberPoint 𝒳 u t (Spec A'),
      z'.snd = h' ∧
      (twoFiberPresheaf 𝒳 u t).map (Spec.map π).op
        (z' : (twoFiberPresheaf 𝒳 u t).obj (op (Spec A'))) = z := by
  let y' : 𝒳.obj (.mk (op (Spec A'))) := (𝒳.map h'.op.toLoc).toFunctor.obj t
  let α : (𝒳.map z.fst.op.toLoc).toFunctor.obj u ≅
      (𝒳.map (Spec.map π).op.toLoc).toFunctor.obj y' :=
    z.iso ≪≫ mcIso t h' (Spec.map π) z.snd hsnd.symm
  obtain ⟨g', hg', β, hβ⟩ := hu π hsurj hsq z.fst y' α
  refine ⟨⟨g', h', β⟩, rfl, TwoFiberPoint.ext hg' hsnd.symm ?_⟩
  change pullHom β.hom (Spec.map π) (Spec.map π ≫ g') (Spec.map π ≫ h') =
    eqToHom _ ≫ z.iso.hom ≫ eqToHom _
  dsimp only [pullHom]
  rw [mapComp'_hom_eq_of_eq u g' (Spec.map π) hg' rfl,
    mapComp'_inv_eq_of_eq t h' (Spec.map π) hsnd.symm rfl]
  simp only [Category.assoc]
  rw [reassoc_of% hβ]
  dsimp only [α, mcIso, Iso.trans_hom, Cat.Hom.toNatIso, Iso.app_hom]
  simp only [Category.assoc, ← Cat.Hom₂.comp_app_assoc, Iso.hom_inv_id, Cat.Hom₂.id_app,
    Category.id_comp]

end BasicHelpers

/-! ### 2. Stage 4A: Formal Smoothness of `W ⟶ T` -/

section Stage4A

private lemma formallySmooth_appLE_of_isStackFormallySmooth {𝒳 : SchPseudofunctor.{u}}
    {U T W : Scheme.{u}} {u : 𝒳.obj (.mk (op U))} {t : 𝒳.obj (.mk (op T))}
    (hu : IsStackFormallySmooth 𝒳 u)
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t) (ha : Spaces.EtaleAtlas a)
    {UT : T.Opens} (hU : IsAffineOpen UT) {V : W.Opens} (hV : IsAffineOpen V)
    (e : V ≤ yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t) ⁻¹ᵁ UT) :
    ((yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)).appLE UT V e).hom.FormallySmooth := by
  let p : W ⟶ T := yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)
  let _ : Algebra Γ(T, UT) Γ(W, V) := (p.appLE UT V e).hom.toAlgebra
  refine Algebra.FormallySmooth.of_comp_surjective fun C' _ _ I hI f ↦ ?_
  let C := C' ⧸ I
  let π : CommRingCat.of C' ⟶ CommRingCat.of C := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hsurj : Function.Surjective π.hom := Ideal.Quotient.mk_surjective
  have hsq : RingHom.ker π.hom ^ 2 = ⊥ := by
    change RingHom.ker (Ideal.Quotient.mk I) ^ 2 = ⊥; rwa [Ideal.mk_ker]
  have : IsFirstOrderThickening (Spec.map π) :=
    isFirstOrderThickening_specMap_of_sqZero π hsurj hsq
  let h' : Spec (CommRingCat.of C') ⟶ T :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(T, UT) C')) ≫ hU.fromSpec
  let gV : Spec (CommRingCat.of C) ⟶ W := Spec.map (CommRingCat.ofHom f.toRingHom) ≫ hV.fromSpec
  have hgVp : gV ≫ p = Spec.map π ≫ h' := by
    rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec p hV e, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    congr 2; exact CommRingCat.hom_ext (RingHom.ext fun r ↦ f.commutes r)
  let z : TwoFiberPoint 𝒳 u t (Spec (CommRingCat.of C)) := a.app (op (Spec (CommRingCat.of C))) gV
  obtain ⟨z', hz'_snd, hz'⟩ :=
    exists_twoFiberPoint_lift_of_sqZero hu π hsurj hsq h' z ((twoFiber_app_snd a gV).trans hgVp)
  let gz' : yoneda.obj (Spec (CommRingCat.of C')) ⟶ twoFiberPresheaf 𝒳 u t :=
    (yonedaEquiv (F := twoFiberPresheaf 𝒳 u t)).symm z'
  let P := ha.relativelyRepresentable.pullback gz'
  let fstP : P ⟶ W := ha.relativelyRepresentable.fst' gz'
  let sndP : P ⟶ Spec (CommRingCat.of C') := ha.relativelyRepresentable.snd gz'
  have : Etale sndP := ha.etale_snd gz'
  have hcomm : yoneda.map gV ≫ a = yoneda.map (Spec.map π) ≫ gz' := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, ← yonedaEquiv_naturality]
    change a.app (op (Spec (CommRingCat.of C))) (𝟙 _ ≫ gV) =
      (twoFiberPresheaf 𝒳 u t).map (Spec.map π).op (yonedaEquiv gz')
    rw [Category.id_comp, show yonedaEquiv gz' = z' from Equiv.apply_symm_apply _ _]
    exact hz'.symm
  let s : Spec (CommRingCat.of C) ⟶ P := ha.relativelyRepresentable.lift' gV (Spec.map π) hcomm
  have hs_fst : s ≫ fstP = gV := ha.relativelyRepresentable.lift'_fst gV (Spec.map π) hcomm
  have hs_snd : s ≫ sndP = Spec.map π := ha.relativelyRepresentable.lift'_snd gV (Spec.map π) hcomm
  let sq : CommSq s (Spec.map π) sndP (𝟙 (Spec (CommRingCat.of C'))) :=
    ⟨by rw [Category.comp_id]; exact hs_snd⟩
  let gW' : Spec (CommRingCat.of C') ⟶ W := sq.lift ≫ fstP
  have hgW'_rest : Spec.map π ≫ gW' = gV := by rw [← Category.assoc, sq.fac_left, hs_fst]
  have hsub : Set.range gW' ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (surjective_iff (Spec.map π)).mp inferInstance x
    refine ⟨(Spec.map (CommRingCat.ofHom f.toRingHom)).base y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hgW'_rest]
  let gV' : Spec (CommRingCat.of C') ⟶ Spec Γ(W, V) := IsOpenImmersion.lift hV.fromSpec gW' hsub
  have hgV'_fac : gV' ≫ hV.fromSpec = gW' := IsOpenImmersion.lift_fac hV.fromSpec gW' hsub
  have hgV'_p : gW' ≫ p = h' := by
    rw [Category.assoc, etaleAtlas_pullback_fst_comp_proj ha z', ← Category.assoc, sq.fac_right,
      Category.id_comp, hz'_snd]
  let φ : Γ(W, V) ⟶ CommRingCat.of C' := Spec.preimage gV'
  have hφ_spec : Spec.map φ = gV' := Spec.map_preimage gV'
  have hφ_alg : p.appLE UT V e ≫ φ = CommRingCat.ofHom (algebraMap Γ(T, UT) C') := by
    apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, Spec.map_comp, Category.assoc,
      hU.SpecMap_appLE_fromSpec p hV e, hφ_spec, reassoc_of% hgV'_fac, hgV'_p]
  have hφ_rest : φ ≫ π = CommRingCat.ofHom f.toRingHom := by
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Category.assoc, hφ_spec, hgV'_fac, hgW'_rest]
  refine ⟨{ φ.hom with
      commutes' := fun r ↦ congrArg (fun k : Γ(T, UT) ⟶ CommRingCat.of C' ↦ k.hom r) hφ_alg },
    AlgHom.ext fun b ↦ congrArg (fun k : Γ(W, V) ⟶ CommRingCat.of C ↦ k.hom b) hφ_rest⟩

end Stage4A

/-! ### 3. Stage 4B: Local Finite Presentation of `W ⟶ T` -/

section Stage4B

/-- A retract of a finitely presented `R`-algebra is finitely presented. -/
private lemma finitePresentation_of_retract {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FinitePresentation R A]
    (ι : A →ₐ[R] B) (ψ : B →ₐ[R] A) (h : ι.comp ψ = AlgHom.id R B) :
    Algebra.FinitePresentation R B := by
  classical
  have hsurj : Function.Surjective ι :=
    Function.RightInverse.surjective fun b ↦ AlgHom.congr_fun h b
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  let K : Ideal A := Ideal.span ((fun a ↦ a - ψ (ι a)) '' (s : Set A))
  have hKfg : K.FG := ⟨s.image (fun a ↦ a - ψ (ι a)), by simp [K]⟩
  have hKeq : RingHom.ker ι.toRingHom = K := by
    apply le_antisymm
    · intro x hx
      have heq : (Ideal.Quotient.mkₐ R K).comp (ψ.comp ι) = Ideal.Quotient.mkₐ R K := by
        apply AlgHom.ext; intro a
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ (hs.symm ▸ Algebra.mem_top : a ∈ _)
        · intro y hy
          change Ideal.Quotient.mk K (ψ (ι y)) = Ideal.Quotient.mk K y
          rw [eq_comm, Ideal.Quotient.eq]; exact Ideal.subset_span ⟨y, hy, rfl⟩
        · intro r; simp
        · intro _ _ _ _ h₁ h₂; rw [map_add, map_add, h₁, h₂]
        · intro _ _ _ _ h₁ h₂; rw [map_mul, map_mul, h₁, h₂]
      have hx0 : Ideal.Quotient.mk K x = 0 := by
        have h1 := AlgHom.congr_fun heq x
        change Ideal.Quotient.mk K (ψ (ι x)) = Ideal.Quotient.mk K x at h1
        rw [← h1, show ι x = 0 from hx, map_zero, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
    · rw [Ideal.span_le]; rintro _ ⟨a, -, rfl⟩
      change ι (a - ψ (ι a)) = 0
      rw [map_sub, show ι (ψ (ι a)) = ι a from AlgHom.congr_fun h (ι a), sub_self]
  exact Algebra.FinitePresentation.of_surjective hsurj (hKeq ▸ hKfg)

/-- Index type for writing an `R`-algebra `B` as a filtered colimit of finitely presented
`R`-algebras `MvPolynomial s R ⧸ Ideal.span r`. -/
private abbrev FPIndex (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] : Type u :=
  Σ s : Finset B, { r : Finset (MvPolynomial s R) //
    ∀ f ∈ r, MvPolynomial.aeval (Subtype.val : s → B) f = 0 }

private instance {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] :
    Preorder (FPIndex R B) where
  le j₁ j₂ := ∃ h : j₁.1 ⊆ j₂.1,
    ∀ f ∈ j₁.2.1, MvPolynomial.rename (Set.inclusion (Finset.coe_subset.mpr h)) f ∈ j₂.2.1
  le_refl j := ⟨Finset.Subset.refl _, fun f hf ↦ by
    have : Set.inclusion (Finset.coe_subset.mpr (Finset.Subset.refl j.1)) = id := rfl
    rwa [this, MvPolynomial.rename_id]⟩
  le_trans _ _ _ := fun ⟨h₁, hr₁⟩ ⟨h₂, hr₂⟩ ↦
    ⟨h₁.trans h₂, fun f hf ↦ by have := hr₂ _ (hr₁ f hf); rwa [MvPolynomial.rename_rename] at this⟩

private instance {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] :
    Nonempty (FPIndex R B) :=
  ⟨⟨∅, ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩⟩

private instance {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] :
    IsDirectedOrder (FPIndex R B) := by
  classical
  refine ⟨fun j₁ j₂ ↦ ?_⟩
  let s : Finset B := j₁.1 ∪ j₂.1
  let inc₁ : (j₁.1 : Set B) → (s : Set B) :=
    Set.inclusion (Finset.coe_subset.mpr (Finset.subset_union_left (s₂ := j₂.1)))
  let inc₂ : (j₂.1 : Set B) → (s : Set B) :=
    Set.inclusion (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ := j₁.1)))
  refine ⟨⟨s, ⟨j₁.2.1.image (MvPolynomial.rename inc₁) ∪ j₂.2.1.image (MvPolynomial.rename inc₂),
      fun f hf ↦ ?_⟩⟩,
    ⟨Finset.subset_union_left, fun f hf ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)⟩,
    ⟨Finset.subset_union_right, fun f hf ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)⟩⟩
  rcases Finset.mem_union.mp hf with h₁ | h₂
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h₁; rw [MvPolynomial.aeval_rename]; exact j₁.2.2 g hg
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h₂; rw [MvPolynomial.aeval_rename]; exact j₂.2.2 g hg

private abbrev fpCarrier {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (j : FPIndex R B) : Type u :=
  MvPolynomial j.1 R ⧸ Ideal.span (j.2.1 : Set (MvPolynomial j.1 R))

private noncomputable def fpMap {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {j₁ j₂ : FPIndex R B} (h : j₁ ⟶ j₂) :
    CommRingCat.of (fpCarrier j₁) ⟶ CommRingCat.of (fpCarrier j₂) :=
  CommRingCat.ofHom <| Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp
      (MvPolynomial.rename (Set.inclusion (Finset.coe_subset.mpr h.le.1))).toRingHom)
    (fun a ha ↦ by
      change Ideal.Quotient.mk _
        (MvPolynomial.rename (Set.inclusion (Finset.coe_subset.mpr h.le.1)) a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hle : Ideal.span (j₁.2.1 : Set (MvPolynomial j₁.1 R)) ≤
          (Ideal.span (j₂.2.1 : Set (MvPolynomial j₂.1 R))).comap
            (MvPolynomial.rename (Set.inclusion (Finset.coe_subset.mpr h.le.1))).toRingHom := by
        rw [Ideal.span_le]; intro f hf; exact Ideal.subset_span (h.le.2 f hf)
      exact hle ha)

private noncomputable def fpFunctor (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    FPIndex R B ⥤ CommRingCat.{u} where
  obj j := CommRingCat.of (fpCarrier j)
  map := fpMap
  map_id j := CommRingCat.hom_ext <| Ideal.Quotient.ringHom_ext <| RingHom.ext fun p ↦ by
    change Ideal.Quotient.mk _
      (MvPolynomial.rename (Set.inclusion (Finset.coe_subset.mpr (leOfHom (𝟙 j)).1)) p) =
      Ideal.Quotient.mk _ p
    have : Set.inclusion (Finset.coe_subset.mpr (leOfHom (𝟙 j)).1) = (id : j.1 → j.1) := rfl
    rw [this, MvPolynomial.rename_id]; rfl
  map_comp f g := CommRingCat.hom_ext <| Ideal.Quotient.ringHom_ext <| RingHom.ext fun p ↦ by
    change Ideal.Quotient.mk _ (MvPolynomial.rename _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.rename _ (MvPolynomial.rename _ p))
    rw [MvPolynomial.rename_rename]; rfl

private noncomputable def fpCocone (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    Cocone (fpFunctor R B) where
  pt := CommRingCat.of B
  ι :=
    { app j := CommRingCat.ofHom <| Ideal.Quotient.lift _
        (MvPolynomial.aeval (Subtype.val : j.1 → B)).toRingHom
        (fun a ha ↦ by
          have hle : Ideal.span (j.2.1 : Set (MvPolynomial j.1 R)) ≤
              RingHom.ker (MvPolynomial.aeval (Subtype.val : j.1 → B)).toRingHom := by
            rw [Ideal.span_le]; intro f hf; exact j.2.2 f hf
          exact hle ha)
      naturality {j₁ j₂} f := CommRingCat.hom_ext <| Ideal.Quotient.ringHom_ext <|
        RingHom.ext fun p ↦ by
          change MvPolynomial.aeval (Subtype.val : j₂.1 → B)
            (MvPolynomial.rename (Set.inclusion (Finset.coe_subset.mpr f.le.1)) p) =
            MvPolynomial.aeval (Subtype.val : j₁.1 → B) p
          rw [MvPolynomial.aeval_rename]; rfl }

private noncomputable def fpCoconeIsColimit (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] : IsColimit (fpCocone R B) := by
  classical
  refine isColimitOfReflects (forget CommRingCat) ?_
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro b
    let j : FPIndex R B := ⟨{b}, ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩
    refine ⟨j, Ideal.Quotient.mk _ (MvPolynomial.X (R := R) ⟨b, Finset.mem_singleton_self b⟩), ?_⟩
    change b = MvPolynomial.aeval (Subtype.val : j.1 → B)
      (MvPolynomial.X (R := R) ⟨b, Finset.mem_singleton_self b⟩)
    simp
  · intro j₁ j₂ x₁ x₂ hx
    obtain ⟨j, hj₁, hj₂⟩ := exists_ge_ge j₁ j₂
    let f₁ : j₁ ⟶ j := homOfLE hj₁
    let f₂ : j₂ ⟶ j := homOfLE hj₂
    let y₁ := (fpFunctor R B).map f₁ x₁
    let y₂ := (fpFunctor R B).map f₂ x₂
    obtain ⟨p₁, hp₁⟩ := Ideal.Quotient.mk_surjective y₁
    obtain ⟨p₂, hp₂⟩ := Ideal.Quotient.mk_surjective y₂
    have hdiff : MvPolynomial.aeval (Subtype.val : j.1 → B) (p₁ - p₂) = 0 := by
      have hy : (fpCocone R B).ι.app j y₁ = (fpCocone R B).ι.app j y₂ := by
        change ((fpFunctor R B).map f₁ ≫ (fpCocone R B).ι.app j) x₁ =
          ((fpFunctor R B).map f₂ ≫ (fpCocone R B).ι.app j) x₂
        rw [(fpCocone R B).w f₁, (fpCocone R B).w f₂]
        exact hx
      rw [← hp₁, ← hp₂] at hy
      rw [map_sub, sub_eq_zero]; exact hy
    let k : FPIndex R B := ⟨j.1, ⟨insert (p₁ - p₂) j.2.1, fun f hf ↦ by
      rcases Finset.mem_insert.mp hf with rfl | hmem
      · exact hdiff
      · exact j.2.2 f hmem⟩⟩
    have hjk : j ≤ k := ⟨Finset.Subset.refl _, fun f hf ↦ by
      have : Set.inclusion (Finset.coe_subset.mpr (Finset.Subset.refl j.1)) = id := rfl
      rw [this, MvPolynomial.rename_id]
      exact Finset.mem_insert_of_mem hf⟩
    refine ⟨k, f₁ ≫ homOfLE hjk, f₂ ≫ homOfLE hjk, ?_⟩
    have hmap : ∀ {a b c : FPIndex R B} (u : a ⟶ b) (v : b ⟶ c) (z : fpCarrier a),
        ((fpFunctor R B ⋙ forget CommRingCat).map (u ≫ v)) z =
          (fpFunctor R B).map v ((fpFunctor R B).map u z) := fun u v z ↦ by
      rw [Functor.comp_map, Functor.map_comp, Functor.map_comp]; rfl
    rw [hmap f₁ (homOfLE hjk) x₁, hmap f₂ (homOfLE hjk) x₂]
    change (fpFunctor R B).map (homOfLE hjk) y₁ = (fpFunctor R B).map (homOfLE hjk) y₂
    rw [← hp₁, ← hp₂]
    change Ideal.Quotient.mk _ (MvPolynomial.rename id p₁) =
      Ideal.Quotient.mk _ (MvPolynomial.rename id p₂)
    rw [MvPolynomial.rename_id, Ideal.Quotient.eq]
    exact Ideal.subset_span (Finset.mem_insert_self _ _)

/-- Filtered-colimit criterion for `Algebra.FinitePresentation`. -/
private lemma algebra_finitePresentation_of_filteredColimit_factor {R B : Type u} [CommRing R]
    [CommRing B] [Algebra R B]
    (H : ∀ {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{u})
      (α : (Functor.const J).obj (CommRingCat.of R) ⟶ F) (c : Cocone F), IsColimit c →
      ∀ (φ : CommRingCat.of B ⟶ c.pt),
        (∀ j : J, α.app j ≫ c.ι.app j = CommRingCat.ofHom (algebraMap R B) ≫ φ) →
        ∃ (j : J) (ψ : CommRingCat.of B ⟶ F.obj j),
          CommRingCat.ofHom (algebraMap R B) ≫ ψ = α.app j ∧ ψ ≫ c.ι.app j = φ) :
    Algebra.FinitePresentation R B := by
  let α : (Functor.const (FPIndex R B)).obj (CommRingCat.of R) ⟶ fpFunctor R B :=
    { app j := CommRingCat.ofHom ((Ideal.Quotient.mk _).comp MvPolynomial.C)
      naturality {j₁ j₂} f := CommRingCat.hom_ext <| RingHom.ext fun r ↦ by
        change Ideal.Quotient.mk _ (MvPolynomial.C r) =
          Ideal.Quotient.mk _ (MvPolynomial.rename _ (MvPolynomial.C r))
        rw [MvPolynomial.rename_C] }
  obtain ⟨j, ψ, hψ_alg, hψ_sec⟩ := H (fpFunctor R B) α (fpCocone R B)
    (fpCoconeIsColimit R B) (𝟙 (CommRingCat.of B))
    (fun j ↦ by
      dsimp only [Functor.const_obj_obj]
      exact CommRingCat.hom_ext <| RingHom.ext fun r ↦ by
        change MvPolynomial.aeval (Subtype.val : j.1 → B) (MvPolynomial.C r) = algebraMap R B r
        simp)
  have : Algebra.FinitePresentation R (MvPolynomial j.1 R) :=
    Algebra.FinitePresentation.mvPolynomial R R j.1
  have : Algebra.FinitePresentation R (fpCarrier j) :=
    Algebra.FinitePresentation.quotient ⟨j.2.1, rfl⟩
  let ιAlg : fpCarrier j →ₐ[R] B :=
    { ((fpCocone R B).ι.app j).hom with
      commutes' r := by
        change MvPolynomial.aeval (Subtype.val : j.1 → B) (MvPolynomial.C r) = algebraMap R B r
        simp }
  let ψAlg : B →ₐ[R] fpCarrier j :=
    { ψ.hom with
      commutes' r :=
        congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of (fpCarrier j) ↦ k.hom r) hψ_alg }
  refine finitePresentation_of_retract ιAlg ψAlg (AlgHom.ext fun b ↦ ?_)
  exact congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of B ↦ k.hom b) hψ_sec

private noncomputable def isColimitYonedaOverPostLocal {I : Type u} [SmallCategory I]
    [IsCofiltered I] (D : I ⥤ Scheme.{u}) [∀ i : I, IsAffine (D.obj i)]
    {c : Cone D} (hLim : IsLimit c) (i₀ : I) {W : Scheme.{u}} (snd : W ⟶ D.obj i₀)
    [LocallyOfFinitePresentation snd] :
    IsColimit ((yoneda.obj (Over.mk snd)).mapCocone ((Over.conePost D i₀).obj c).op) := by
  let D' : Over i₀ ⥤ Over (D.obj i₀) := Over.post D
  have : ∀ {u v : Over i₀} (f : u ⟶ v), IsAffineHom (D'.map f).left := by
    intro u v f; dsimp [D']; infer_instance
  have : ∀ u : Over i₀, CompactSpace (D'.obj u).left := by intro u; dsimp [D']; infer_instance
  have : ∀ u : Over i₀, QuasiSeparatedSpace (D'.obj u).left := by
    intro u; dsimp [D']; infer_instance
  have : LocallyOfFinitePresentation (Over.mk snd).hom := ‹_›
  exact isColimitOfPreserves (yoneda.obj (Over.mk snd)) (Over.isLimitConePost i₀ hLim).op

private lemma descend_twoFiberPoint {𝒳 : SchPseudofunctor.{u}} [IsInGroupoids 𝒳]
    [IsLimitPreservingStack 𝒳] {U T : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) (t : 𝒳.obj (.mk (op T)))
    [LocallyOfFinitePresentation (terminal.from U)]
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) [∀ i : I, IsAffine (D.obj i)]
    (c : Cone D) (hc : IsLimit c)
    (hStage : ∀ i : I, D.obj i ⟶ T)
    (hNat : ∀ {i j : I} (f : i ⟶ j), D.map f ≫ hStage j = hStage i)
    (z : TwoFiberPoint 𝒳 u t c.pt)
    (hzsnd : ∀ i : I, c.π.app i ≫ hStage i = z.snd) :
    ∃ (i : I) (zi : TwoFiberPoint 𝒳 u t (D.obj i)),
      zi.snd = hStage i ∧
      (twoFiberPresheaf 𝒳 u t).map (c.π.app i).op
        (zi : (twoFiberPresheaf 𝒳 u t).obj (op (D.obj i))) = z := by
  have hLimU : Spaces.IsLimitPreservingPresheaf (yoneda.obj U) :=
    Spaces.isLimitPreservingPresheaf_yoneda_of_isTerminal (terminal.from U) terminalIsTerminal
  obtain ⟨i₀, gU₀, hgU₀⟩ :=
    ((Spaces.isLimitPreservingPresheaf_iff_forall_isLimit (yoneda.obj U)).mp hLimU D c hc).1 z.fst
  change c.π.app i₀ ≫ gU₀ = z.fst at hgU₀
  let x₀ : 𝒳.obj (.mk (op (D.obj i₀))) := (𝒳.map gU₀.op.toLoc).toFunctor.obj u
  let y₀ : 𝒳.obj (.mk (op (D.obj i₀))) := (𝒳.map (hStage i₀).op.toLoc).toFunctor.obj t
  let eU₀ := (mcIso u gU₀ (c.π.app i₀) z.fst hgU₀).symm
  let eT₀ := (mcIso t (hStage i₀) (c.π.app i₀) z.snd (hzsnd i₀)).symm
  let φ_lim : (𝒳.map (c.π.app i₀).op.toLoc).toFunctor.obj x₀ ⟶
      (𝒳.map (c.π.app i₀).op.toLoc).toFunctor.obj y₀ := eU₀.hom ≫ z.iso.hom ≫ eT₀.inv
  obtain ⟨i₁, u₁, φ₁, hφ₁⟩ := IsLimitPreservingStack.full D c hc i₀ x₀ y₀ φ_lim
  let iso₁ : (𝒳.map (D.map u₁ ≫ gU₀).op.toLoc).toFunctor.obj u ≅
      (𝒳.map (hStage i₁).op.toLoc).toFunctor.obj t :=
    mcIso u gU₀ (D.map u₁) (D.map u₁ ≫ gU₀) rfl ≪≫
    @asIso _ _ _ _ φ₁ (IsGroupoid.all_isIso φ₁) ≪≫
    (mcIso t (hStage i₀) (D.map u₁) (hStage i₁) (hNat u₁)).symm
  have hfst : c.π.app i₁ ≫ D.map u₁ ≫ gU₀ = z.fst := by rw [← Category.assoc, c.w u₁, hgU₀]
  refine ⟨i₁, ⟨D.map u₁ ≫ gU₀, hStage i₁, iso₁⟩, rfl, TwoFiberPoint.ext hfst (hzsnd i₁) ?_⟩
  change pullHom iso₁.hom (c.π.app i₁) (c.π.app i₁ ≫ D.map u₁ ≫ gU₀) (c.π.app i₁ ≫ hStage i₁) =
    eqToHom _ ≫ z.iso.hom ≫ eqToHom _
  have hφ_eq : z.iso.hom = eU₀.inv ≫ φ_lim ≫ eT₀.hom := by simp [φ_lim]
  rw [hφ_eq, ← hφ₁]
  dsimp only [pullHom, iso₁, Iso.trans_hom, asIso_hom, eU₀, eT₀, mcIso,
    Cat.Hom.toNatIso, Iso.app_hom, Iso.app_inv, Iso.symm_hom, Iso.symm_inv]
  rw [mapComp'_hom_eq_of_eq u (D.map u₁ ≫ gU₀) (c.π.app i₁) hfst rfl,
    mapComp'_inv_eq_of_eq t (hStage i₁) (c.π.app i₁) (hzsnd i₁) rfl]
  simp only [Functor.map_comp, Category.assoc]
  rw [𝒳.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc
      gU₀.op.toLoc (D.map u₁).op.toLoc (c.π.app i₁).op.toLoc (D.map u₁ ≫ gU₀).op.toLoc
      (c.π.app i₀).op.toLoc z.fst.op.toLoc rfl
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, c.w u₁])
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hfst]),
    𝒳.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app_assoc
      (hStage i₀).op.toLoc (D.map u₁).op.toLoc (c.π.app i₁).op.toLoc (hStage i₁).op.toLoc
      (c.π.app i₀).op.toLoc z.snd.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hNat u₁])
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, c.w u₁])
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hzsnd i₁])]

private lemma finitePresentation_appLE_of_isLimitPreservingStack {𝒳 : SchPseudofunctor.{u}}
    [IsInGroupoids 𝒳] [IsLimitPreservingStack 𝒳] {U T W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {t : 𝒳.obj (.mk (op T))}
    [LocallyOfFinitePresentation (terminal.from U)]
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t) (ha : Spaces.EtaleAtlas a)
    {UT : T.Opens} (hU : IsAffineOpen UT) {V : W.Opens} (hV : IsAffineOpen V)
    (e : V ≤ yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t) ⁻¹ᵁ UT) :
    ((yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)).appLE UT V e).hom.FinitePresentation := by
  let p : W ⟶ T := yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)
  let _ : Algebra Γ(T, UT) Γ(W, V) := (p.appLE UT V e).hom.toAlgebra
  refine algebra_finitePresentation_of_filteredColimit_factor fun {J _ _} F α c hc φ hα ↦ ?_
  let D : Jᵒᵖ ⥤ Scheme.{u} := F.op ⋙ Scheme.Spec
  let cS : Cone D := Scheme.Spec.mapCone c.op
  have hcS : IsLimit cS := isLimitOfPreserves Scheme.Spec hc.op
  have : ∀ i : Jᵒᵖ, IsAffine (D.obj i) := fun i ↦
    inferInstanceAs (IsAffine (Spec (F.obj i.unop)))
  let hStage (i : Jᵒᵖ) : D.obj i ⟶ T := Spec.map (α.app i.unop) ≫ hU.fromSpec
  have hNat : ∀ {i j : Jᵒᵖ} (f : i ⟶ j), D.map f ≫ hStage j = hStage i := by
    intro i j f
    change Spec.map (F.map f.unop) ≫ Spec.map (α.app j.unop) ≫ hU.fromSpec =
      Spec.map (α.app i.unop) ≫ hU.fromSpec
    rw [← Category.assoc, ← Spec.map_comp]
    have h := α.naturality f.unop
    dsimp at h; rw [Category.id_comp] at h; rw [h]
  have halg : CommRingCat.ofHom (algebraMap Γ(T, UT) Γ(W, V)) = p.appLE UT V e :=
    CommRingCat.hom_ext rfl
  let gW : cS.pt ⟶ W := Spec.map φ ≫ hV.fromSpec
  let z : TwoFiberPoint 𝒳 u t cS.pt := a.app (op cS.pt) gW
  have hzsnd : ∀ i : Jᵒᵖ, cS.π.app i ≫ hStage i = z.snd := by
    intro i
    rw [twoFiber_app_snd a gW]
    change Spec.map (c.ι.app i.unop) ≫ Spec.map (α.app i.unop) ≫ hU.fromSpec =
      (Spec.map φ ≫ hV.fromSpec) ≫ p
    rw [← Category.assoc, ← Spec.map_comp, hα i.unop, halg, Spec.map_comp, Category.assoc,
      hU.SpecMap_appLE_fromSpec p hV e, Category.assoc]
  obtain ⟨i₁, z₁, hz₁_snd, hz₁_eq⟩ := descend_twoFiberPoint u t D cS hcS hStage hNat z hzsnd
  let gz₁ : yoneda.obj (D.obj i₁) ⟶ twoFiberPresheaf 𝒳 u t :=
    (yonedaEquiv (F := twoFiberPresheaf 𝒳 u t)).symm z₁
  let P : Scheme.{u} := ha.relativelyRepresentable.pullback gz₁
  let fstP : P ⟶ W := ha.relativelyRepresentable.fst' gz₁
  let sndP : P ⟶ D.obj i₁ := ha.relativelyRepresentable.snd gz₁
  have : Etale sndP := ha.etale_snd gz₁
  have hcomm : yoneda.map gW ≫ a = yoneda.map (cS.π.app i₁) ≫ gz₁ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, ← yonedaEquiv_naturality]
    change a.app (op cS.pt) (𝟙 _ ≫ gW) =
      (twoFiberPresheaf 𝒳 u t).map (cS.π.app i₁).op (yonedaEquiv gz₁)
    rw [Category.id_comp, show yonedaEquiv gz₁ = z₁ from Equiv.apply_symm_apply _ _]
    exact hz₁_eq.symm
  let s : cS.pt ⟶ P := ha.relativelyRepresentable.lift' gW (cS.π.app i₁) hcomm
  have hs_fst : s ≫ fstP = gW := ha.relativelyRepresentable.lift'_fst gW (cS.π.app i₁) hcomm
  have hs_snd : s ≫ sndP = cS.π.app i₁ :=
    ha.relativelyRepresentable.lift'_snd gW (cS.π.app i₁) hcomm
  obtain ⟨u₂, s₂Over, hs₂Over⟩ := Types.jointly_surjective_of_isColimit
    (isColimitYonedaOverPostLocal D hcS i₁ sndP) (Over.homMk s hs_snd)
  let i₂ : Jᵒᵖ := u₂.unop.left
  let f₂₁ : i₂ ⟶ i₁ := u₂.unop.hom
  let s₂ : D.obj i₂ ⟶ P := s₂Over.left
  have hs₂_snd : s₂ ≫ sndP = D.map f₂₁ := Over.w s₂Over
  have hs₂_lim : cS.π.app i₂ ≫ s₂ = s := congrArg CommaMorphism.left hs₂Over
  let gW₂ : D.obj i₂ ⟶ W := s₂ ≫ fstP
  have hgW₂_lim : cS.π.app i₂ ≫ gW₂ = gW := by rw [← Category.assoc, hs₂_lim, hs_fst]
  have hgW₂_p : gW₂ ≫ p = hStage i₂ := by
    rw [Category.assoc, etaleAtlas_pullback_fst_comp_proj ha z₁, ← Category.assoc, hs₂_snd,
      hz₁_snd, hNat f₂₁]
  have hpreTop : cS.π.app i₂ ⁻¹ᵁ (gW₂ ⁻¹ᵁ V) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, hgW₂_lim, eq_top_iff]
    intro x _; change gW.base x ∈ (V : Set W); rw [← hV.range_fromSpec]
    exact ⟨(Spec.map φ).base x, rfl⟩
  obtain ⟨i₃, f₃₂, hf₃₂⟩ := exists_map_eq_top D cS hcS (gW₂ ⁻¹ᵁ V) hpreTop
  let gW₃ : D.obj i₃ ⟶ W := D.map f₃₂ ≫ gW₂
  have hsub : Set.range gW₃ ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨x, rfl⟩; rw [hV.range_fromSpec]
    have hx : x ∈ D.map f₃₂ ⁻¹ᵁ (gW₂ ⁻¹ᵁ V) := hf₃₂.symm ▸ Set.mem_univ x; exact hx
  let gV₃ : D.obj i₃ ⟶ Spec Γ(W, V) := IsOpenImmersion.lift hV.fromSpec gW₃ hsub
  have hgV₃_fac : gV₃ ≫ hV.fromSpec = gW₃ := IsOpenImmersion.lift_fac hV.fromSpec gW₃ hsub
  let ψ : Γ(W, V) ⟶ F.obj i₃.unop := Spec.preimage gV₃
  have hψ_spec : Spec.map ψ = gV₃ := Spec.map_preimage gV₃
  refine ⟨i₃.unop, ψ, ?_, ?_⟩
  · apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, halg, Spec.map_comp, Category.assoc,
      hU.SpecMap_appLE_fromSpec p hV e, hψ_spec, reassoc_of% hgV₃_fac]
    change (D.map f₃₂ ≫ gW₂) ≫ p = hStage i₃; rw [Category.assoc, hgW₂_p, hNat f₃₂]
  · apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Category.assoc, hψ_spec, hgV₃_fac]
    change cS.π.app i₃ ≫ D.map f₃₂ ≫ gW₂ = gW; rw [← Category.assoc, cS.w f₃₂, hgW₂_lim]

/-- If `𝒳 : SchPseudofunctor.{u}` is a limit-preserving groupoid-valued scheme pseudofunctor,
`U` has `LocallyOfFinitePresentation (terminal.from U)`, and `u ∈ 𝒳(U)` is formally smooth, then
for every `t ∈ 𝒳(T)` and every étale atlas `a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t`, the
projection `yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t) : W ⟶ T` is smooth. -/
theorem smooth_proj_of_isStackFormallySmooth {𝒳 : SchPseudofunctor.{u}}
    [IsInGroupoids 𝒳] [IsLimitPreservingStack 𝒳] {U T W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {t : 𝒳.obj (.mk (op T))}
    [LocallyOfFinitePresentation (terminal.from U)]
    (hu : IsStackFormallySmooth 𝒳 u)
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t) (ha : Spaces.EtaleAtlas a) :
    Smooth (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)) where
  smooth_appLE {_} hU {_} hV e := by
    rw [RingHom.Smooth, Algebra.smooth_iff]
    exact ⟨formallySmooth_appLE_of_isStackFormallySmooth hu a ha hU hV e,
      finitePresentation_appLE_of_isLimitPreservingStack a ha hU hV e⟩

end Stage4B

/-! ### 4. Stage 5A: Empty-Scheme Rigidity and Gluing on Disjoint Unions -/

section Stage5Gluing

private lemma ofArrows_mem_fppf_of_etale {S : Scheme.{u}} {ι : Type u} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) [∀ i, Etale (f i)] (hsurj : ∀ s : S, ∃ (i : ι) (x : X i), f i x = s) :
    Sieve.ofArrows X f ∈ Scheme.fppfTopology S := by
  have hmem : Presieve.ofArrows X f ∈ (Scheme.precoverage @Etale) S :=
    (Scheme.ofArrows_mem_precoverage_iff @Etale).mpr ⟨hsurj, fun i ↦ inferInstance⟩
  exact Scheme.etaleTopology_le_fppfTopology S
    (by simpa only [Sieve.ofArrows] using Precoverage.generate_mem_toGrothendieck hmem)

private lemma exists_unique_hom_of_isEmpty {𝒳 : SchPseudofunctor.{u}}
    (hStack : SatisfiesArtinStackAxiom 𝒳) {Y : Scheme.{u}} [IsEmpty Y]
    (a b : 𝒳.obj (.mk (op Y))) : Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b) := by
  have : ∀ i : PEmpty.{u + 1}, Etale (i.elim : i.elim ⟶ Y) := fun i ↦ i.elim
  have hbot : Sieve.ofArrows (fun i : PEmpty.{u + 1} ↦ i.elim)
      (fun i : PEmpty.{u + 1} ↦ i.elim) ∈ Scheme.fppfTopology Y :=
    ofArrows_mem_fppf_of_etale (fun i : PEmpty.{u + 1} ↦ i.elim) (fun y ↦ isEmptyElim y)
  have : 𝒳.IsStack Scheme.fppfTopology := hStack.1
  let ff := 𝒳.fullyFaithfulToDescentData (fun i : PEmpty.{u + 1} ↦ i.elim) hbot
  refine ⟨⟨ff.preimage { hom i := i.elim, comm _ _ i₁ _ _ _ _ _ := i₁.elim }⟩, ⟨fun φ₁ φ₂ ↦ ?_⟩⟩
  exact ff.map_injective (Pseudofunctor.DescentData.hom_ext fun i ↦ i.elim)

/-- Gluing a family of stack objects `u_i ∈ 𝒳(U_i)` over a `u`-small coproduct `U = ∐ U_i`. -/
private lemma exists_glue_on_sigma {𝒳 : SchPseudofunctor.{u}}
    (hStack : SatisfiesArtinStackAxiom 𝒳) {ι : Type u} (Ui : ι → Scheme.{u})
    (ui : ∀ i, 𝒳.obj (.mk (op (Ui i)))) :
    ∃ (u : 𝒳.obj (.mk (op (∐ Ui)))),
      Nonempty (∀ i, (𝒳.map (Sigma.ι Ui i).op.toLoc).toFunctor.obj u ≅ ui i) := by
  classical
  have : 𝒳.IsStack Scheme.fppfTopology := hStack.1
  have hmem : Sieve.ofArrows Ui (Sigma.ι Ui) ∈ Scheme.fppfTopology (∐ Ui) :=
    ofArrows_mem_fppf_of_etale (Sigma.ι Ui) (fun x ↦ (sigmaOpenCover Ui).exists_eq x)
  let D : 𝒳.DescentData (Sigma.ι Ui) :=
    { obj := ui
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        if h : i₁ = i₂ then
          eqToHom (by
            subst h
            have h12 : f₁ = f₂ := (cancel_mono (Sigma.ι Ui i₁)).mp (hf₁.trans hf₂.symm)
            rw [h12])
        else
          have : IsEmpty Y := isEmpty_of_commSq_sigmaι_of_ne ⟨hf₁.trans hf₂.symm⟩ h
          (exists_unique_hom_of_isEmpty hStack _ _).1.some
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        by_cases h : i₁ = i₂
        · subst h
          have h12 : f₁ = f₂ := (cancel_mono (Sigma.ι Ui i₁)).mp (hf₁.trans hf₂.symm)
          have hg12 : gf₁ = gf₂ := by rw [← hgf₁, ← hgf₂, h12]
          subst h12; subst hg12
          simp only [dite_eq_left rfl, eqToHom_refl]
          dsimp only [pullHom]
          rw [CategoryTheory.Functor.map_id]
          change (𝒳.mapComp' _ _ _ _).hom.toNatTrans.app _ ≫
            (𝟙 _ ≫ (𝒳.mapComp' _ _ _ _).inv.toNatTrans.app _) = _
          rw [Category.id_comp, ← Cat.Hom₂.comp_app, Iso.hom_inv_id, Cat.Hom₂.id_app]
        · have hcomm : gf₁ ≫ Sigma.ι Ui i₁ = gf₂ ≫ Sigma.ι Ui i₂ := by
            rw [← hgf₁, ← hgf₂, Category.assoc, Category.assoc, hf₁, hf₂]
          have : IsEmpty Y' := isEmpty_of_commSq_sigmaι_of_ne ⟨hcomm⟩ h
          exact (exists_unique_hom_of_isEmpty hStack _ _).2.elim _ _
      hom_self Y q i g hg := by simp only [dite_eq_left rfl, eqToHom_refl]
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
        by_cases h12 : i₁ = i₂
        · subst h12
          by_cases h23 : i₁ = i₃
          · subst h23
            have h12' : f₁ = f₂ := (cancel_mono (Sigma.ι Ui i₁)).mp (hf₁.trans hf₂.symm)
            have h23' : f₂ = f₃ := (cancel_mono (Sigma.ι Ui i₁)).mp (hf₂.trans hf₃.symm)
            subst h12'; subst h23'
            simp only [dite_eq_left rfl, eqToHom_refl, Category.id_comp]
          · have : IsEmpty Y := isEmpty_of_commSq_sigmaι_of_ne ⟨hf₂.trans hf₃.symm⟩ h23
            exact (exists_unique_hom_of_isEmpty hStack _ _).2.elim _ _
        · have : IsEmpty Y := isEmpty_of_commSq_sigmaι_of_ne ⟨hf₁.trans hf₂.symm⟩ h12
          exact (exists_unique_hom_of_isEmpty hStack _ _).2.elim _ _ }
  have : (𝒳.toDescentData (Sigma.ι Ui)).IsEquivalence :=
    𝒳.isEquivalence_toDescentData (Sigma.ι Ui) hmem
  let u : 𝒳.obj (.mk (op (∐ Ui))) := (𝒳.toDescentData (Sigma.ι Ui)).objPreimage D
  let eD : (𝒳.toDescentData (Sigma.ι Ui)).obj u ≅ D :=
    (𝒳.toDescentData (Sigma.ι Ui)).objObjPreimageIso D
  refine ⟨u, ⟨fun i ↦
    { hom := eD.hom.hom i
      inv := eD.inv.hom i
      hom_inv_id := congrArg (fun φ : (𝒳.toDescentData (Sigma.ι Ui)).obj u ⟶ _ ↦ φ.hom i)
        eD.hom_inv_id
      inv_hom_id := congrArg (fun φ : D ⟶ D ↦ φ.hom i) eD.inv_hom_id }⟩⟩

private lemma isLocalization_away_map_sqZero {A' A : CommRingCat.{u}} (π : A' ⟶ A)
    (hsurj : Function.Surjective π.hom) (hsq : RingHom.ker π.hom ^ 2 = ⊥) (e : A') :
    let πe : CommRingCat.of (Localization.Away e) ⟶ CommRingCat.of (Localization.Away (π.hom e)) :=
      CommRingCat.ofHom (IsLocalization.Away.map (Localization.Away e)
        (Localization.Away (π.hom e)) π.hom e)
    Function.Surjective πe.hom ∧ RingHom.ker πe.hom ^ 2 = ⊥ := by
  intro πe
  refine ⟨?_, ?_⟩
  · rw [show πe.hom = IsLocalization.Away.map (Localization.Away e)
      (Localization.Away (π.hom e)) π.hom e from rfl,
      IsLocalization.Away.map_surjective_iff]
    intro a; obtain ⟨b, hb⟩ := hsurj a; exact ⟨b, 0, by simp [hb]⟩
  · rw [pow_two, ← le_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_bot]
    obtain ⟨⟨a, ⟨_, ⟨m, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers e) x
    obtain ⟨⟨b, ⟨_, ⟨n, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers e) y
    have hker : ∀ (c : A') (r : ℕ),
        IsLocalization.mk' (Localization.Away e) c
          (⟨e ^ r, ⟨r, rfl⟩⟩ : Submonoid.powers e) ∈ RingHom.ker πe.hom →
        ∃ k : ℕ, π.hom (e ^ k * c) = 0 := by
      intro c r hc
      rw [RingHom.mem_ker] at hc
      change IsLocalization.map (T := Submonoid.powers (π.hom e))
        (Localization.Away (π.hom e)) π.hom (Submonoid.powers_le.mpr (Submonoid.mem_powers _))
        (IsLocalization.mk' (Localization.Away e) c
          (⟨e ^ r, ⟨r, rfl⟩⟩ : Submonoid.powers e)) = 0 at hc
      rw [IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hc
      obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ := hc
      exact ⟨k, by simpa only [map_mul, map_pow] using hk⟩
    obtain ⟨k, hk⟩ := hker a m hx
    obtain ⟨l, hl⟩ := hker b n hy
    have hmul : (e ^ k * a) * (e ^ l * b) = 0 := by
      rw [pow_two, ← le_bot_iff, Ideal.mul_le] at hsq
      exact Ideal.mem_bot.mp (hsq (e ^ k * a) hk (e ^ l * b) hl)
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨e ^ (k + l), ⟨k + l, rfl⟩⟩, ?_⟩
    calc e ^ (k + l) * (a * b) = (e ^ k * a) * (e ^ l * b) := by rw [pow_add]; ring
      _ = 0 := hmul

/-- Formal smoothness of a glued object `u ∈ 𝒳(∐ U_i)` from formal smoothness of each `u_i`. -/
private lemma isStackFormallySmooth_of_sigma {𝒳 : SchPseudofunctor.{u}}
    (hStack : SatisfiesArtinStackAxiom 𝒳) {ι : Type u} (Ui : ι → Scheme.{u})
    (ui : ∀ i, 𝒳.obj (.mk (op (Ui i)))) (hui : ∀ i, IsStackFormallySmooth 𝒳 (ui i))
    (u : 𝒳.obj (.mk (op (∐ Ui))))
    (eU : ∀ i, (𝒳.map (Sigma.ι Ui i).op.toLoc).toFunctor.obj u ≅ ui i) :
    IsStackFormallySmooth 𝒳 u := by
  classical
  have : 𝒳.IsStack Scheme.fppfTopology := hStack.1
  intro A' A π hsurj hsq g y' α
  have : IsFirstOrderThickening (Spec.map π) :=
    isFirstOrderThickening_specMap_of_sqZero π hsurj hsq
  have hHomeo : IsHomeomorph (Spec.map π).base :=
    IsUniversalHomeomorphism.isHomeomorph (Spec.map π)
  let O (i : ι) : Set (Spec A) := g.base ⁻¹' Set.range (Sigma.ι Ui i).base
  have hOopen : ∀ i, IsOpen (O i) := fun i ↦
    (Sigma.ι Ui i).isOpenEmbedding.isOpen_range.preimage g.continuous
  have hOdisj : ∀ {i₁ i₂ : ι}, i₁ ≠ i₂ → Disjoint (O i₁) (O i₂) := fun hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      eq_bot_iff.mp (disjoint_iff.mp (disjoint_opensRange_sigmaι Ui _ _ hne))
        (show g.base x ∈ _ ⊓ _ from ⟨hx₁, hx₂⟩)
  have hOcov : ∀ x : Spec A, ∃ i : ι, x ∈ O i := fun x ↦ by
    obtain ⟨i, y, hy⟩ := (sigmaOpenCover Ui).exists_eq (g.base x)
    exact ⟨i, y, hy⟩
  have hOclopen : ∀ i, IsClopen (O i) := fun i ↦ by
    refine ⟨?_, hOopen i⟩
    rw [← isOpen_compl_iff]
    have hcompl : (O i)ᶜ = ⋃ (j : ι) (_ : j ≠ i), O j := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      refine ⟨fun hni ↦ ?_, fun ⟨j, hji, hxj⟩ hxi ↦
        Set.disjoint_left.mp (hOdisj hji) hxj hxi⟩
      obtain ⟨j, hxj⟩ := hOcov x
      exact ⟨j, fun hji ↦ hni (hji ▸ hxj), hxj⟩
    rw [hcompl]
    exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hOopen j
  let W' (i : ι) : Set (Spec A') := (Spec.map π).base '' O i
  have hW'clopen : ∀ i, IsClopen (W' i) := fun i ↦
    ⟨hHomeo.isClosedMap _ (hOclopen i).1, hHomeo.isOpenMap _ (hOclopen i).2⟩
  choose e' _ he' using fun i ↦ PrimeSpectrum.isClopen_iff.mp (hW'clopen i)
  let R' (i : ι) : CommRingCat.{u} := CommRingCat.of (Localization.Away (e' i))
  let R (i : ι) : CommRingCat.{u} := CommRingCat.of (Localization.Away (π.hom (e' i)))
  let j' (i : ι) : Spec (R' i) ⟶ Spec A' :=
    Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (e' i))))
  let j (i : ι) : Spec (R i) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (π.hom (e' i)))))
  let πi (i : ι) : R' i ⟶ R i :=
    CommRingCat.ofHom (IsLocalization.Away.map (Localization.Away (e' i))
      (Localization.Away (π.hom (e' i))) π.hom (e' i))
  have : ∀ i, IsOpenImmersion (j' i) := fun i ↦
    Scheme.isOpenImmersion_SpecMap_localizationAway (e' i)
  have : ∀ i, IsOpenImmersion (j i) := fun i ↦
    Scheme.isOpenImmersion_SpecMap_localizationAway (π.hom (e' i))
  have hsq_loc : ∀ i, Spec.map (πi i) ≫ j' i = j i ≫ Spec.map π := fun i ↦ by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext <| RingHom.ext fun a ↦ by
      change IsLocalization.map (T := Submonoid.powers (π.hom (e' i)))
        (Localization.Away (π.hom (e' i))) π.hom (Submonoid.powers_le.mpr (Submonoid.mem_powers _))
        (algebraMap A' (Localization.Away (e' i)) a) =
        algebraMap A (Localization.Away (π.hom (e' i))) (π.hom a)
      exact IsLocalization.map_eq _ a
  have hj'_range : ∀ i, Set.range (j' i).base = W' i := fun i ↦ by
    rw [he' i]
    exact PrimeSpectrum.localization_away_comap_range (Localization.Away (e' i)) (e' i)
  have hj_range : ∀ i, Set.range (j i).base = O i := fun i ↦ by
    ext x
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (π.hom (e' i))))) ↔
      x ∈ O i
    rw [PrimeSpectrum.localization_away_comap_range
      (Localization.Away (π.hom (e' i))) (π.hom (e' i))]
    have hmem : e' i ∉ ((Spec.map π).base x).asIdeal ↔ (Spec.map π).base x ∈ W' i := by
      rw [he' i]; rfl
    calc x ∈ PrimeSpectrum.basicOpen (π.hom (e' i))
        ↔ e' i ∉ ((Spec.map π).base x).asIdeal := Iff.rfl
      _ ↔ (Spec.map π).base x ∈ W' i := hmem
      _ ↔ x ∈ O i := ⟨fun ⟨y, hyO, hyx⟩ ↦ (hHomeo.injective hyx) ▸ hyO, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hj'_disj : ∀ {i₁ i₂ : ι}, i₁ ≠ i₂ →
      Disjoint (Set.range (j' i₁).base) (Set.range (j' i₂).base) := by
    intro i₁ i₂ hne
    rw [hj'_range, hj'_range, Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx12⟩
    exact Set.disjoint_left.mp (hOdisj hne) hx₁ ((hHomeo.injective hx12) ▸ hx₂)
  have hj'_cov : ∀ x : Spec A', ∃ (i : ι) (z : Spec (R' i)), (j' i).base z = x := fun x ↦ by
    obtain ⟨y, rfl⟩ := hHomeo.surjective x
    obtain ⟨i, hyO⟩ := hOcov y
    obtain ⟨z, hz⟩ : (Spec.map π).base y ∈ Set.range (j' i).base := by
      rw [hj'_range]; exact ⟨y, hyO, rfl⟩
    exact ⟨i, z, hz⟩
  have hj_cov : ∀ x : Spec A, ∃ (i : ι) (z : Spec (R i)), (j i).base z = x := fun x ↦ by
    obtain ⟨i, hxO⟩ := hOcov x
    obtain ⟨z, hz⟩ : x ∈ Set.range (j i).base := by rw [hj_range]; exact hxO
    exact ⟨i, z, hz⟩
  have hsub_gi : ∀ i, Set.range (j i ≫ g).base ⊆ Set.range (Sigma.ι Ui i).base := by
    intro i; rintro _ ⟨x, rfl⟩
    have hx : (j i).base x ∈ O i := by rw [← hj_range i]; exact ⟨x, rfl⟩
    exact hx
  let gi (i : ι) : Spec (R i) ⟶ Ui i := IsOpenImmersion.lift (Sigma.ι Ui i) (j i ≫ g) (hsub_gi i)
  have hgi : ∀ i, gi i ≫ Sigma.ι Ui i = j i ≫ g := fun i ↦
    IsOpenImmersion.lift_fac (Sigma.ι Ui i) (j i ≫ g) (hsub_gi i)
  let y'i (i : ι) : 𝒳.obj (.mk (op (Spec (R' i)))) := (𝒳.map (j' i).op.toLoc).toFunctor.obj y'
  let αi (i : ι) : (𝒳.map (gi i).op.toLoc).toFunctor.obj (ui i) ≅
      (𝒳.map (Spec.map (πi i)).op.toLoc).toFunctor.obj (y'i i) :=
    ((𝒳.map (gi i).op.toLoc).toFunctor.mapIso (eU i).symm) ≪≫
    (mcIso u (Sigma.ι Ui i) (gi i) (j i ≫ g) (hgi i)).symm ≪≫
    mcIso u g (j i) (j i ≫ g) rfl ≪≫
    ((𝒳.map (j i).op.toLoc).toFunctor.mapIso α) ≪≫
    (mcIso y' (Spec.map π) (j i) (j i ≫ Spec.map π) rfl).symm ≪≫
    mcIso y' (j' i) (Spec.map (πi i)) (j i ≫ Spec.map π) (hsq_loc i)
  have hloc_lift : ∀ i, ∃ (g'i : Spec (R' i) ⟶ Ui i) (hg'i : Spec.map (πi i) ≫ g'i = gi i)
      (βi : (𝒳.map g'i.op.toLoc).toFunctor.obj (ui i) ≅ y'i i),
      (mcIso (ui i) g'i (Spec.map (πi i)) (gi i) hg'i).hom ≫
        (𝒳.map (Spec.map (πi i)).op.toLoc).toFunctor.map βi.hom = (αi i).hom := fun i ↦ by
    have hπi := isLocalization_away_map_sqZero π hsurj hsq (e' i)
    exact hui i (πi i) hπi.1 hπi.2 (gi i) (y'i i) (αi i)
  choose g'i hg'i βi hβi using hloc_lift
  let 𝒰' : (Spec A').OpenCover :=
    { I₀ := ι, X i := Spec (R' i), f i := j' i
      mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨hj'_cov, fun _ ↦ inferInstance⟩ }
  let 𝒰 : (Spec A).OpenCover :=
    { I₀ := ι, X i := Spec (R i), f i := j i
      mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨hj_cov, fun _ ↦ inferInstance⟩ }
  have hglue_compat : ∀ i₁ i₂,
      pullback.fst (𝒰'.f i₁) (𝒰'.f i₂) ≫ (g'i i₁ ≫ Sigma.ι Ui i₁) =
        pullback.snd (𝒰'.f i₁) (𝒰'.f i₂) ≫ (g'i i₂ ≫ Sigma.ι Ui i₂) := by
    intro i₁ i₂
    by_cases h : i₁ = i₂
    · subst h
      rw [(cancel_mono (j' i₁)).mp (pullback.condition (f := 𝒰'.f i₁) (g := 𝒰'.f i₁))]
    · have hempty : IsEmpty ↥(pullback (𝒰'.f i₁) (𝒰'.f i₂)) := ⟨fun z ↦
        Set.disjoint_left.mp (hj'_disj h)
          ⟨(pullback.fst (𝒰'.f i₁) (𝒰'.f i₂)).base z, rfl⟩
          ⟨(pullback.snd (𝒰'.f i₁) (𝒰'.f i₂)).base z, by
            rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
            exact congrArg (fun k : _ ⟶ Spec A' ↦ k.base z) pullback.condition.symm⟩⟩
      exact (_root_.AlgebraicGeometry.isInitial_iff_isEmpty.mpr hempty).some.hom_ext _ _
  let g' : Spec A' ⟶ ∐ Ui := 𝒰'.glueMorphisms (fun i ↦ g'i i ≫ Sigma.ι Ui i) hglue_compat
  have hg'_loc : ∀ i, j' i ≫ g' = g'i i ≫ Sigma.ι Ui i := fun i ↦
    𝒰'.ι_glueMorphisms (fun i ↦ g'i i ≫ Sigma.ι Ui i) hglue_compat i
  have hg' : Spec.map π ≫ g' = g := by
    refine 𝒰.hom_ext _ _ fun i ↦ ?_
    change j i ≫ Spec.map π ≫ g' = j i ≫ g
    rw [← Category.assoc, ← hsq_loc i, Category.assoc, hg'_loc i, ← Category.assoc, hg'i i, hgi i]
  let β'i (i : ι) : (𝒳.map (j' i).op.toLoc).toFunctor.obj ((𝒳.map g'.op.toLoc).toFunctor.obj u) ≅
      (𝒳.map (j' i).op.toLoc).toFunctor.obj y' :=
    (mcIso u g' (j' i) (j' i ≫ g') rfl).symm ≪≫
    mcIso u (Sigma.ι Ui i) (g'i i) (j' i ≫ g') (hg'_loc i).symm ≪≫
    ((𝒳.map (g'i i).op.toLoc).toFunctor.mapIso (eU i)) ≪≫
    βi i
  have hmem' : Sieve.ofArrows (fun i ↦ Spec (R' i)) j' ∈ Scheme.fppfTopology (Spec A') :=
    ofArrows_mem_fppf_of_etale j' hj'_cov
  have hmem : Sieve.ofArrows (fun i ↦ Spec (R i)) j ∈ Scheme.fppfTopology (Spec A) :=
    ofArrows_mem_fppf_of_etale j hj_cov
  let Dβ : (𝒳.toDescentData j').obj ((𝒳.map g'.op.toLoc).toFunctor.obj u) ≅
      (𝒳.toDescentData j').obj y' :=
    Pseudofunctor.DescentData.isoMk β'i (fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
      by_cases h : i₁ = i₂
      · subst h
        have h12 : f₁ = f₂ := (cancel_mono (j' i₁)).mp (hf₁.trans hf₂.symm)
        subst h12
        rw [((𝒳.toDescentData j').obj y').hom_self q f₁ hf₁,
          ((𝒳.toDescentData j').obj ((𝒳.map g'.op.toLoc).toFunctor.obj u)).hom_self q f₁ hf₁,
          Category.comp_id, Category.id_comp]
      · have hempty : IsEmpty Y := ⟨fun y ↦
          Set.disjoint_left.mp (hj'_disj h)
            ⟨f₁.base y, by rw [← Scheme.Hom.comp_apply, hf₁]⟩
            ⟨f₂.base y, by rw [← Scheme.Hom.comp_apply, hf₂]⟩⟩
        exact (exists_unique_hom_of_isEmpty hStack _ _).2.elim _ _)
  let ff' := 𝒳.fullyFaithfulToDescentData j' hmem'
  let β : (𝒳.map g'.op.toLoc).toFunctor.obj u ≅ y' := ff'.preimageIso Dβ
  have hβ_app : ∀ i, (𝒳.map (j' i).op.toLoc).toFunctor.map β.hom = (β'i i).hom := fun i ↦
    congrArg (fun φ : (𝒳.toDescentData j').obj _ ⟶ _ ↦ φ.hom i) (ff'.map_preimage Dβ.hom)
  refine ⟨g', hg', β, ?_⟩
  apply (𝒳.fullyFaithfulToDescentData j hmem).map_injective
  refine Pseudofunctor.DescentData.hom_ext fun i ↦ ?_
  change (𝒳.map (j i).op.toLoc).toFunctor.map
      ((mcIso u g' (Spec.map π) g hg').hom ≫ (𝒳.map (Spec.map π).op.toLoc).toFunctor.map β.hom) =
      (𝒳.map (j i).op.toLoc).toFunctor.map α.hom
  have hβi_eq := hβi i
  have hβi_from_β' : βi i =
      ((𝒳.map (g'i i).op.toLoc).toFunctor.mapIso (eU i).symm) ≪≫
      (mcIso u (Sigma.ι Ui i) (g'i i) (j' i ≫ g') (hg'_loc i).symm).symm ≪≫
      mcIso u g' (j' i) (j' i ≫ g') rfl ≪≫ β'i i := by
    ext1
    dsimp only [β'i, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [show βi i = _ from hβi_from_β'] at hβi_eq
  have hnat_eU :
      (mcIso (ui i) (g'i i) (Spec.map (πi i)) (gi i) (hg'i i)).hom ≫
      (𝒳.map (Spec.map (πi i)).op.toLoc).toFunctor.map
        ((𝒳.map (g'i i).op.toLoc).toFunctor.map (eU i).inv) =
      (𝒳.map (gi i).op.toLoc).toFunctor.map (eU i).inv ≫
      (mcIso ((𝒳.map (Sigma.ι Ui i).op.toLoc).toFunctor.obj u)
        (g'i i) (Spec.map (πi i)) (gi i) (hg'i i)).hom :=
    ((𝒳.mapComp' (g'i i).op.toLoc (Spec.map (πi i)).op.toLoc (gi i).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'i i])).hom.toNatTrans.naturality
        (eU i).inv).symm
  dsimp only [αi, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom] at hβi_eq
  simp only [Functor.map_comp] at hβi_eq
  rw [← hβ_app i, ← Category.assoc, hnat_eU, Category.assoc] at hβi_eq
  have h1 := (cancel_epi ((𝒳.map (gi i).op.toLoc).toFunctor.map (eU i).inv)).mp hβi_eq
  have h2 := congrArg ((mcIso u (Sigma.ι Ui i) (gi i) (j i ≫ g) (hgi i)).hom ≫ ·) h1
  simp only [Iso.hom_inv_id_assoc] at h2
  have hpent₁ :
      (mcIso u (Sigma.ι Ui i) (gi i) (j i ≫ g) (hgi i)).hom ≫
      (mcIso ((𝒳.map (Sigma.ι Ui i).op.toLoc).toFunctor.obj u)
        (g'i i) (Spec.map (πi i)) (gi i) (hg'i i)).hom ≫
      (𝒳.map (Spec.map (πi i)).op.toLoc).toFunctor.map
        (mcIso u (Sigma.ι Ui i) (g'i i) (j' i ≫ g') (hg'_loc i).symm).inv =
      (mcIso u (j' i ≫ g') (Spec.map (πi i)) (j i ≫ g)
        (by rw [← Category.assoc, hsq_loc i, Category.assoc, hg'])).hom := by
    dsimp only [mcIso, Cat.Hom.toNatIso, Iso.app_hom, Iso.app_inv]
    rw [← Category.assoc, 𝒳.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app
      (Sigma.ι Ui i).op.toLoc (g'i i).op.toLoc (Spec.map (πi i)).op.toLoc
      (j' i ≫ g').op.toLoc (gi i).op.toLoc (j i ≫ g).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'_loc i])
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'i i])
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hgi i]),
      Category.assoc, ← Functor.map_comp, ← Cat.Hom₂.comp_app, Iso.hom_inv_id,
      Cat.Hom₂.id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  have hpent₂ :
      (mcIso u (j' i ≫ g') (Spec.map (πi i)) (j i ≫ g)
        (by rw [← Category.assoc, hsq_loc i, Category.assoc, hg'])).hom ≫
      (𝒳.map (Spec.map (πi i)).op.toLoc).toFunctor.map (mcIso u g' (j' i) (j' i ≫ g') rfl).hom =
      (mcIso u g (j i) (j i ≫ g) rfl).hom ≫
      (𝒳.map (j i).op.toLoc).toFunctor.map (mcIso u g' (Spec.map π) g hg').hom ≫
      (mcIso ((𝒳.map g'.op.toLoc).toFunctor.obj u) (Spec.map π) (j i) (j i ≫ Spec.map π) rfl).inv ≫
      (mcIso ((𝒳.map g'.op.toLoc).toFunctor.obj u) (j' i) (Spec.map (πi i))
        (j i ≫ Spec.map π) (hsq_loc i)).hom := by
    dsimp only [mcIso, Cat.Hom.toNatIso, Iso.app_hom, Iso.app_inv]
    rw [← 𝒳.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app
      g'.op.toLoc (j' i).op.toLoc (Spec.map (πi i)).op.toLoc
      (j' i ≫ g').op.toLoc (j i ≫ Spec.map π).op.toLoc (j i ≫ g).op.toLoc
      rfl (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hsq_loc i])
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc, hg']),
      ← 𝒳.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app_assoc
      g'.op.toLoc (Spec.map π).op.toLoc (j i).op.toLoc
      g.op.toLoc (j i ≫ Spec.map π).op.toLoc (j i ≫ g).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg']) rfl
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc, hg'])]
    simp only [← Cat.Hom₂.comp_app_assoc, Iso.hom_inv_id, Cat.Hom₂.id_app]
    rw [Category.id_comp]
  have hnat_β :
      (mcIso ((𝒳.map g'.op.toLoc).toFunctor.obj u) (Spec.map π) (j i) (j i ≫ Spec.map π) rfl).inv ≫
      (mcIso ((𝒳.map g'.op.toLoc).toFunctor.obj u) (j' i) (Spec.map (πi i))
        (j i ≫ Spec.map π) (hsq_loc i)).hom ≫
      (𝒳.map (Spec.map (πi i)).op.toLoc).toFunctor.map
        ((𝒳.map (j' i).op.toLoc).toFunctor.map β.hom) =
      (𝒳.map (j i).op.toLoc).toFunctor.map ((𝒳.map (Spec.map π).op.toLoc).toFunctor.map β.hom) ≫
      (mcIso y' (Spec.map π) (j i) (j i ≫ Spec.map π) rfl).inv ≫
      (mcIso y' (j' i) (Spec.map (πi i)) (j i ≫ Spec.map π) (hsq_loc i)).hom := by
    have hnat1 :
        (mcIso ((𝒳.map g'.op.toLoc).toFunctor.obj u) (j' i) (Spec.map (πi i))
          (j i ≫ Spec.map π) (hsq_loc i)).hom ≫
        (𝒳.map (Spec.map (πi i)).op.toLoc).toFunctor.map
          ((𝒳.map (j' i).op.toLoc).toFunctor.map β.hom) =
        (𝒳.map (j i ≫ Spec.map π).op.toLoc).toFunctor.map β.hom ≫
        (mcIso y' (j' i) (Spec.map (πi i)) (j i ≫ Spec.map π) (hsq_loc i)).hom :=
      ((𝒳.mapComp' (j' i).op.toLoc (Spec.map (πi i)).op.toLoc (j i ≫ Spec.map π).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hsq_loc i])).hom.toNatTrans.naturality
          β.hom).symm
    have hnat2 :
        (mcIso ((𝒳.map g'.op.toLoc).toFunctor.obj u)
          (Spec.map π) (j i) (j i ≫ Spec.map π) rfl).inv ≫
        (𝒳.map (j i ≫ Spec.map π).op.toLoc).toFunctor.map β.hom =
        (𝒳.map (j i).op.toLoc).toFunctor.map ((𝒳.map (Spec.map π).op.toLoc).toFunctor.map β.hom) ≫
        (mcIso y' (Spec.map π) (j i) (j i ≫ Spec.map π) rfl).inv :=
      ((𝒳.mapComp' (Spec.map π).op.toLoc (j i).op.toLoc (j i ≫ Spec.map π).op.toLoc
        rfl).inv.toNatTrans.naturality β.hom).symm
    rw [hnat1, ← Category.assoc, hnat2, Category.assoc]
  rw [reassoc_of% hpent₁, reassoc_of% hpent₂, hnat_β] at h2
  have h3 := (cancel_epi (mcIso u g (j i) (j i ≫ g) rfl).hom).mp h2
  have h4 := (cancel_mono
    (mcIso y' (j' i) (Spec.map (πi i)) (j i ≫ Spec.map π) (hsq_loc i)).hom).mp
    (by simpa only [← Category.assoc] using h3)
  have h5 := (cancel_mono (mcIso y' (Spec.map π) (j i) (j i ≫ Spec.map π) rfl).inv).mp h4
  rw [Functor.map_comp]; exact h5

end Stage5Gluing

/-! ### 5. Stage 5B: Jacobson Finite Fields, FG Subring Colimits, and Surjectivity -/

section Stage5Surjectivity

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]; intro P hP
  by_cases hbot : P = ⊥
  · subst hbot; rw [eq_bot_iff]; intro z hz; rw [Ideal.mem_bot]; by_contra hz0
    obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (z.natAbs + 1)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp_prime).irreducible
    have hle : p ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz0)
      (Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp (Ideal.mem_sInf.mp hz ⟨bot_le, hmax⟩)))
    omega
  · obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal P
    have : (Ideal.span {a}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      ((Ideal.span_singleton_prime (fun h ↦ hbot (by simp [h]))).mp hP).irreducible
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- Any field that is of finite type over `ℤ` is finite. -/
private lemma finite_of_finiteType_int_field (K : Type u) [Field K]
    (hft : (Int.castRingHom K).FiniteType) : Finite K := by
  have : Algebra.FiniteType ℤ K := RingHom.finiteType_algebraMap.mp
    (by rwa [RingHom.ext_int (algebraMap ℤ K) (Int.castRingHom K)])
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp_prime | rfl
  · have : Fact p.Prime := ⟨hp_prime⟩
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    have : Module.Finite (ZMod p) K := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := ZMod p) (M := K)
    have hsurj : Function.Surjective (Fintype.linearCombination (ZMod p) f) :=
      LinearMap.range_eq_top.mp (by rw [Fintype.range_linearCombination]; exact hf)
    exact Finite.of_surjective _ hsurj
  · exfalso
    have : CharZero K := CharP.charP_to_charZero K
    have : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
    obtain ⟨P, hPmonic, hProot⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) (2⁻¹ : K)
    have h2 : (2 : K) ≠ 0 := by norm_num
    let n := P.natDegree
    have heval : ∑ i ∈ Finset.range (n + 1), (P.coeff i : K) * (2⁻¹ : K) ^ i = 0 := by
      rw [Polynomial.eval₂_eq_sum_range] at hProot; exact hProot
    have hmul : ∑ i ∈ Finset.range (n + 1), (P.coeff i : K) * (2 : K) ^ (n - i) = 0 := by
      have h0 :
          (∑ i ∈ Finset.range (n + 1), (P.coeff i : K) * (2⁻¹ : K) ^ i) * (2 : K) ^ n = 0 := by
        rw [heval, zero_mul]
      rw [Finset.sum_mul] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsplit : (2 : K) ^ n = (2 : K) ^ i * (2 : K) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [mul_assoc, hsplit, ← mul_assoc ((2⁻¹ : K) ^ i), ← mul_pow, inv_mul_cancel₀ h2,
        one_pow, one_mul]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hPmonic.coeff_natDegree,
      Int.cast_one] at hmul
    have hcast : ((∑ i ∈ Finset.range n, P.coeff i * (2 : ℤ) ^ (n - 1 - i)) * 2 + 1 : ℤ) = 0 := by
      apply Int.cast_injective (α := K)
      rw [Int.cast_zero, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
        Finset.sum_mul, ← hmul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < n := Finset.mem_range.mp hi
      have hsub : n - i = (n - 1 - i) + 1 := by omega
      push_cast; rw [hsub, pow_succ, mul_assoc]
    omega

/-- Standard representatives of finite fields in universe `u`: `ULift.{u} (GaloisField p n)`. -/
private abbrev FiniteFieldTag : Type :=
  { p : ℕ // Nat.Prime p } × { n : ℕ // n ≠ 0 }

private def StdFiniteField (q : FiniteFieldTag) : Type u :=
  let _ : Fact q.1.1.Prime := ⟨q.1.2⟩
  ULift.{u} (GaloisField q.1.1 q.2.1)

private noncomputable instance (q : FiniteFieldTag) : Field (StdFiniteField.{u} q) := by
  let _ : Fact q.1.1.Prime := ⟨q.1.2⟩; exact ULift.field

private instance (q : FiniteFieldTag) : Finite (StdFiniteField.{u} q) := by
  let _ : Fact q.1.1.Prime := ⟨q.1.2⟩
  exact Finite.of_equiv (GaloisField q.1.1 q.2.1) Equiv.ulift.symm

private lemma exists_ringEquiv_stdFiniteField (K : Type u) [Field K] [Finite K] :
    ∃ (q : FiniteFieldTag), Nonempty (K ≃+* StdFiniteField.{u} q) := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hpChar, n, hpPrime, hcard⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hpPrime⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let e : K ≃+* StdFiniteField.{u} (⟨p, hpPrime⟩, ⟨n.1, n.2.ne'⟩) :=
    (GaloisField.algEquivGaloisFieldOfFintype p n.1 hcard).toRingEquiv.trans ULift.ringEquiv.symm
  exact ⟨(⟨p, hpPrime⟩, ⟨n.1, n.2.ne'⟩), ⟨e⟩⟩

/-- Finitely generated `ℤ`-subrings of a commutative ring `R`, forming a `u`-small directed poset
whose colimit in `CommRingCat.{u}` is `R`. -/
private abbrev FGSubring (R : Type u) [CommRing R] : Type u :=
  { S : Subring R // Algebra.FiniteType ℤ S }

private lemma fgSubring_bot_finiteType (R : Type u) [CommRing R] :
    Algebra.FiniteType ℤ (⊥ : Subring R) := by
  refine ⟨⟨∅, eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_⟩⟩
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hx
  have hmem : algebraMap ℤ (⊥ : Subring R) n ∈
      Algebra.adjoin ℤ ((∅ : Finset (⊥ : Subring R)) : Set (⊥ : Subring R)) :=
    Subalgebra.algebraMap_mem _ n
  exact (show algebraMap ℤ (⊥ : Subring R) n = ⟨↑n, hx⟩ from Subtype.ext rfl) ▸ hmem

private lemma fgSubring_sup_finiteType {R : Type u} [CommRing R] {S₁ S₂ : Subring R}
    (h₁ : Algebra.FiniteType ℤ S₁) (h₂ : Algebra.FiniteType ℤ S₂) :
    Algebra.FiniteType ℤ (S₁ ⊔ S₂ : Subring R) := by
  classical
  obtain ⟨s₁, hs₁⟩ := h₁.out
  obtain ⟨s₂, hs₂⟩ := h₂.out
  let s : Finset (S₁ ⊔ S₂ : Subring R) :=
    s₁.image (Subring.inclusion le_sup_left) ∪ s₂.image (Subring.inclusion le_sup_right)
  let K : Subalgebra ℤ (S₁ ⊔ S₂ : Subring R) := Algebra.adjoin ℤ (s : Set (S₁ ⊔ S₂ : Subring R))
  refine ⟨⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  let A : Subring R := K.toSubring.map (S₁ ⊔ S₂ : Subring R).subtype
  have hle : ∀ {S' : Subring R} (hS' : S' ≤ S₁ ⊔ S₂) (t : Finset S'),
      Algebra.adjoin ℤ (t : Set S') = ⊤ →
      (∀ z ∈ t, Subring.inclusion hS' z ∈ s) → S' ≤ A := by
    intro S' hS' t ht hsub y hy
    have hmem : Subring.inclusion hS' ⟨y, hy⟩ ∈ K := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ (ht.symm ▸ Algebra.mem_top : (⟨y, hy⟩ : S') ∈ _)
      · intro z hz; exact Algebra.subset_adjoin (Finset.mem_coe.mpr (hsub z hz))
      · intro n
        have : Subring.inclusion hS' (algebraMap ℤ S' n) =
            algebraMap ℤ (S₁ ⊔ S₂ : Subring R) n := Subtype.ext rfl
        rw [this]; exact Subalgebra.algebraMap_mem K n
      · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro a b _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
    exact ⟨Subring.inclusion hS' ⟨y, hy⟩, Subalgebra.mem_toSubring.mpr hmem, rfl⟩
  have hle₁ : S₁ ≤ A := hle le_sup_left s₁ hs₁
    (fun z hz ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  have hle₂ : S₂ ≤ A := hle le_sup_right s₂ hs₂
    (fun z hz ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  obtain ⟨y, hy, hyx⟩ := (sup_le hle₁ hle₂) x.2
  exact (Subtype.ext hyx) ▸ Subalgebra.mem_toSubring.mp hy

private instance {R : Type u} [CommRing R] : Nonempty (FGSubring R) :=
  ⟨⟨⊥, fgSubring_bot_finiteType R⟩⟩

private instance {R : Type u} [CommRing R] : IsDirectedOrder (FGSubring R) :=
  ⟨fun S₁ S₂ ↦ ⟨⟨S₁.1 ⊔ S₂.1, fgSubring_sup_finiteType S₁.2 S₂.2⟩,
    show S₁.1 ≤ S₁.1 ⊔ S₂.1 from le_sup_left,
    show S₂.1 ≤ S₁.1 ⊔ S₂.1 from le_sup_right⟩⟩

private noncomputable def fgSubringFunctor (R : CommRingCat.{u}) :
    FGSubring R ⥤ CommRingCat.{u} where
  obj S := CommRingCat.of S.1
  map f := CommRingCat.ofHom (Subring.inclusion f.le)
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def fgSubringCocone (R : CommRingCat.{u}) :
    Cocone (fgSubringFunctor R) where
  pt := R
  ι :=
    { app S := CommRingCat.ofHom S.1.subtype
      naturality {_ _} _ := CommRingCat.hom_ext rfl }

private noncomputable def fgSubringCoconeIsColimit (R : CommRingCat.{u}) :
    IsColimit (fgSubringCocone R) := by
  classical
  refine isColimitOfReflects (forget CommRingCat) ?_
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro (r : R)
    let S : Subring R := Subring.closure {r}
    have hft : Algebra.FiniteType ℤ S := by
      let s : Finset S := {⟨r, Subring.subset_closure rfl⟩}
      let K : Subalgebra ℤ S := Algebra.adjoin ℤ (s : Set S)
      refine ⟨⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
      let A : Subring R := K.toSubring.map S.subtype
      have hle : S ≤ A := Subring.closure_le.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy
        exact ⟨⟨r, Subring.subset_closure rfl⟩,
          Subalgebra.mem_toSubring.mpr
            (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))), hy.symm⟩
      obtain ⟨y, hy, hyx⟩ := hle x.2
      exact (Subtype.ext hyx) ▸ Subalgebra.mem_toSubring.mp hy
    exact ⟨⟨S, hft⟩, ⟨r, Subring.subset_closure rfl⟩, rfl⟩
  · intro S₁ S₂ x₁ x₂ hx
    obtain ⟨S, h₁, h₂⟩ := exists_ge_ge S₁ S₂
    exact ⟨S, homOfLE h₁, homOfLE h₂, Subtype.ext hx⟩

private lemma lfp_toSpecULiftZ_localizationAway {B : Type u} [CommRing B]
    [Algebra.FiniteType ℤ B] (f : B) :
    LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom ((algebraMap B (Localization.Away f)).comp
        ((algebraMap ℤ B).comp (ULift.ringEquiv (R := ℤ)).toRingHom)))) := by
  have hfp1 : (ULift.ringEquiv (R := ℤ)).toRingHom.FinitePresentation :=
    RingHom.FinitePresentation.of_bijective (ULift.ringEquiv (R := ℤ)).bijective
  have hfp2 : (algebraMap ℤ B).FinitePresentation :=
    RingHom.FinitePresentation.of_finiteType.mp (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hfp3 : (algebraMap B (Localization.Away f)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (IsLocalization.Away.finitePresentation f)
  exact (LocallyOfFinitePresentation.SpecMap_iff _).mpr (hfp3.comp (hfp2.comp hfp1))

/-- **Surjectivity of `W ⟶ T`** when `u ∈ 𝒳(U)` is formally smooth, `U` is locally of finite
presentation over `Spec ℤ`, and `u` hits every finite-field point of `𝒳`. -/
private lemma surjective_proj_of_finiteField_hit {𝒳 : SchPseudofunctor.{u}}
    (hStack : SatisfiesArtinStackAxiom 𝒳) [HasAlgSpaceDiagonal 𝒳]
    [IsLimitPreservingStack 𝒳] {U T W : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {t : 𝒳.obj (.mk (op T))}
    [LocallyOfFinitePresentation (terminal.from U)]
    (hu : IsStackFormallySmooth 𝒳 u)
    (hHit : ∀ (K : Type u) [Field K] [Finite K]
      (y₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of K))))),
      ∃ (gU : Spec (CommRingCat.of K) ⟶ U),
        Nonempty ((𝒳.map gU.op.toLoc).toFunctor.obj u ≅ y₀))
    (a : yoneda.obj W ⟶ twoFiberPresheaf 𝒳 u t) (ha : Spaces.EtaleAtlas a) :
    Surjective (yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)) := by
  have : IsInGroupoids 𝒳 := hStack.2
  rw [surjective_iff]
  intro x
  obtain ⟨_, ⟨UT, hUT, rfl⟩, hxUT, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R : CommRingCat.{u} := Γ(T, UT)
  let fR : Spec R ⟶ T := hUT.fromSpec
  obtain ⟨𝔮, h𝔮⟩ : x ∈ Set.range fR.base := by rw [hUT.range_fromSpec]; exact hxUT
  let tR : 𝒳.obj (.mk (op (Spec R))) := (𝒳.map fR.op.toLoc).toFunctor.obj t
  let D : (FGSubring R)ᵒᵖ ⥤ Scheme.{u} := (fgSubringFunctor R).op ⋙ Scheme.Spec
  let cS : Cone D := Scheme.Spec.mapCone (fgSubringCocone R).op
  have hcS : IsLimit cS := isLimitOfPreserves Scheme.Spec (fgSubringCoconeIsColimit R).op
  have : ∀ i, IsAffine (D.obj i) := fun i ↦
    inferInstanceAs (IsAffine (Spec ((fgSubringFunctor R).obj i.unop)))
  obtain ⟨iA, tA, ⟨etA⟩⟩ := IsLimitPreservingStack.essSurj D cS hcS tR
  let A : Subring R := iA.unop.1
  have : Algebra.FiniteType ℤ A := iA.unop.2
  let πA : Spec R ⟶ Spec (CommRingCat.of A) := cS.π.app iA
  obtain ⟨WA, aA, haA⟩ :=
    (‹HasAlgSpaceDiagonal 𝒳›.isAlgebraicSpace_twoFiberPresheaf u tA).exists_etaleAtlas
  let pA : WA ⟶ Spec (CommRingCat.of A) := yoneda.preimage (aA ≫ twoFiberSnd 𝒳 u tA)
  have : Smooth pA := smooth_proj_of_isStackFormallySmooth hu aA haA
  have hOpen : IsOpen (Set.range pA.base) := pA.isOpenMap.isOpen_range
  have hMaxHit : ∀ (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal),
      (⟨𝔪, h𝔪.isPrime⟩ : PrimeSpectrum A) ∈ Set.range pA.base := by
    intro 𝔪 h𝔪
    have : 𝔪.IsMaximal := h𝔪
    have hftQ : (Int.castRingHom (A ⧸ 𝔪)).FiniteType := by
      have h := RingHom.finiteType_algebraMap.mpr
        (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ 𝔪) Ideal.Quotient.mk_surjective)
      rwa [RingHom.ext_int (algebraMap ℤ (A ⧸ 𝔪)) (Int.castRingHom (A ⧸ 𝔪))] at h
    let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have : Finite (A ⧸ 𝔪) := finite_of_finiteType_int_field (A ⧸ 𝔪) hftQ
    let κm : Spec (CommRingCat.of (A ⧸ 𝔪)) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪))
    obtain ⟨gU, ⟨eHit⟩⟩ := hHit (A ⧸ 𝔪) ((𝒳.map κm.op.toLoc).toFunctor.obj tA)
    let zK : TwoFiberPoint 𝒳 u tA (Spec (CommRingCat.of (A ⧸ 𝔪))) := ⟨gU, κm, eHit⟩
    let gzK : yoneda.obj (Spec (CommRingCat.of (A ⧸ 𝔪))) ⟶ twoFiberPresheaf 𝒳 u tA :=
      (yonedaEquiv (F := twoFiberPresheaf 𝒳 u tA)).symm zK
    have : Surjective (haA.relativelyRepresentable.snd gzK) := haA.surjective_snd gzK
    obtain ⟨qK, hqK⟩ := (surjective_iff _).mp ‹Surjective (haA.relativelyRepresentable.snd gzK)›
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (A ⧸ 𝔪))
    refine ⟨(haA.relativelyRepresentable.fst' gzK).base qK, ?_⟩
    have hcomp : haA.relativelyRepresentable.fst' gzK ≫ pA =
        haA.relativelyRepresentable.snd gzK ≫ κm := etaleAtlas_pullback_fst_comp_proj haA zK
    rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply, hqK]
    exact PrimeSpectrum.ext (by
      change Ideal.comap (Ideal.Quotient.mk 𝔪) ⊥ = 𝔪
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker])
  have hSurjA : Surjective pA := by
    rw [surjective_iff]; intro 𝔭; by_contra hnot
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hOpen.isClosed_compl
    have hI𝔭 : I ≤ 𝔭.asIdeal := by
      have hmem : 𝔭 ∈ (Set.range pA.base)ᶜ := hnot; rw [hI] at hmem; exact hmem
    obtain ⟨𝔪, h𝔪max, hI𝔪⟩ := Ideal.exists_le_maximal I
      (ne_top_of_le_ne_top 𝔭.isPrime.ne_top hI𝔭)
    exact (show (⟨𝔪, h𝔪max.isPrime⟩ : PrimeSpectrum A) ∈ (Set.range pA.base)ᶜ by
      rw [hI]; exact hI𝔪) (hMaxHit 𝔪 h𝔪max)
  obtain ⟨wA, hwA⟩ := (surjective_iff pA).mp hSurjA (πA.base 𝔮)
  let Q : Scheme.{u} := pullback pA πA
  let q₁ : Q ⟶ WA := pullback.fst pA πA
  let q₂ : Q ⟶ Spec R := pullback.snd pA πA
  obtain ⟨zQ, -, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback wA 𝔮 hwA
  let zA : TwoFiberPoint 𝒳 u tA Q := aA.app (op Q) q₁
  have hzA_snd : zA.snd = q₂ ≫ πA := (twoFiber_app_snd aA q₁).trans pullback.condition
  let isoQ : (𝒳.map zA.fst.op.toLoc).toFunctor.obj u ≅
      (𝒳.map (q₂ ≫ fR).op.toLoc).toFunctor.obj t :=
    zA.iso ≪≫ mcIso tA πA q₂ zA.snd hzA_snd.symm ≪≫
    ((𝒳.map q₂.op.toLoc).toFunctor.mapIso etA) ≪≫ (mcIso t fR q₂ (q₂ ≫ fR) rfl).symm
  let zQpt : TwoFiberPoint 𝒳 u t Q := ⟨zA.fst, q₂ ≫ fR, isoQ⟩
  let gzQ := (yonedaEquiv (F := twoFiberPresheaf 𝒳 u t)).symm zQpt
  have : Surjective (ha.relativelyRepresentable.snd gzQ) := ha.surjective_snd gzQ
  obtain ⟨w', hw'⟩ := (surjective_iff _).mp ‹Surjective (ha.relativelyRepresentable.snd gzQ)› zQ
  refine ⟨(ha.relativelyRepresentable.fst' gzQ).base w', ?_⟩
  rw [← Scheme.Hom.comp_apply, etaleAtlas_pullback_fst_comp_proj ha zQpt,
    Scheme.Hom.comp_apply, hw']
  change fR.base (q₂.base zQ) = x; rw [hz₂, h𝔮]

end Stage5Surjectivity

/-! ### 6. Main Theorem: Construction of a Smooth Atlas from Finite-Field Versal Charts -/

section MainTheorem

private structure SmoothChartData (𝒳 : SchPseudofunctor.{u}) (k : Type u) [Field k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) where
  B : Type u
  instCR : CommRing B
  instFT : Algebra.FiniteType ℤ B
  𝔭 : PrimeSpectrum B
  x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B))))
  e : k ≃+* IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal)
  f : B
  hf : f ∉ 𝔭.asIdeal
  hsm : IsStackFormallySmooth 𝒳
    ((𝒳.map (Spec.map (CommRingCat.ofHom
      (algebraMap B (Localization.Away f)))).op.toLoc).toFunctor.obj x)
  hiso : Nonempty ((𝒳.map (Spec.map (CommRingCat.ofHom
      (algebraMap B (IsLocalRing.ResidueField
        (Localization.AtPrime 𝔭.asIdeal))))).op.toLoc).toFunctor.obj x ≅
    (𝒳.map (Spec.map (CommRingCat.ofHom e.toRingHom)).op.toLoc).toFunctor.obj x₀)

/-- Given an fppf stack in groupoids `𝒳 : SchPseudofunctor.{u}` with algebraic-space diagonal,
limit preservation, openness of formal smoothness, and small isomorphism classes over fields, if
every finite-field object `x₀ ∈ 𝒳(Spec k)` admits a formally versal family over a finite-type
`ℤ`-algebra realizing `x₀` at a prime with residue field isomorphic to `k`, then `𝒳` admits a
smooth atlas `u ∈ 𝒳(U)` over a scheme `U` with `LocallyOfFinitePresentation (terminal.from U)`. -/
theorem exists_lfp_stackSmoothAtlas_of_finiteField_versal
    (𝒳 : SchPseudofunctor.{u})
    (hStack : SatisfiesArtinStackAxiom 𝒳) [HasAlgSpaceDiagonal 𝒳]
    [IsLimitPreservingStack 𝒳] [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳]
    (hVersal : ∀ (k : Type u) [Field k] [Finite k]
      (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))),
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra.FiniteType ℤ B)
        (𝔭 : PrimeSpectrum B)
        (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B)))))
        (e : k ≃+* IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal)),
        IsStackFormallyVersalAt 𝒳 x 𝔭 ∧
          Nonempty ((𝒳.map (Spec.map (CommRingCat.ofHom
              (algebraMap B (IsLocalRing.ResidueField
                (Localization.AtPrime 𝔭.asIdeal))))).op.toLoc).toFunctor.obj x ≅
            (𝒳.map (Spec.map (CommRingCat.ofHom e.toRingHom)).op.toLoc).toFunctor.obj x₀)) :
    ∃ (U : Scheme.{u}) (u : 𝒳.obj (.mk (op U))),
      LocallyOfFinitePresentation (terminal.from U) ∧ StackSmoothAtlas 𝒳 u := by
  classical
  have : IsInGroupoids 𝒳 := hStack.2
  have : ∀ q : FiniteFieldTag,
      Small.{u} (IsoClass 𝒳 (Spec (CommRingCat.of (StdFiniteField.{u} q)))) :=
    fun q ↦ HasSmallFieldIsoClasses.small_isoClass_spec_field (StdFiniteField.{u} q)
  let ι : Type u := Σ q : ULift.{u} FiniteFieldTag,
    Shrink.{u} (IsoClass 𝒳 (Spec (CommRingCat.of (StdFiniteField.{u} q.down))))
  have hrep : ∀ i : ι,
      ∃ x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of (StdFiniteField.{u} i.1.down))))),
        IsoClass.mk x₀ = (equivShrink _).symm i.2 := fun i ↦ by
    induction h : (equivShrink _).symm i.2 using IsoClass.ind with
    | _ x₀ => exact ⟨x₀, rfl⟩
  choose x₀ hx₀ using hrep
  have hchart : ∀ i : ι,
      Nonempty (SmoothChartData 𝒳 (StdFiniteField.{u} i.1.down) (x₀ i)) := fun i ↦ by
    obtain ⟨B, hB, hBft, 𝔭, x, e, hvers, hiso⟩ := hVersal (StdFiniteField.{u} i.1.down) (x₀ i)
    obtain ⟨f, hf, hsm⟩ := HasOpenFormalSmoothness.open_formal_smoothness B x 𝔭 hvers
    exact ⟨⟨B, hB, hBft, 𝔭, x, e, f, hf, hsm, hiso⟩⟩
  let ch (i : ι) : SmoothChartData 𝒳 (StdFiniteField.{u} i.1.down) (x₀ i) := (hchart i).some
  let Ui (i : ι) : Scheme.{u} :=
    let _ := (ch i).instCR; Spec (CommRingCat.of (Localization.Away (ch i).f))
  let ui (i : ι) : 𝒳.obj (.mk (op (Ui i))) :=
    let _ := (ch i).instCR
    (𝒳.map (Spec.map (CommRingCat.ofHom
      (algebraMap (ch i).B (Localization.Away (ch i).f)))).op.toLoc).toFunctor.obj (ch i).x
  let U : Scheme.{u} := ∐ Ui
  obtain ⟨u, ⟨eU⟩⟩ := exists_glue_on_sigma hStack Ui ui
  have hlfpU : LocallyOfFinitePresentation (terminal.from U) := by
    let eT := terminalIsoIsTerminal specULiftZIsTerminal
    have hfac : terminal.from U = (terminal.from U ≫ eT.hom) ≫ eT.inv := by simp
    rw [hfac]
    have : ∀ i : (sigmaOpenCover Ui).I₀, IsAffine ((sigmaOpenCover Ui).X i) := fun i ↦ by
      let _ := (ch i).instCR
      change IsAffine (Spec (CommRingCat.of (Localization.Away (ch i).f))); infer_instance
    have : LocallyOfFinitePresentation (terminal.from U ≫ eT.hom) := by
      refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFinitePresentation)
        (sigmaOpenCover Ui) fun i ↦ ?_
      let _ := (ch i).instCR; let _ := (ch i).instFT
      let φi := CommRingCat.ofHom ((algebraMap (ch i).B (Localization.Away (ch i).f)).comp
        ((algebraMap ℤ (ch i).B).comp (ULift.ringEquiv (R := ℤ)).toRingHom))
      rw [show (sigmaOpenCover Ui).f i ≫ terminal.from U ≫ eT.hom = Spec.map φi from
        specULiftZIsTerminal.hom_ext _ _]
      have : LocallyOfFinitePresentation (Spec.map φi) :=
        lfp_toSpecULiftZ_localizationAway (ch i).f
      exact HasRingHomProperty.appTop @LocallyOfFinitePresentation (Spec.map φi) inferInstance
    infer_instance
  have hu : IsStackFormallySmooth 𝒳 u :=
    isStackFormallySmooth_of_sigma hStack Ui ui (fun i ↦ (ch i).hsm) u eU
  have hHit : ∀ (K : Type u) [Field K] [Finite K]
      (y₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of K))))),
      ∃ (gU : Spec (CommRingCat.of K) ⟶ U),
        Nonempty ((𝒳.map gU.op.toLoc).toFunctor.obj u ≅ y₀) := by
    intro K _ _ y₀
    obtain ⟨q, ⟨eK⟩⟩ := exists_ringEquiv_stdFiniteField K
    let mK := Spec.map (CommRingCat.ofHom eK.toRingHom)
    let mKinv := Spec.map (CommRingCat.ofHom eK.symm.toRingHom)
    let y₁ := (𝒳.map mK.op.toLoc).toFunctor.obj y₀
    let i : ι := ⟨ULift.up q, equivShrink _ (IsoClass.mk y₁)⟩
    obtain ⟨exy⟩ := IsoClass.mk_eq_mk_iff.mp
      ((hx₀ i).trans (Equiv.symm_apply_apply _ _))
    let _ := (ch i).instCR
    let κp := IsLocalRing.ResidueField (Localization.AtPrime (ch i).𝔭.asIdeal)
    let locMap : Localization.Away (ch i).f →+* κp :=
      (IsLocalRing.residue (Localization.AtPrime (ch i).𝔭.asIdeal)).comp
        (IsLocalization.Away.lift (ch i).f
          (IsLocalization.map_units (Localization.AtPrime (ch i).𝔭.asIdeal)
            (⟨(ch i).f, (ch i).hf⟩ : (ch i).𝔭.asIdeal.primeCompl)))
    have hlocComp : locMap.comp (algebraMap (ch i).B (Localization.Away (ch i).f)) =
        algebraMap (ch i).B κp := by
      ext b
      change IsLocalRing.residue _
        (IsLocalization.Away.lift (ch i).f _ (algebraMap (ch i).B _ b)) = _
      rw [IsLocalization.Away.lift_eq]; rfl
    let ρ : Localization.Away (ch i).f →+* K :=
      eK.symm.toRingHom.comp ((ch i).e.symm.toRingHom.comp locMap)
    let mρ : Spec (CommRingCat.of K) ⟶ Ui i := Spec.map (CommRingCat.ofHom ρ)
    let mAway : Ui i ⟶ Spec (CommRingCat.of (ch i).B) :=
      Spec.map (CommRingCat.ofHom (algebraMap (ch i).B (Localization.Away (ch i).f)))
    let mRes : Spec (CommRingCat.of κp) ⟶ Spec (CommRingCat.of (ch i).B) :=
      Spec.map (CommRingCat.ofHom (algebraMap (ch i).B κp))
    let mEi : Spec (CommRingCat.of κp) ⟶ Spec (CommRingCat.of (StdFiniteField.{u} q)) :=
      Spec.map (CommRingCat.ofHom (ch i).e.toRingHom)
    let mEiInv : Spec (CommRingCat.of (StdFiniteField.{u} q)) ⟶ Spec (CommRingCat.of κp) :=
      Spec.map (CommRingCat.ofHom (ch i).e.symm.toRingHom)
    let gU : Spec (CommRingCat.of K) ⟶ U := mρ ≫ Sigma.ι Ui i
    obtain ⟨exi⟩ := (ch i).hiso
    have hρ_comp : mρ ≫ mAway = (mKinv ≫ mEiInv) ≫ mRes := by
      dsimp only [mρ, mAway, mKinv, mEiInv, mRes]
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; exact CommRingCat.hom_ext (by
        change ρ.comp (algebraMap (ch i).B (Localization.Away (ch i).f)) =
          (eK.symm.toRingHom.comp (ch i).e.symm.toRingHom).comp (algebraMap (ch i).B κp)
        rw [← hlocComp]; rfl)
    have hei_id : mEiInv ≫ mEi = 𝟙 (Spec (CommRingCat.of (StdFiniteField.{u} q))) := by
      rw [← Spec.map_comp, ← Spec.map_id]; congr 1
      exact CommRingCat.hom_ext <| RingHom.ext fun a ↦ (ch i).e.symm_apply_apply a
    have heK_id : mKinv ≫ mK = 𝟙 (Spec (CommRingCat.of K)) := by
      rw [← Spec.map_comp, ← Spec.map_id]; congr 1
      exact CommRingCat.hom_ext <| RingHom.ext fun a ↦ eK.symm_apply_apply a
    let iso1 := mcIso u (Sigma.ι Ui i) mρ gU rfl ≪≫ (𝒳.map mρ.op.toLoc).toFunctor.mapIso (eU i)
    let iso2 := (mcIso (ch i).x mAway mρ (mρ ≫ mAway) rfl).symm ≪≫
      mcIso (ch i).x mRes (mKinv ≫ mEiInv) (mρ ≫ mAway) hρ_comp.symm
    let iso3 := ((𝒳.map (mKinv ≫ mEiInv).op.toLoc).toFunctor.mapIso exi) ≪≫
      (mcIso (x₀ i) mEi (mKinv ≫ mEiInv) mKinv
        (by rw [Category.assoc, hei_id, Category.comp_id])).symm
    let iso4 := ((𝒳.map mKinv.op.toLoc).toFunctor.mapIso exy) ≪≫
      (mcIso y₀ mK mKinv (𝟙 (Spec (CommRingCat.of K))) heK_id).symm ≪≫
      (Cat.Hom.toNatIso (𝒳.mapId (.mk (op (Spec (CommRingCat.of K)))))).app y₀
    exact ⟨gU, ⟨iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4⟩⟩
  refine ⟨U, u, hlfpU, (stackSmoothAtlas_iff 𝒳 u).mpr
    ⟨fun T t ↦ ‹HasAlgSpaceDiagonal 𝒳›.isAlgebraicSpace_twoFiberPresheaf u t, fun T t ↦ ?_⟩⟩
  obtain ⟨W, a, ha⟩ :=
    (‹HasAlgSpaceDiagonal 𝒳›.isAlgebraicSpace_twoFiberPresheaf u t).exists_etaleAtlas
  exact ⟨W, a, ha, smooth_proj_of_isStackFormallySmooth hu a ha,
    surjective_proj_of_finiteField_hit hStack hu hHit a ha⟩

end MainTheorem

end TauCeti.AlgebraicGeometry
