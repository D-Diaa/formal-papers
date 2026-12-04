module

public import PaperLib.CategoryTheory.Triangulated.DerivedCategory.HomComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Abelian.LeftDerived

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-!
# Hyper-Left-Derived Functors and Comparison with Ordinary Left-Derived Functors

This module develops the theory of hyper-left-derived functors $\mathbb{L}_i F(X)$ of an additive
functor $F : \mathcal{A} \to \mathcal{B}$ between abelian categories evaluated on bounded-below
$\mathbb{Z}$-indexed chain complexes $X \in \mathrm{Ch}_{\ge}(\mathcal{A})$ (Weibel,
*An Introduction to Homological Algebra*, §5.7 and Exercise 5.7.1):

1. **Extension of complexes and functorial compatibility**: we introduce the canonical embedding
   `PaperLib.ComplexShape.embeddingDownNatToDownInt` from `ComplexShape.down ℕ` to
   `ComplexShape.down ℤ` and prove for an arbitrary complex-shape embedding `e : c.Embedding c'`
   and any functor `F : C ⥤ D` preserving zero morphisms that `F.mapHomologicalComplex` commutes
   naturally with `e.extendFunctor`
   (`PaperLib.ComplexShape.Embedding.extendFunctorCompMapIso`).
2. **Bounded-below projective resolutions, existence, and resolution independence**: we define
   bounded-below chain complexes (`PaperLib.ChainComplex.IsBoundedBelow`) and bounded-below
   projective resolutions (`PaperLib.ChainComplex.BoundedBelowProjectiveResolution`). Using the
   equivalence `ChainComplex.cochainComplexEquivalence` with bounded-above cochain complexes and
   the $K$-projective machinery of Mathlib and
   `PaperLib.CategoryTheory.Triangulated.DerivedCategory.HomComplex`, we prove:
   - every bounded-below chain complex in an abelian category with enough projectives admits a
     bounded-below projective resolution
     (`PaperLib.ChainComplex.exists_boundedBelow_projective_resolution`);
   - any two bounded-below projective resolutions of the same chain complex are homotopy equivalent
     (`PaperLib.ChainComplex.BoundedBelowProjectiveResolution.nonempty_homotopyEquiv`), so the
     hyper-left-derived objects $\mathbb{L}_i F(X) = H_i(F(P_\bullet))$ are independent of the
     choice of resolution up to isomorphism
     (`PaperLib.ChainComplex.BoundedBelowProjectiveResolution.nonempty_hyperLeftDerivedObj_iso`).
3. **Single-degree comparison with ordinary left-derived functors** (Weibel, Exercise 5.7.1):
   extending an ordinary `ProjectiveResolution A` along `embeddingDownNatToDownInt` produces a
   canonical bounded-below projective resolution of the single complex $A[0]$. Combining this
   explicit construction with resolution independence shows that for **every** bounded-below
   projective resolution $P$ of $A[0]$, we have $\mathbb{L}_i F(A[0]) \cong (L_i F)(A)$ for every
   $i \in \mathbb{N}$, $\mathbb{L}_i F(A[0]) \cong 0$ for every $i < 0$, and
   $\mathbb{L}_0 F(A[0]) \cong F(A)$ whenever $F$ is right exact (`[PreservesFiniteColimits F]`).
4. **Boundedness witness on `ModuleCat.{0} ℤ`**: the constant chain complex with $\mathbb{Z}$ in
   every degree fails `PaperLib.ChainComplex.IsBoundedBelow`.

## Main definitions

- `PaperLib.ComplexShape.embeddingDownNatToDownInt`: embedding of `down ℕ` into `down ℤ` sending
  `n ↦ n`.
- `PaperLib.HomologicalComplex.mapExtendXIso`, `PaperLib.HomologicalComplex.mapExtendIso`, and
  `PaperLib.ComplexShape.Embedding.extendFunctorCompMapIso`: natural commutation of
  `F.mapHomologicalComplex` with `e.extendFunctor`.
- `PaperLib.ChainComplex.IsBoundedBelow`: bounded-below `ℤ`-indexed chain complexes.
- `PaperLib.ChainComplex.BoundedBelowProjectiveResolution` and
  `PaperLib.ChainComplex.BoundedBelowProjectiveResolution.hyperLeftDerivedObj`: bounded-below
  projective resolutions and hyper-left-derived objects.
- `PaperLib.CategoryTheory.ProjectiveResolution.toBoundedBelow` and
  `PaperLib.CategoryTheory.ProjectiveResolution.toBoundedBelowHyperLeftDerivedObjIso`: canonical
  bounded-below projective resolution of a degree-zero complex and comparison isomorphism.

## Main results

- `PaperLib.ChainComplex.isBoundedBelow_iff`,
  `PaperLib.ChainComplex.isBoundedBelow_iff_isStrictlyLE_cochainComplexEquivalence`,
  `PaperLib.ChainComplex.isBoundedBelow_single`, and
  `PaperLib.ChainComplex.isBoundedBelow_extend_embeddingDownNatToDownInt`: characterizations and
  basic examples of bounded-below chain complexes.
- `PaperLib.ChainComplex.exists_boundedBelow_projective_resolution`,
  `PaperLib.ChainComplex.BoundedBelowProjectiveResolution.nonempty_homotopyEquiv`, and
  `PaperLib.ChainComplex.BoundedBelowProjectiveResolution.nonempty_hyperLeftDerivedObj_iso`:
  existence and resolution independence of hyper-left-derived objects.
- In namespace `PaperLib.ChainComplex.BoundedBelowProjectiveResolution`:
  `nonempty_hyperLeftDerivedObj_single_zero_iso_leftDerived`,
  `isZero_hyperLeftDerivedObj_single_zero_of_neg`, and
  `nonempty_hyperLeftDerivedObj_single_zero_zero_iso`, together with
  `PaperLib.CategoryTheory.hyperLeftDerived_single_zero_iso_leftDerived`: comparison between
  hyper-left-derived functors on a degree-zero complex and ordinary left-derived functors.
- `PaperLib.CategoryTheory.not_isBoundedBelow_const_int`: negative witness on `ModuleCat.{0} ℤ`.

## References

- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, `doi:10.1017/cbo9781139644136`.
- H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956.
-/

public section

open CategoryTheory Category Limits HomologicalComplex ComplexShape

universe v₁ u₁ v₂ u₂

namespace PaperLib

namespace ComplexShape

open _root_.ComplexShape

/-- The canonical embedding from `ComplexShape.down ℕ` into `ComplexShape.down ℤ` sending `n : ℕ`
to `(n : ℤ)`. -/
@[expose, simps!]
def embeddingDownNatToDownInt : Embedding (down ℕ) (down ℤ) :=
  Embedding.mk' (down ℕ) (down ℤ) (fun n : ℕ ↦ (n : ℤ))
    (fun _ _ h ↦ by simpa using h)
    (fun i j ↦ by simp only [down, down'_Rel]; omega)

/-- `embeddingDownNatToDownInt` reflects the `ComplexShape.down` relation. -/
instance : embeddingDownNatToDownInt.IsRelIff where
  rel' i j h := by
    simp only [embeddingDownNatToDownInt_f, down, down'_Rel] at h ⊢
    omega

/-- `embeddingDownNatToDownInt` is downward-closed (truncated below) in `down ℤ`. -/
instance : embeddingDownNatToDownInt.IsTruncLE where
  mem_prev {i j} h := by
    refine ⟨j + 1, ?_⟩
    simp only [embeddingDownNatToDownInt_f, down, down'_Rel] at h ⊢
    omega

end ComplexShape

namespace HomologicalComplex

open _root_.HomologicalComplex

section MapExtend

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
variable {C : Type*} [Category* C] [HasZeroObject C] [HasZeroMorphisms C]
variable {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D]

/-- Componentwise isomorphism
`F.obj (extend.X K o) ≅ extend.X ((F.mapHomologicalComplex c).obj K) o` for any functor `F`
preserving zero morphisms. -/
@[expose]
noncomputable def mapExtendXIso (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C c) (o : Option ι) :
    F.obj (extend.X K o) ≅ extend.X ((F.mapHomologicalComplex c).obj K) o :=
  match o with
  | some _ => Iso.refl _
  | none => IsZero.iso (F.map_isZero (extend.isZero_X K rfl)) (extend.isZero_X _ rfl)

@[simp]
lemma mapExtendXIso_some (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C c) (i : ι) :
    mapExtendXIso F K (some i) = Iso.refl _ := rfl

/-- The componentwise isomorphism `mapExtendXIso` commutes with extended differentials. -/
lemma mapExtendXIso_hom_d (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C c) (i j : Option ι) :
    (mapExtendXIso F K i).hom ≫ extend.d ((F.mapHomologicalComplex c).obj K) i j =
      F.map (extend.d K i j) ≫ (mapExtendXIso F K j).hom :=
  match i, j with
  | none, _ => by
    simp only [extend.d_none_eq_zero _ _ _ rfl, comp_zero, F.map_zero, zero_comp]
  | some _, some _ => by
    dsimp [mapExtendXIso, extend.d, extend.X]
    rw [id_comp, comp_id]
  | some _, none => by
    simp only [extend.d_none_eq_zero' _ _ _ rfl, comp_zero, F.map_zero, zero_comp]

/-- The componentwise isomorphism `mapExtendXIso` is natural in the complex `K`. -/
lemma mapExtendXIso_naturality (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (o : Option ι) :
    F.map (extend.mapX φ o) ≫ (mapExtendXIso F L o).hom =
      (mapExtendXIso F K o).hom ≫ extend.mapX ((F.mapHomologicalComplex c).map φ) o :=
  match o with
  | some _ => by
    dsimp [mapExtendXIso, extend.mapX, extend.X]
    rw [id_comp, comp_id]
  | none => by
    simp only [extend.mapX_none _ rfl, F.map_zero, zero_comp, comp_zero]

/-- For any embedding `e : c.Embedding c'` and any functor `F : C ⥤ D` preserving zero morphisms,
applying `F` commutes with extending a complex along `e`. -/
@[expose]
noncomputable def mapExtendIso (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (e : c.Embedding c') (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  Hom.isoOfComponents (fun i' ↦ mapExtendXIso F K (e.r i'))
    (fun _ _ _ ↦ mapExtendXIso_hom_d F K _ _)

@[simp]
lemma mapExtendIso_hom_f (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (e : c.Embedding c') (K : HomologicalComplex C c) (i' : ι') :
    (mapExtendIso F e K).hom.f i' = (mapExtendXIso F K (e.r i')).hom := rfl

@[simp]
lemma mapExtendIso_inv_f (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (e : c.Embedding c') (K : HomologicalComplex C c) (i' : ι') :
    (mapExtendIso F e K).inv.f i' = (mapExtendXIso F K (e.r i')).inv := rfl

end MapExtend

end HomologicalComplex

namespace ComplexShape.Embedding

open _root_.ComplexShape _root_.ComplexShape.Embedding

/-- Natural isomorphism `e.extendFunctor C ⋙ F.mapHomologicalComplex c' ≅
F.mapHomologicalComplex c ⋙ e.extendFunctor D` for any embedding `e : c.Embedding c'` and any
functor `F : C ⥤ D` preserving zero morphisms. -/
@[expose]
noncomputable def extendFunctorCompMapIso {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {C : Type*} [Category* C] [HasZeroObject C] [HasZeroMorphisms C]
    {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D]
    (e : c.Embedding c') (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    e.extendFunctor C ⋙ F.mapHomologicalComplex c' ≅
      F.mapHomologicalComplex c ⋙ e.extendFunctor D :=
  NatIso.ofComponents (fun K ↦ HomologicalComplex.mapExtendIso F e K)
    (fun φ ↦ by
      ext i'
      exact HomologicalComplex.mapExtendXIso_naturality F φ (e.r i'))

@[simp]
lemma extendFunctorCompMapIso_app {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {C : Type*} [Category* C] [HasZeroObject C] [HasZeroMorphisms C]
    {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D]
    (e : c.Embedding c') (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c) :
    (extendFunctorCompMapIso e F).app K = HomologicalComplex.mapExtendIso F e K := rfl

end ComplexShape.Embedding

namespace ChainComplex

open _root_.ChainComplex

section BoundedBelow

open PaperLib.ComplexShape

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- A `ℤ`-indexed chain complex `X` is bounded below if `X.X n` is a zero object for all `n`
strictly below some lower bound `b : ℤ`. -/
@[expose]
def IsBoundedBelow (X : ChainComplex C ℤ) : Prop :=
  ∃ b : ℤ, ∀ n < b, Limits.IsZero (X.X n)

/-- Characterization of `IsBoundedBelow` by an explicit integer lower bound. -/
lemma isBoundedBelow_iff (X : ChainComplex C ℤ) :
    IsBoundedBelow X ↔ ∃ b : ℤ, ∀ n < b, Limits.IsZero (X.X n) := Iff.rfl

/-- Being bounded below is invariant under isomorphism of `ℤ`-indexed chain complexes. -/
lemma isBoundedBelow_of_iso {X Y : ChainComplex C ℤ} (e : X ≅ Y) (hX : IsBoundedBelow X) :
    IsBoundedBelow Y := by
  obtain ⟨b, hb⟩ := hX
  exact ⟨b, fun n hn ↦ (hb n hn).of_iso ((HomologicalComplex.eval C (down ℤ) n).mapIso e).symm⟩

/-- A `ℤ`-indexed chain complex is bounded below if and only if its corresponding cochain complex
under `ChainComplex.cochainComplexEquivalence` is strictly bounded above (`IsStrictlyLE d`). -/
lemma isBoundedBelow_iff_isStrictlyLE_cochainComplexEquivalence (X : ChainComplex C ℤ) :
    IsBoundedBelow X ↔
      ∃ d : ℤ, ((ChainComplex.cochainComplexEquivalence C).functor.obj X).IsStrictlyLE d := by
  let e := ComplexShape.embeddingUpIntDownInt
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨-b, ?_⟩
    rw [CochainComplex.isStrictlyLE_iff]
    intro m hm
    exact (hb (-m) (by omega)).of_iso
      (X.restrictionXIso e (i := m) (i' := -m) (by simp [e]))
  · rintro ⟨d, hd⟩
    rw [CochainComplex.isStrictlyLE_iff] at hd
    refine ⟨-d, fun n hn ↦ ?_⟩
    exact (hd (-n) (by omega)).of_iso
      (X.restrictionXIso e (i := -n) (i' := n) (by simp [e])).symm

/-- Any chain complex concentrated in a single degree `d` is bounded below. -/
lemma isBoundedBelow_single [HasZeroObject C] (A : C) (d : ℤ) :
    IsBoundedBelow ((HomologicalComplex.single C (down ℤ) d).obj A) :=
  ⟨d, fun n hn ↦ HomologicalComplex.isZero_single_obj_X (down ℤ) d A n (ne_of_lt hn)⟩

/-- Any `ℕ`-indexed chain complex extended to `ℤ` along `embeddingDownNatToDownInt` is bounded
below (at `0`). -/
lemma isBoundedBelow_extend_embeddingDownNatToDownInt [HasZeroObject C]
    (K : ChainComplex C ℕ) :
    IsBoundedBelow (K.extend embeddingDownNatToDownInt) := by
  refine ⟨0, fun n hn ↦ K.isZero_extend_X embeddingDownNatToDownInt n (fun k hk ↦ ?_)⟩
  simp only [embeddingDownNatToDownInt_f] at hk
  omega

end BoundedBelow

section CochainEquivalenceBridge

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]

/-- Converting a `ℤ`-indexed chain complex to a `ℤ`-indexed cochain complex via
`ChainComplex.cochainComplexEquivalence` preserves and reflects quasi-isomorphisms. -/
lemma quasiIso_cochainComplexEquivalence_map_iff {K L : ChainComplex 𝒜 ℤ} (f : K ⟶ L) :
    QuasiIso ((ChainComplex.cochainComplexEquivalence 𝒜).functor.map f) ↔ QuasiIso f := by
  let e := ComplexShape.embeddingUpIntDownInt
  change QuasiIso (HomologicalComplex.restrictionMap f e) ↔ QuasiIso f
  have hprev : ∀ j : ℤ, (down ℤ).prev (e.f j) = e.f (j - 1) := fun j ↦
    ComplexShape.prev_eq' (down ℤ) (by simp [e, down, down'_Rel]; omega)
  have hnext : ∀ j : ℤ, (down ℤ).next (e.f j) = e.f (j + 1) := fun j ↦
    ComplexShape.next_eq' (down ℤ) (by simp [e, down, down'_Rel])
  have hnat : ∀ (j : ℤ),
      HomologicalComplex.homologyMap (HomologicalComplex.restrictionMap f e) j ≫
        (L.restrictionHomologyIso e (j - 1) j (j + 1) (by simp) (by simp) rfl rfl rfl
          (hprev j) (hnext j)).hom =
      (K.restrictionHomologyIso e (j - 1) j (j + 1) (by simp) (by simp) rfl rfl rfl
          (hprev j) (hnext j)).hom ≫
        HomologicalComplex.homologyMap f (e.f j) := by
    intro j
    rw [← cancel_epi ((K.restriction e).homologyπ j),
      HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_restrictionHomologyIso_hom,
      HomologicalComplex.homologyπ_restrictionHomologyIso_hom_assoc,
      HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono (L.iCycles (e.f j)), Category.assoc, Category.assoc,
      HomologicalComplex.restrictionCyclesIso_hom_iCycles,
      HomologicalComplex.cyclesMap_i_assoc,
      HomologicalComplex.cyclesMap_i,
      HomologicalComplex.restrictionCyclesIso_hom_iCycles_assoc,
      HomologicalComplex.restrictionMap_f]
    simp [HomologicalComplex.restrictionXIso]
  constructor
  · intro hf
    rw [quasiIso_iff]
    intro n
    have hj : QuasiIsoAt (HomologicalComplex.restrictionMap f e) (-n) := inferInstance
    rw [quasiIsoAt_iff_isIso_homologyMap] at hj ⊢
    have hneg : IsIso (HomologicalComplex.homologyMap f (e.f (-n))) :=
      IsIso.of_isIso_fac_left (hnat (-n)).symm
    have hm : e.f (-n) = n := by simp [e]
    exact hm ▸ hneg
  · intro hf
    rw [quasiIso_iff]
    intro j
    have hj : QuasiIsoAt f (e.f j) := inferInstance
    rw [quasiIsoAt_iff_isIso_homologyMap] at hj ⊢
    exact IsIso.of_isIso_fac_right (hnat j)

/-- Transporting a homotopy along `ChainComplex.cochainComplexEquivalence.inverse` from
`CochainComplex 𝒜 ℤ` back to `ChainComplex 𝒜 ℤ`. -/
private def homotopyOfCochainEquiv {K L : ChainComplex 𝒜 ℤ} {f g : K ⟶ L}
    (h : Homotopy (HomologicalComplex.restrictionMap f ComplexShape.embeddingUpIntDownInt)
      (HomologicalComplex.restrictionMap g ComplexShape.embeddingUpIntDownInt)) :
    Homotopy f g where
  hom p q :=
    (K.restrictionXIso ComplexShape.embeddingUpIntDownInt (i := -p) (i' := p)
        (by simp)).inv ≫
      h.hom (-p) (-q) ≫
      (L.restrictionXIso ComplexShape.embeddingUpIntDownInt (i := -q) (i' := q)
        (by simp)).hom
  zero p q hpq := by
    have h0 : h.hom (-p) (-q) = 0 := h.zero (-p) (-q) (by
      simp only [down, down'_Rel, up, up'_Rel] at hpq ⊢
      omega)
    rw [h0, zero_comp, comp_zero]
  comm n := by
    let e := ComplexShape.embeddingUpIntDownInt
    have hf_neg : ∀ m : ℤ, e.f (-m) = m := fun m ↦ by simp [e]
    have hc := h.comm (-n)
    have heq_sub : -(n - 1) = -n + 1 := by omega
    have heq_add : -(n + 1) = -n - 1 := by omega
    have hdNext : dNext n (fun p q ↦ (K.restrictionXIso e (hf_neg p)).inv ≫
        h.hom (-p) (-q) ≫ (L.restrictionXIso e (hf_neg q)).hom) =
        (K.restrictionXIso e (hf_neg n)).inv ≫ dNext (-n) h.hom ≫
          (L.restrictionXIso e (hf_neg n)).hom := by
      rw [dNext_eq _ (i' := n - 1) (by simp [down, down'_Rel]),
        dNext_eq _ (i' := -n + 1) (by simp [up, up'_Rel])]
      have h1 : K.d n (n - 1) ≫ (K.restrictionXIso e (hf_neg (n - 1))).inv =
          (K.restrictionXIso e (hf_neg n)).inv ≫
            (K.restriction e).d (-n) (-(n - 1)) := by
        rw [K.restriction_d_eq e (hf_neg n) (hf_neg (n - 1)), Iso.inv_hom_id_assoc]
      have h2 : (K.restriction e).d (-n) (-(n - 1)) ≫ h.hom (-(n - 1)) (-n) =
          (K.restriction e).d (-n) (-n + 1) ≫ h.hom (-n + 1) (-n) := by
        rw [heq_sub]
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((K.restriction e).d _ _), h2,
        Category.assoc]
    have hprevD : prevD n (fun p q ↦ (K.restrictionXIso e (hf_neg p)).inv ≫
        h.hom (-p) (-q) ≫ (L.restrictionXIso e (hf_neg q)).hom) =
        (K.restrictionXIso e (hf_neg n)).inv ≫ prevD (-n) h.hom ≫
          (L.restrictionXIso e (hf_neg n)).hom := by
      rw [prevD_eq _ (j' := n + 1) (by simp [down, down'_Rel]),
        prevD_eq _ (j' := -n - 1) (by simp [up, up'_Rel])]
      have h1 : (L.restrictionXIso e (hf_neg (n + 1))).hom ≫ L.d (n + 1) n =
          (L.restriction e).d (-(n + 1)) (-n) ≫ (L.restrictionXIso e (hf_neg n)).hom := by
        rw [L.restriction_d_eq e (hf_neg (n + 1)) (hf_neg n), Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      have h2 : h.hom (-n) (-(n + 1)) ≫ (L.restriction e).d (-(n + 1)) (-n) =
          h.hom (-n) (-n - 1) ≫ (L.restriction e).d (-n - 1) (-n) := by
        rw [heq_add]
      rw [Category.assoc, Category.assoc, h1, ← Category.assoc (h.hom _ _), h2, Category.assoc]
    have hmap : ∀ (φ : K ⟶ L), φ.f n = (K.restrictionXIso e (hf_neg n)).inv ≫
        (HomologicalComplex.restrictionMap φ e).f (-n) ≫
        (L.restrictionXIso e (hf_neg n)).hom := fun φ ↦ by
      rw [HomologicalComplex.restrictionMap_f]
      have haux : ∀ (m : ℤ) (hm : m = n),
          φ.f n = (K.XIsoOfEq hm).inv ≫ φ.f m ≫ (L.XIsoOfEq hm).hom := by
        rintro _ rfl
        simp
      exact haux (e.f (-n)) (hf_neg n)
    rw [hmap f, hmap g, hdNext, hprevD, hc]
    simp only [Preadditive.comp_add, Preadditive.add_comp]
    rfl

end CochainEquivalenceBridge

section BoundedBelowProjectiveResolution

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]
variable {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ]

/-- A bounded-below projective resolution of a `ℤ`-indexed chain complex `X` in an abelian category
`𝒜` consists of a bounded-below chain complex `complex` of projective objects together with a
quasi-isomorphism `π : complex ⟶ X`. -/
structure BoundedBelowProjectiveResolution (X : ChainComplex 𝒜 ℤ) where
  /-- The resolving bounded-below chain complex of projective objects. -/
  complex : ChainComplex 𝒜 ℤ
  /-- The complex vanishes below some degree. -/
  isBoundedBelow : IsBoundedBelow complex
  /-- Every degree of the resolving complex is projective. -/
  projective : ∀ n : ℤ, Projective (complex.X n) := by infer_instance
  /-- The quasi-isomorphism from the resolving complex to `X`. -/
  π : complex ⟶ X
  /-- `π` is a quasi-isomorphism. -/
  quasiIso : QuasiIso π := by infer_instance

attribute [instance] BoundedBelowProjectiveResolution.projective
  BoundedBelowProjectiveResolution.quasiIso

/-- Given a bounded-below projective resolution `P` of `X` and an additive functor `F : 𝒜 ⥤ ℬ`,
the `i`-th hyper-left-derived object `P.hyperLeftDerivedObj F i` is `H_i(F(P_•))`. -/
@[expose]
noncomputable def BoundedBelowProjectiveResolution.hyperLeftDerivedObj
    (F : 𝒜 ⥤ ℬ) [F.Additive] {X : ChainComplex 𝒜 ℤ}
    (P : BoundedBelowProjectiveResolution X) (i : ℤ) : ℬ :=
  ((F.mapHomologicalComplex (down ℤ)).obj P.complex).homology i

/-- Definitional expansion of `BoundedBelowProjectiveResolution.hyperLeftDerivedObj`. -/
lemma BoundedBelowProjectiveResolution.hyperLeftDerivedObj_def
    (F : 𝒜 ⥤ ℬ) [F.Additive] {X : ChainComplex 𝒜 ℤ}
    (P : BoundedBelowProjectiveResolution X) (i : ℤ) :
    P.hyperLeftDerivedObj F i = ((F.mapHomologicalComplex (down ℤ)).obj P.complex).homology i :=
  rfl

open PaperLib.CategoryTheory in
/-- Every bounded-below chain complex in an abelian category with enough projectives admits a
bounded-below projective resolution. -/
theorem exists_boundedBelow_projective_resolution [EnoughProjectives 𝒜]
    (X : ChainComplex 𝒜 ℤ) (hX : IsBoundedBelow X) :
    Nonempty (BoundedBelowProjectiveResolution X) := by
  obtain ⟨d, hd⟩ := (isBoundedBelow_iff_isStrictlyLE_cochainComplexEquivalence X).mp hX
  let X' : CochainComplex.Minus 𝒜 :=
    ⟨(ChainComplex.cochainComplexEquivalence 𝒜).functor.obj X, ⟨d, hd⟩⟩
  have hX'le : X'.obj.IsStrictlyLE d := hd
  obtain ⟨P', hP'le, p', hp'⟩ := PaperLib.CochainComplex.Minus.exists_quasiIso_projective X' d
  let P_coch : CochainComplex 𝒜 ℤ :=
    ((ProjectiveObject.ι 𝒜).mapCochainComplexMinus.obj P').obj
  let P_ch : ChainComplex 𝒜 ℤ := (ChainComplex.cochainComplexEquivalence 𝒜).inverse.obj P_coch
  have hP_proj : ∀ n : ℤ, Projective (P_ch.X n) := fun n ↦ by
    change Projective ((P'.obj.X (-n)).obj)
    exact (P'.obj.X (-n)).property
  have hP_bb : IsBoundedBelow P_ch := by
    rw [CochainComplex.isStrictlyLE_iff] at hP'le
    refine ⟨-d, fun n hn ↦ ?_⟩
    change Limits.IsZero ((ProjectiveObject.ι 𝒜).obj (P'.obj.X (-n)))
    exact (ProjectiveObject.ι 𝒜).map_isZero (hP'le (-n) (by omega))
  let E := ChainComplex.cochainComplexEquivalence 𝒜
  let π_ch : P_ch ⟶ X := E.inverse.map p'.hom ≫ E.unitIso.inv.app X
  have hπ_qiso : QuasiIso π_ch := by
    rw [← quasiIso_cochainComplexEquivalence_map_iff]
    have hfac : E.functor.map π_ch = E.counitIso.hom.app P_coch ≫ p'.hom := by
      dsimp [π_ch]
      rw [Functor.map_comp]
      have htri : E.functor.map (E.unitIso.inv.app X) = E.counitIso.hom.app (E.functor.obj X) := by
        rw [← cancel_epi (E.functor.map (E.unitIso.hom.app X)), ← CategoryTheory.Functor.map_comp,
          Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
        exact (E.functor_unitIso_comp X).symm
      rw [htri]
      exact E.counitIso.hom.naturality p'.hom
    rw [hfac]
    have hp'_qiso : QuasiIso p'.hom := (CochainComplex.Minus.quasiIso_iff _ _).mp hp'
    exact quasiIso_comp _ _
  exact ⟨{
    complex := P_ch
    isBoundedBelow := hP_bb
    projective := hP_proj
    π := π_ch
    quasiIso := hπ_qiso
  }⟩

/-- **Uniqueness up to homotopy equivalence**: any two bounded-below projective resolutions of the
same chain complex `X` are homotopy equivalent. -/
theorem BoundedBelowProjectiveResolution.nonempty_homotopyEquiv {X : ChainComplex 𝒜 ℤ}
    (P Q : BoundedBelowProjectiveResolution X) :
    Nonempty (HomotopyEquiv P.complex Q.complex) := by
  let _ := HasDerivedCategory.standard 𝒜
  let E := ChainComplex.cochainComplexEquivalence 𝒜
  let P' : CochainComplex 𝒜 ℤ := E.functor.obj P.complex
  let Q' : CochainComplex 𝒜 ℤ := E.functor.obj Q.complex
  let X' : CochainComplex 𝒜 ℤ := E.functor.obj X
  obtain ⟨dP, hdP⟩ := (isBoundedBelow_iff_isStrictlyLE_cochainComplexEquivalence P.complex).mp
    P.isBoundedBelow
  obtain ⟨dQ, hdQ⟩ := (isBoundedBelow_iff_isStrictlyLE_cochainComplexEquivalence Q.complex).mp
    Q.isBoundedBelow
  have hP'_proj : ∀ n : ℤ, Projective (P'.X n) := fun n ↦ P.projective (-n)
  have hQ'_proj : ∀ n : ℤ, Projective (Q'.X n) := fun n ↦ Q.projective (-n)
  have _ : P'.IsKProjective := CochainComplex.isKProjective_of_projective P' dP
  have _ : Q'.IsKProjective := CochainComplex.isKProjective_of_projective Q' dQ
  have hP_qiso : QuasiIso (E.functor.map P.π) :=
    (quasiIso_cochainComplexEquivalence_map_iff P.π).mpr P.quasiIso
  have hQ_qiso : QuasiIso (E.functor.map Q.π) :=
    (quasiIso_cochainComplexEquivalence_map_iff Q.π).mpr Q.quasiIso
  have _ : IsIso (DerivedCategory.Q.map (E.functor.map P.π)) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso 𝒜 (.up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).mpr hP_qiso)
  have _ : IsIso (DerivedCategory.Q.map (E.functor.map Q.π)) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso 𝒜 (.up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).mpr hQ_qiso)
  let αD : DerivedCategory.Qh.obj ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj P') ≅
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj Q') :=
    (DerivedCategory.quotientCompQhIso 𝒜).app P' ≪≫
      asIso (DerivedCategory.Q.map (E.functor.map P.π)) ≪≫
      (asIso (DerivedCategory.Q.map (E.functor.map Q.π))).symm ≪≫
      ((DerivedCategory.quotientCompQhIso 𝒜).app Q').symm
  obtain ⟨φK, hφK⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective P'
      ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj Q')).surjective αD.hom
  obtain ⟨ψK, hψK⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective Q'
      ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj P')).surjective αD.inv
  have hφψ : φK ≫ ψK = 𝟙 _ := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective P'
      ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj P')).injective
    rw [CategoryTheory.Functor.map_comp, hφK, hψK, αD.hom_inv_id, CategoryTheory.Functor.map_id]
  have hψφ : ψK ≫ φK = 𝟙 _ := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective Q'
      ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj Q')).injective
    rw [CategoryTheory.Functor.map_comp, hψK, hφK, αD.inv_hom_id, CategoryTheory.Functor.map_id]
  obtain ⟨f', hf'⟩ := (HomotopyCategory.quotient 𝒜 (.up ℤ)).map_surjective φK
  obtain ⟨g', hg'⟩ := (HomotopyCategory.quotient 𝒜 (.up ℤ)).map_surjective ψK
  let f : P.complex ⟶ Q.complex := E.functor.preimage f'
  let g : Q.complex ⟶ P.complex := E.functor.preimage g'
  have hfg' : (HomotopyCategory.quotient 𝒜 (.up ℤ)).map (E.functor.map (f ≫ g)) =
      (HomotopyCategory.quotient 𝒜 (.up ℤ)).map (E.functor.map (𝟙 P.complex)) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage,
      CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_comp,
      hf', hg', hφψ, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hgf' : (HomotopyCategory.quotient 𝒜 (.up ℤ)).map (E.functor.map (g ≫ f)) =
      (HomotopyCategory.quotient 𝒜 (.up ℤ)).map (E.functor.map (𝟙 Q.complex)) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage,
      CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_comp,
      hg', hf', hψφ, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact ⟨{
    hom := f
    inv := g
    homotopyHomInvId := homotopyOfCochainEquiv (HomotopyCategory.homotopyOfEq _ _ hfg')
    homotopyInvHomId := homotopyOfCochainEquiv (HomotopyCategory.homotopyOfEq _ _ hgf')
  }⟩

/-- **Resolution independence of hyper-left-derived objects**: for any additive functor `F : 𝒜 ⥤ ℬ`,
any two bounded-below projective resolutions `P` and `Q` of the same chain complex `X` produce
isomorphic hyper-left-derived objects `P.hyperLeftDerivedObj F i ≅ Q.hyperLeftDerivedObj F i` in
every degree `i : ℤ`. -/
theorem BoundedBelowProjectiveResolution.nonempty_hyperLeftDerivedObj_iso
    (F : 𝒜 ⥤ ℬ) [F.Additive] {X : ChainComplex 𝒜 ℤ}
    (P Q : BoundedBelowProjectiveResolution X) (i : ℤ) :
    Nonempty (P.hyperLeftDerivedObj F i ≅ Q.hyperLeftDerivedObj F i) := by
  obtain ⟨e⟩ := P.nonempty_homotopyEquiv Q
  let isoK : (HomotopyCategory.quotient ℬ (down ℤ)).obj
        ((F.mapHomologicalComplex (down ℤ)).obj P.complex) ≅
      (HomotopyCategory.quotient ℬ (down ℤ)).obj
        ((F.mapHomologicalComplex (down ℤ)).obj Q.complex) :=
    ((F.mapHomotopyCategoryFactors (down ℤ)).app P.complex).symm ≪≫
      (F.mapHomotopyCategory (down ℤ)).mapIso (HomotopyCategory.isoOfHomotopyEquiv e) ≪≫
      (F.mapHomotopyCategoryFactors (down ℤ)).app Q.complex
  exact ⟨((HomotopyCategory.homologyFunctorFactors ℬ (down ℤ) i).app _).symm ≪≫
    (HomotopyCategory.homologyFunctor ℬ (down ℤ) i).mapIso isoK ≪≫
    (HomotopyCategory.homologyFunctorFactors ℬ (down ℤ) i).app _⟩

end BoundedBelowProjectiveResolution

end ChainComplex

section SingleZeroComparison

namespace CategoryTheory

open _root_.CategoryTheory
open PaperLib.ComplexShape PaperLib.ChainComplex

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]
variable {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ]

/-- Extending an ordinary projective resolution `R : ProjectiveResolution A` along
`embeddingDownNatToDownInt` produces a canonical bounded-below projective resolution of the single
complex `(HomologicalComplex.single 𝒜 (down ℤ) 0).obj A`. -/
@[expose]
noncomputable def ProjectiveResolution.toBoundedBelow {A : 𝒜} (R : ProjectiveResolution A) :
    BoundedBelowProjectiveResolution
      ((HomologicalComplex.single 𝒜 (down ℤ) 0).obj A) where
  complex := R.complex.extend embeddingDownNatToDownInt
  isBoundedBelow := isBoundedBelow_extend_embeddingDownNatToDownInt R.complex
  projective := fun _ ↦ inferInstance
  π := HomologicalComplex.extendMap R.π embeddingDownNatToDownInt ≫
    (HomologicalComplex.extendSingleIso embeddingDownNatToDownInt A 0 0 rfl).hom
  quasiIso := inferInstance

/-- The underlying chain complex of `ProjectiveResolution.toBoundedBelow R` is the extension of
`R.complex`. -/
@[simp]
lemma ProjectiveResolution.toBoundedBelow_complex {A : 𝒜} (R : ProjectiveResolution A) :
    (ProjectiveResolution.toBoundedBelow R).complex =
      R.complex.extend embeddingDownNatToDownInt := rfl

/-- The quasi-isomorphism of `ProjectiveResolution.toBoundedBelow R` is the extended resolution
map composed with `extendSingleIso`. -/
@[simp]
lemma ProjectiveResolution.toBoundedBelow_π {A : 𝒜} (R : ProjectiveResolution A) :
    (ProjectiveResolution.toBoundedBelow R).π =
      HomologicalComplex.extendMap R.π embeddingDownNatToDownInt ≫
        (HomologicalComplex.extendSingleIso embeddingDownNatToDownInt A 0 0 rfl).hom := rfl

/-- On the canonical bounded-below projective resolution `ProjectiveResolution.toBoundedBelow R` of
`A[0]`, the `i`-th hyper-left-derived object is explicitly isomorphic to `(F.leftDerived i).obj A`
for every `i : ℕ`. -/
@[expose]
noncomputable def ProjectiveResolution.toBoundedBelowHyperLeftDerivedObjIso
    [HasProjectiveResolutions 𝒜]
    (F : 𝒜 ⥤ ℬ) [F.Additive] {A : 𝒜} (R : ProjectiveResolution A) (i : ℕ) :
    (ProjectiveResolution.toBoundedBelow R).hyperLeftDerivedObj F (i : ℤ) ≅
      (F.leftDerived i).obj A :=
  (HomologicalComplex.homologyFunctor ℬ (down ℤ) (i : ℤ)).mapIso
      (PaperLib.HomologicalComplex.mapExtendIso F embeddingDownNatToDownInt R.complex) ≪≫
    HomologicalComplex.extendHomologyIso
      ((F.mapHomologicalComplex (down ℕ)).obj R.complex) embeddingDownNatToDownInt (j := i) rfl ≪≫
    (R.isoLeftDerivedObj F i).symm

/-- Characterization of `ProjectiveResolution.toBoundedBelowHyperLeftDerivedObjIso` as the composite
of `mapExtendIso`, `extendHomologyIso`, and `(R.isoLeftDerivedObj F i).symm`. -/
lemma ProjectiveResolution.toBoundedBelowHyperLeftDerivedObjIso_def
    [HasProjectiveResolutions 𝒜]
    (F : 𝒜 ⥤ ℬ) [F.Additive] {A : 𝒜} (R : ProjectiveResolution A) (i : ℕ) :
    ProjectiveResolution.toBoundedBelowHyperLeftDerivedObjIso F R i =
      (HomologicalComplex.homologyFunctor ℬ (down ℤ) (i : ℤ)).mapIso
          (PaperLib.HomologicalComplex.mapExtendIso F embeddingDownNatToDownInt R.complex) ≪≫
        HomologicalComplex.extendHomologyIso
          ((F.mapHomologicalComplex (down ℕ)).obj R.complex) embeddingDownNatToDownInt
          (j := i) rfl ≪≫
        (R.isoLeftDerivedObj F i).symm := rfl

/-- On the canonical bounded-below projective resolution `ProjectiveResolution.toBoundedBelow R` of
`A[0]`, every negative-degree hyper-left-derived object vanishes. -/
theorem ProjectiveResolution.isZero_toBoundedBelow_hyperLeftDerivedObj_of_neg
    (F : 𝒜 ⥤ ℬ) [F.Additive] {A : 𝒜} (R : ProjectiveResolution A) {i : ℤ} (hi : i < 0) :
    Limits.IsZero ((ProjectiveResolution.toBoundedBelow R).hyperLeftDerivedObj F i) := by
  have hz : Limits.IsZero
      (((F.mapHomologicalComplex (down ℤ)).obj
        (ProjectiveResolution.toBoundedBelow R).complex).X i) :=
    F.map_isZero (R.complex.isZero_extend_X embeddingDownNatToDownInt i (fun k hk ↦ by
      simp only [embeddingDownNatToDownInt_f] at hk
      omega))
  let K := (F.mapHomologicalComplex (down ℤ)).obj
    (ProjectiveResolution.toBoundedBelow R).complex
  exact (K.exactAt_iff_isZero_homology i).mp (ShortComplex.exact_of_isZero_X₂ _ hz)

end CategoryTheory

namespace ChainComplex.BoundedBelowProjectiveResolution

open _root_.ChainComplex PaperLib.CategoryTheory

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]
variable {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ]

open PaperLib.CategoryTheory.ProjectiveResolution in
/-- **Universal comparison theorem for hyper-left-derived functors on a single degree-0 complex**:
for *every* bounded-below projective resolution `P` of `A[0]`, every additive functor `F : 𝒜 ⥤ ℬ`,
and every `i : ℕ`, we have `P.hyperLeftDerivedObj F (i : ℤ) ≅ (F.leftDerived i).obj A`. -/
theorem nonempty_hyperLeftDerivedObj_single_zero_iso_leftDerived
    [HasProjectiveResolutions 𝒜]
    (F : 𝒜 ⥤ ℬ) [F.Additive] {A : 𝒜}
    (P : BoundedBelowProjectiveResolution ((HomologicalComplex.single 𝒜 (down ℤ) 0).obj A))
    (i : ℕ) :
    Nonempty (P.hyperLeftDerivedObj F (i : ℤ) ≅ (F.leftDerived i).obj A) := by
  let R : ProjectiveResolution A := projectiveResolution A
  obtain ⟨e⟩ := P.nonempty_hyperLeftDerivedObj_iso F (toBoundedBelow R) (i : ℤ)
  exact ⟨e ≪≫ toBoundedBelowHyperLeftDerivedObjIso F R i⟩

open PaperLib.CategoryTheory.ProjectiveResolution in
/-- For *every* bounded-below projective resolution `P` of `A[0]` and every negative integer
`i < 0`, the hyper-left-derived object `P.hyperLeftDerivedObj F i` is zero. -/
theorem isZero_hyperLeftDerivedObj_single_zero_of_neg
    [HasProjectiveResolutions 𝒜]
    (F : 𝒜 ⥤ ℬ) [F.Additive] {A : 𝒜}
    (P : BoundedBelowProjectiveResolution ((HomologicalComplex.single 𝒜 (down ℤ) 0).obj A))
    {i : ℤ} (hi : i < 0) :
    Limits.IsZero (P.hyperLeftDerivedObj F i) := by
  let R : ProjectiveResolution A := projectiveResolution A
  obtain ⟨e⟩ := P.nonempty_hyperLeftDerivedObj_iso F (toBoundedBelow R) i
  exact (isZero_toBoundedBelow_hyperLeftDerivedObj_of_neg F R hi).of_iso e

/-- If `F : 𝒜 ⥤ ℬ` is right exact (`[PreservesFiniteColimits F]`), then for *every* bounded-below
projective resolution `P` of `A[0]`, the degree-zero hyper-left-derived object identifies with
`F.obj A`. -/
theorem nonempty_hyperLeftDerivedObj_single_zero_zero_iso
    [HasProjectiveResolutions 𝒜]
    (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteColimits F] {A : 𝒜}
    (P : BoundedBelowProjectiveResolution ((HomologicalComplex.single 𝒜 (down ℤ) 0).obj A)) :
    Nonempty (P.hyperLeftDerivedObj F 0 ≅ F.obj A) := by
  obtain ⟨e⟩ := P.nonempty_hyperLeftDerivedObj_single_zero_iso_leftDerived F 0
  exact ⟨e ≪≫ (F.leftDerivedZeroIsoSelf.app A)⟩

end ChainComplex.BoundedBelowProjectiveResolution

namespace CategoryTheory

open _root_.CategoryTheory
open PaperLib.ChainComplex

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]
variable {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ]

/-- **Hyper-left-derived functors on a single degree-0 complex agree with ordinary left-derived
functors**: for any object `A` in an abelian category with projective resolutions and any additive
functor `F : 𝒜 ⥤ ℬ`, there exists a bounded-below projective resolution `P` of `A[0]` whose `i`-th
hyper-left-derived object is isomorphic to `(F.leftDerived i).obj A` for every `i : ℕ`. -/
theorem hyperLeftDerived_single_zero_iso_leftDerived
    [HasProjectiveResolutions 𝒜]
    (F : 𝒜 ⥤ ℬ) [F.Additive] (A : 𝒜) (i : ℕ) :
    ∃ (P : BoundedBelowProjectiveResolution
        ((HomologicalComplex.single 𝒜 (down ℤ) 0).obj A)),
      Nonempty (P.hyperLeftDerivedObj F (i : ℤ) ≅ (F.leftDerived i).obj A) :=
  ⟨ProjectiveResolution.toBoundedBelow (projectiveResolution A),
    ⟨ProjectiveResolution.toBoundedBelowHyperLeftDerivedObjIso F (projectiveResolution A) i⟩⟩

section Witnesses

/-- Positive witness in `ModuleCat.{0} ℤ`: for `A = ℤ`, the single complex `A[0]` admits a
bounded-below projective resolution, and for *every* bounded-below projective resolution `P` of
`A[0]`, the degree-zero hyper-left-derived object of the identity functor is nonzero while degrees
`-1` and `1` vanish. -/
private theorem hyperLeftDerived_id_single_zero_int_witness :
    let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    Nonempty (BoundedBelowProjectiveResolution
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (down ℤ) 0).obj A)) ∧
      ∀ (P : BoundedBelowProjectiveResolution
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (down ℤ) 0).obj A)),
        ¬ Limits.IsZero (P.hyperLeftDerivedObj (𝟭 (ModuleCat.{0} ℤ)) 0) ∧
        Limits.IsZero (P.hyperLeftDerivedObj (𝟭 (ModuleCat.{0} ℤ)) (-1)) ∧
        Limits.IsZero (P.hyperLeftDerivedObj (𝟭 (ModuleCat.{0} ℤ)) 1) := by
  let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  refine ⟨⟨ProjectiveResolution.toBoundedBelow (ProjectiveResolution.self A)⟩, fun P ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hzero
    obtain ⟨e⟩ := P.nonempty_hyperLeftDerivedObj_single_zero_zero_iso (𝟭 (ModuleCat.{0} ℤ))
    have hA : Limits.IsZero A := hzero.of_iso e.symm
    have heq : (𝟙 A : A ⟶ A) = 0 := hA.eq_of_src _ _
    have h10 : (1 : ℤ) = 0 := congrArg (fun f : A ⟶ A ↦ f (1 : ℤ)) heq
    exact one_ne_zero h10
  · exact P.isZero_hyperLeftDerivedObj_single_zero_of_neg (𝟭 (ModuleCat.{0} ℤ)) (by omega)
  · obtain ⟨e⟩ := P.nonempty_hyperLeftDerivedObj_single_zero_iso_leftDerived (𝟭 (ModuleCat.{0} ℤ)) 1
    exact (Functor.isZero_leftDerived_obj_projective_succ (𝟭 (ModuleCat.{0} ℤ)) 0 A).of_iso e

/-- Negative witness in `ModuleCat.{0} ℤ`: the constant zero-differential chain complex with `ℤ`
in every integer degree fails `PaperLib.ChainComplex.IsBoundedBelow`. -/
theorem not_isBoundedBelow_const_int :
    let K : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
      { X := fun _ ↦ ModuleCat.of ℤ ℤ
        d := fun _ _ ↦ 0 }
    ¬ IsBoundedBelow K := by
  dsimp only
  rintro ⟨b, hb⟩
  have hz : Limits.IsZero (ModuleCat.of ℤ ℤ) := hb (b - 1) (by omega)
  have heq : (𝟙 (ModuleCat.of ℤ ℤ)) = 0 := hz.eq_of_src _ _
  have h10 : (1 : ℤ) = 0 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f (1 : ℤ)) heq
  exact one_ne_zero h10

end Witnesses

end CategoryTheory

end SingleZeroComparison

end PaperLib
