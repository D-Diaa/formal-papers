module

public import PaperLib.RepresentationTheory.Quiver.ExceptionalSequence.Basic

/-!
# Finite-Copy Biproducts, Universal Extensions, and Evaluation Dichotomies

This module provides the biproduct and evaluation/coevaluation machinery underlying Crawley-Boevey
(1993) and Ringel (1994) mutations of exceptional pairs in `TauCeti.QuiverRep k Q`:

1. **Finite-copy biproduct calculus (`copyRep X d := ⨁ (fun _ : Fin d ↦ X)`)**:
   Pointwise finite-dimensionality (`isFinDim_copyRep`), dimension vector (`dimVector_copyRep`),
   additivity of `Hom` and `ExtZero` (`ExtZero.copyRep_left`, `ExtZero.copyRep_right`,
   `homCopyRepRightEquiv`, `homCopyRepLeftEquiv`), and explicit formulas for the connecting
   homomorphisms of `arrowExtensionComplex`.
2. **Universal cocycles**:
   `universalCocycleLeft` and `universalCocycleRight` assemble finite families of arrow cocycles
   into universal extensions `0 ⟶ Y ⟶ E ⟶ copyRep X d ⟶ 0` and `0 ⟶ copyRep Y d ⟶ E' ⟶ X ⟶ 0`.
3. **Crawley-Boevey / Ringel Evaluation and Coevaluation Dichotomies**:
   For an exceptional pair `(X, Y)` over a quiver with finitely many vertices:
   * If `finrank k (X ⟶ X) = 1`, the canonical evaluation map `ev : copyRep X d ⟶ Y` induced by
     a `k`-basis of `X ⟶ Y` is either a monomorphism or an epimorphism (`mono_or_epi_eval`).
   * If `finrank k (Y ⟶ Y) = 1`, the canonical coevaluation map `coev : X ⟶ copyRep Y d` induced
     by a `k`-basis of `X ⟶ Y` is either a monomorphism or an epimorphism (`mono_or_epi_coeval`).

## Main declarations

* `TauCeti.QuiverRep.copyRep`, `TauCeti.QuiverRep.isFinDim_biproduct_fin`,
  `TauCeti.QuiverRep.isFinDim_copyRep`, `TauCeti.QuiverRep.dimVector_copyRep`,
  `TauCeti.QuiverRep.ExtZero.copyRep_left`, `TauCeti.QuiverRep.ExtZero.copyRep_right`,
  `TauCeti.QuiverRep.hom_copyRep_left_eq_zero`, `TauCeti.QuiverRep.hom_copyRep_right_eq_zero`,
  `TauCeti.QuiverRep.homCopyRepRightEquiv`, `TauCeti.QuiverRep.homCopyRepLeftEquiv`.
* `TauCeti.QuiverRep.extSpaceConnectingRight_arrowExtensionComplex`,
  `TauCeti.QuiverRep.extSpaceConnectingLeft_arrowExtensionComplex`.
* `TauCeti.QuiverRep.universalCocycleLeft`, `TauCeti.QuiverRep.universalCocycleRight`,
  `TauCeti.QuiverRep.homArrowMapLeft_ι_universalCocycleLeft`,
  `TauCeti.QuiverRep.homArrowMapRight_π_universalCocycleRight`.
* `TauCeti.QuiverRep.IsExceptional.exists_smul_id_of_finrank_eq_one`,
  `TauCeti.QuiverRep.IsExceptional.hom_copyRep_right_eq_sum_ι`,
  `TauCeti.QuiverRep.IsExceptional.hom_copyRep_left_eq_sum_π`.
* `TauCeti.QuiverRep.mono_or_epi_eval`, `TauCeti.QuiverRep.mono_or_epi_coeval`.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

/-! ### 1. Finite-Copy Biproducts and Arrow-Extension Connecting Maps -/

section BiproductHelpers
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- The `d`-fold direct sum `X^d := ⨁ (fun _ : Fin d ↦ X)` of a quiver representation. -/
noncomputable abbrev copyRep (X : QuiverRep.{u, v, w, t} k Q) (d : ℕ) :
    QuiverRep.{u, v, w, t} k Q :=
  ⨁ (fun _ : Fin d ↦ X)

private lemma homVertex_comp_apply {L M N : QuiverRep.{u, v, w, t} k Q}
    (f : L ⟶ M) (g : M ⟶ N) (i : Q) (x : vertexSpace k Q L i) :
    homVertex L N (f ≫ g) i x = homVertex M N g i (homVertex L M f i x) := by
  let x' : L.obj ((Paths.of Q).obj i) := x
  have h : ((f ≫ g).app ((Paths.of Q).obj i)).hom x' =
      (g.app ((Paths.of Q).obj i)).hom ((f.app ((Paths.of Q).obj i)).hom x') := by
    rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (homVertex_apply L N (f ≫ g) i x).trans (h.trans
    ((congrArg (fun y ↦ (g.app ((Paths.of Q).obj i)).hom y) (homVertex_apply L M f i x).symm).trans
      (homVertex_apply M N g i (homVertex L M f i x)).symm))

/-- Pointwise finite-dimensionality is preserved by finite biproducts indexed by `Fin d`. -/
theorem isFinDim_biproduct_fin {d : ℕ} {F : Fin d → QuiverRep.{u, v, w, t} k Q}
    (hF : ∀ i : Fin d, IsFinDim k Q (F i)) : IsFinDim k Q (⨁ F) := by
  induction d with
  | zero =>
    have hZ : IsZero (⨁ F) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ Fin.elim0 i)
    exact isFinDim_iff.mpr fun v ↦ by
      let _ : Subsingleton ((⨁ F).obj v) :=
        ModuleCat.subsingleton_of_isZero ((Functor.isZero_iff _).mp hZ v)
      infer_instance
  | succ n ih =>
    let F' : Fin n → QuiverRep.{u, v, w, t} k Q := fun i ↦ F i.succ
    have hF' : IsFinDim k Q (⨁ F') := ih fun i ↦ hF i.succ
    let e : (⨁ F) ≅ F 0 ⊞ (⨁ F') :=
      { hom := biproduct.desc fun i ↦
          Fin.cases biprod.inl (fun j ↦ biproduct.ι F' j ≫ biprod.inr) i
        inv := biprod.desc (biproduct.ι F 0)
          (biproduct.desc fun j ↦ biproduct.ι F j.succ)
        hom_inv_id := by
          apply biproduct.hom_ext'; intro i
          refine Fin.cases ?_ ?_ i
          · rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]
            exact biprod.inl_desc _ _
          · intro j
            rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]
            simp only [Fin.cases_succ, Category.assoc, biprod.inr_desc, biproduct.ι_desc]
        inv_hom_id := by
          apply biprod.hom_ext'
          · rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, biproduct.ι_desc]
            rfl
          · rw [Category.comp_id, ← Category.assoc, biprod.inr_desc]
            apply biproduct.hom_ext'; intro j
            rw [← Category.assoc, biproduct.ι_desc, biproduct.ι_desc]
            rfl }
    have hbiprod : IsFinDim k Q (F 0 ⊞ ⨁ F') := by
      have hS : (ShortComplex.mk (biprod.inl : F 0 ⟶ F 0 ⊞ ⨁ F') biprod.snd
          biprod.inl_snd).ShortExact :=
        ShortComplex.Splitting.shortExact
          { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
            id := biprod.total }
      exact (IsFinDim.isExtensionClosed k Q).1
        ((ExactStructure.abelian_conflation _).mpr hS) (hF 0) hF'
    exact hbiprod.of_iso e.symm

/-- `copyRep X d` is pointwise finite-dimensional whenever `X` is. -/
theorem isFinDim_copyRep {X : QuiverRep.{u, v, w, t} k Q} (hX : IsFinDim k Q X) (d : ℕ) :
    IsFinDim k Q (copyRep X d) :=
  isFinDim_biproduct_fin fun _ ↦ hX

/-- Splitting `copyRep X (n + 1) ≅ X ⊞ copyRep X n`. -/
private noncomputable def copyRepSuccIso (X : QuiverRep.{u, v, w, t} k Q) (n : ℕ) :
    copyRep X (n + 1) ≅ X ⊞ copyRep X n :=
  { hom := biproduct.desc fun i : Fin (n + 1) ↦
      Fin.cases biprod.inl (fun j ↦ biproduct.ι (fun _ : Fin n ↦ X) j ≫ biprod.inr) i
    inv := biprod.desc (biproduct.ι (fun _ : Fin (n + 1) ↦ X) 0)
      (biproduct.desc fun j : Fin n ↦ biproduct.ι (fun _ : Fin (n + 1) ↦ X) j.succ)
    hom_inv_id := by
      apply biproduct.hom_ext'; intro i
      refine Fin.cases ?_ ?_ i
      · rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]; exact biprod.inl_desc _ _
      · intro j
        rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]
        simp only [Fin.cases_succ, Category.assoc, biprod.inr_desc, biproduct.ι_desc]
    inv_hom_id := by
      apply biprod.hom_ext'
      · rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, biproduct.ι_desc]; rfl
      · rw [Category.comp_id, ← Category.assoc, biprod.inr_desc]
        apply biproduct.hom_ext'; intro j
        rw [← Category.assoc, biproduct.ι_desc, biproduct.ι_desc]; rfl }

/-- The dimension vector of `copyRep X d` is `d • dimVector X`. -/
theorem dimVector_copyRep {X : QuiverRep.{u, v, w, t} k Q} (hX : IsFinDim k Q X) (d : ℕ) :
    dimVector (copyRep X d) = d • dimVector X := by
  induction d with
  | zero =>
    have hZ : IsZero (copyRep X 0) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ Fin.elim0 i)
    rw [dimVector_eq_zero_of_isZero hZ, zero_smul]
  | succ n ih =>
    rw [dimVector_eq_of_iso (copyRepSuccIso X n),
      dimVector_biprod X (copyRep X n) (fun i ↦ isFinDim_iff.mp hX i)
        (fun i ↦ isFinDim_iff.mp (isFinDim_copyRep hX n) i),
      ih, succ_nsmul']

/-- `ExtZero` is preserved by taking a finite copy `copyRep X d` in the first variable. -/
theorem ExtZero.copyRep_left {X Y : QuiverRep.{u, v, w, t} k Q} (h : ExtZero X Y) (d : ℕ) :
    ExtZero (copyRep X d) Y := by
  induction d with
  | zero =>
    have hZ : IsZero (copyRep X 0) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ Fin.elim0 i)
    rw [extZero_iff]
    intro c
    refine ⟨0, ?_⟩
    ext i j a x
    let _ : Subsingleton (vertexSpace k Q (copyRep X 0) i) :=
      ModuleCat.subsingleton_of_isZero ((Functor.isZero_iff _).mp hZ ((Paths.of Q).obj i))
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  | succ n ih =>
    have hS : (ShortComplex.mk (biprod.inl : X ⟶ X ⊞ copyRep X n) biprod.snd
        biprod.inl_snd).ShortExact :=
      ShortComplex.Splitting.shortExact
        { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
          id := biprod.total }
    exact (extZero_congr (copyRepSuccIso X n) (Iso.refl Y)).mpr
      (ExtZero.of_shortExact_left hS h ih)

/-- `ExtZero` is preserved by taking a finite copy `copyRep Y d` in the second variable. -/
theorem ExtZero.copyRep_right {X Y : QuiverRep.{u, v, w, t} k Q} (h : ExtZero X Y) (d : ℕ) :
    ExtZero X (copyRep Y d) := by
  induction d with
  | zero =>
    have hZ : IsZero (copyRep Y 0) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ Fin.elim0 i)
    rw [extZero_iff]
    intro c
    refine ⟨0, ?_⟩
    ext i j a x
    let _ : Subsingleton (vertexSpace k Q (copyRep Y 0) j) :=
      ModuleCat.subsingleton_of_isZero ((Functor.isZero_iff _).mp hZ ((Paths.of Q).obj j))
    exact Subsingleton.elim _ _
  | succ n ih =>
    have hS : (ShortComplex.mk (biprod.inl : Y ⟶ Y ⊞ copyRep Y n) biprod.snd
        biprod.inl_snd).ShortExact :=
      ShortComplex.Splitting.shortExact
        { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
          id := biprod.total }
    exact (extZero_congr (Iso.refl X) (copyRepSuccIso Y n)).mpr
      (ExtZero.of_shortExact_right hS h ih)

/-- If every morphism `X ⟶ Z` is zero, then every morphism `copyRep X d ⟶ Z` is zero. -/
theorem hom_copyRep_left_eq_zero {X Z : QuiverRep.{u, v, w, t} k Q}
    (h : ∀ f : X ⟶ Z, f = 0) (d : ℕ) (f : copyRep X d ⟶ Z) : f = 0 := by
  apply biproduct.hom_ext'; intro i
  rw [comp_zero]
  exact h (biproduct.ι (fun _ : Fin d ↦ X) i ≫ f)

/-- If every morphism `Z ⟶ Y` is zero, then every morphism `Z ⟶ copyRep Y d` is zero. -/
theorem hom_copyRep_right_eq_zero {Z Y : QuiverRep.{u, v, w, t} k Q}
    (h : ∀ f : Z ⟶ Y, f = 0) (d : ℕ) (f : Z ⟶ copyRep Y d) : f = 0 := by
  apply biproduct.hom_ext; intro i
  rw [zero_comp]
  exact h (f ≫ biproduct.π (fun _ : Fin d ↦ Y) i)

/-- The `k`-linear equivalence `(Z ⟶ copyRep X d) ≃ₗ[k] (Fin d → (Z ⟶ X))`. -/
noncomputable def homCopyRepRightEquiv (Z X : QuiverRep.{u, v, w, t} k Q) (d : ℕ) :
    (Z ⟶ copyRep X d) ≃ₗ[k] (Fin d → (Z ⟶ X)) where
  toFun f i := f ≫ biproduct.π (fun _ : Fin d ↦ X) i
  invFun g := biproduct.lift g
  left_inv f := by apply biproduct.hom_ext; intro i; exact biproduct.lift_π _ i
  right_inv g := by funext i; exact biproduct.lift_π g i
  map_add' _ _ := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := by funext i; exact Linear.smul_comp _ _ _ _ _ _

/-- Applying `homCopyRepRightEquiv` projects onto the `i`-th component. -/
@[simp]
theorem homCopyRepRightEquiv_apply (Z X : QuiverRep.{u, v, w, t} k Q) (d : ℕ)
    (f : Z ⟶ copyRep X d) (i : Fin d) :
    homCopyRepRightEquiv Z X d f i = f ≫ biproduct.π (fun _ : Fin d ↦ X) i := by
  rfl

/-- Applying `(homCopyRepRightEquiv Z X d).symm` forms the biproduct lift. -/
@[simp]
theorem homCopyRepRightEquiv_symm_apply (Z X : QuiverRep.{u, v, w, t} k Q) (d : ℕ)
    (g : Fin d → (Z ⟶ X)) :
    (homCopyRepRightEquiv Z X d).symm g = biproduct.lift g := by
  rfl

/-- The `k`-linear equivalence `(copyRep X d ⟶ Z) ≃ₗ[k] (Fin d → (X ⟶ Z))`. -/
noncomputable def homCopyRepLeftEquiv (X Z : QuiverRep.{u, v, w, t} k Q) (d : ℕ) :
    (copyRep X d ⟶ Z) ≃ₗ[k] (Fin d → (X ⟶ Z)) where
  toFun f i := biproduct.ι (fun _ : Fin d ↦ X) i ≫ f
  invFun g := biproduct.desc g
  left_inv f := by apply biproduct.hom_ext'; intro i; exact biproduct.ι_desc _ i
  right_inv g := by funext i; exact biproduct.ι_desc g i
  map_add' _ _ := by funext i; exact Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := by funext i; exact Linear.comp_smul _ _ _ _ _ _

/-- Applying `homCopyRepLeftEquiv` restricts along the `i`-th inclusion. -/
@[simp]
theorem homCopyRepLeftEquiv_apply (X Z : QuiverRep.{u, v, w, t} k Q) (d : ℕ)
    (f : copyRep X d ⟶ Z) (i : Fin d) :
    homCopyRepLeftEquiv X Z d f i = biproduct.ι (fun _ : Fin d ↦ X) i ≫ f := by
  rfl

/-- Applying `(homCopyRepLeftEquiv X Z d).symm` forms the biproduct desc. -/
@[simp]
theorem homCopyRepLeftEquiv_symm_apply (X Z : QuiverRep.{u, v, w, t} k Q) (d : ℕ)
    (g : Fin d → (X ⟶ Z)) :
    (homCopyRepLeftEquiv X Z d).symm g = biproduct.desc g := by
  rfl

/-- For an arrow extension `S := arrowExtensionComplex M N c`, the covariant connecting map
`δ : (X ⟶ M) →ₗ[k] extSpace X N` sends `φ` to `Submodule.Quotient.mk (homArrowMapLeft φ N c)`. -/
theorem extSpaceConnectingRight_arrowExtensionComplex
    {M N X : QuiverRep.{u, v, w, t} k Q} (c : HomArrow M N) (φ : X ⟶ M) :
    extSpaceConnectingRight (arrowExtensionComplex_shortExact M N c) X φ =
      Submodule.Quotient.mk (homArrowMapLeft φ N c) := by
  let u : HomVertex X (arrowExtension M N c) :=
    fun i ↦ (LinearMap.inr k (vertexSpace k Q N i) (vertexSpace k Q M i)).comp (homVertex X M φ i)
  have hu : homVertexMapRight X (arrowExtensionSnd M N c) u = homVertex X M φ := by
    ext i x
    rw [homVertexMapRight_apply, LinearMap.comp_apply, homVertex_apply]
    exact arrowExtensionSnd_app_apply M N c i (0, homVertex X M φ i x)
  have hc : homArrowMapRight X (arrowExtensionInl M N c) (homArrowMapLeft φ N c) =
      homDifferential X (arrowExtension M N c) u := by
    ext i j a x
    simp only [homArrowMapRight_apply, homArrowMapLeft_apply, homDifferential_apply,
      LinearMap.comp_apply, LinearMap.sub_apply]
    have hlhs : homVertex N (arrowExtension M N c) (arrowExtensionInl M N c) j
        (c i j a (homVertex X M φ i x)) =
        ((c i j a (homVertex X M φ i x), (0 : vertexSpace k Q M j)) :
          vertexSpace k Q N j × vertexSpace k Q M j) := by
      rw [homVertex_apply, arrowExtensionInl_app_apply]
    have hrhs1 : mapₗ k Q (arrowExtension M N c) a.toPath (u i x) =
        ((c i j a (homVertex X M φ i x), mapₗ k Q M a.toPath (homVertex X M φ i x)) :
          vertexSpace k Q N j × vertexSpace k Q M j) := by
      change (arrowExtension M N c).map a.toPath (0, homVertex X M φ i x) = _
      rw [arrowExtension_map_toPath, map_zero, zero_add]
    have hrhs2 : u j (mapₗ k Q X a.toPath x) =
        (((0 : vertexSpace k Q N j), homVertex X M φ j (mapₗ k Q X a.toPath x)) :
          vertexSpace k Q N j × vertexSpace k Q M j) := rfl
    change (homVertex N (arrowExtension M N c) (arrowExtensionInl M N c) j
        (c i j a (homVertex X M φ i x)) : vertexSpace k Q N j × vertexSpace k Q M j) =
      (mapₗ k Q (arrowExtension M N c) a.toPath (u i x) :
          vertexSpace k Q N j × vertexSpace k Q M j) -
        (u j (mapₗ k Q X a.toPath x) : vertexSpace k Q N j × vertexSpace k Q M j)
    rw [hlhs, hrhs1, hrhs2]
    change (c i j a (homVertex X M φ i x), (0 : vertexSpace k Q M j)) =
      (c i j a (homVertex X M φ i x) - 0,
        mapₗ k Q M a.toPath (homVertex X M φ i x) - homVertex X M φ j (mapₗ k Q X a.toPath x))
    exact Prod.ext (sub_zero _).symm
      (by rw [homVertex_naturality X M φ i j a x, sub_self])
  exact extSpaceConnectingRight_eq_mk (arrowExtensionComplex_shortExact M N c) X φ u hu
    (homArrowMapLeft φ N c) hc

/-- For an arrow extension `S := arrowExtensionComplex M N c`, the contravariant connecting map
`δ : (N ⟶ X) →ₗ[k] extSpace M X` sends `φ` to `-Submodule.Quotient.mk (homArrowMapRight M φ c)`. -/
theorem extSpaceConnectingLeft_arrowExtensionComplex
    {M N X : QuiverRep.{u, v, w, t} k Q} (c : HomArrow M N) (φ : N ⟶ X) :
    extSpaceConnectingLeft (arrowExtensionComplex_shortExact M N c) X φ =
      -Submodule.Quotient.mk (homArrowMapRight M φ c) := by
  let u : HomVertex (arrowExtension M N c) X :=
    fun i ↦ (homVertex N X φ i).comp (LinearMap.fst k (vertexSpace k Q N i) (vertexSpace k Q M i))
  have hu : homVertexMapLeft (arrowExtensionInl M N c) X u = homVertex N X φ := by
    ext i x
    rw [homVertexMapLeft_apply, LinearMap.comp_apply, homVertex_apply, arrowExtensionInl_app_apply]
    rfl
  have hc : homArrowMapLeft (arrowExtensionSnd M N c) X (-homArrowMapRight M φ c) =
      homDifferential (arrowExtension M N c) X u := by
    ext i j a p
    let p' : vertexSpace k Q N i × vertexSpace k Q M i := p
    have hsnd : homVertex (arrowExtension M N c) M (arrowExtensionSnd M N c) i p = p'.2 := by
      rw [homVertex_apply]
      exact arrowExtensionSnd_app_apply M N c i p'
    have hmap : mapₗ k Q (arrowExtension M N c) a.toPath p =
        ((mapₗ k Q N a.toPath p'.1 + c i j a p'.2, mapₗ k Q M a.toPath p'.2) :
          vertexSpace k Q N j × vertexSpace k Q M j) :=
      arrowExtension_map_toPath M N c a p'
    rw [homArrowMapLeft_apply, LinearMap.comp_apply, hsnd, Pi.neg_apply, Pi.neg_apply,
      Pi.neg_apply, LinearMap.neg_apply, homArrowMapRight_apply, LinearMap.comp_apply,
      homDifferential_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hmap]
    change -(homVertex N X φ j (c i j a p'.2)) =
      mapₗ k Q X a.toPath (homVertex N X φ i p'.1) -
        homVertex N X φ j (mapₗ k Q N a.toPath p'.1 + c i j a p'.2)
    rw [map_add, homVertex_naturality N X φ i j a p'.1]
    abel
  have hmk : extSpaceConnectingLeft (arrowExtensionComplex_shortExact M N c) X φ =
      Submodule.Quotient.mk (p := (homDifferential M X).range) (-homArrowMapRight M φ c) :=
    extSpaceConnectingLeft_eq_mk (arrowExtensionComplex_shortExact M N c) X φ u hu
      (-homArrowMapRight M φ c) hc
  exact hmk.trans (Submodule.Quotient.mk_neg _)

end BiproductHelpers

/-! ### 2. Universal Cocycles and Evaluation / Coevaluation Dichotomies -/

section UniversalAndEval
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- Given a `d`-tuple of arrow cocycles `c : Fin d → HomArrow X Y`, assemble the universal cocycle
`HomArrow (copyRep X d) Y` sending the `r`-th summand via `c r`. -/
noncomputable def universalCocycleLeft {X Y : QuiverRep.{u, v, w, t} k Q} {d : ℕ}
    (c : Fin d → HomArrow X Y) : HomArrow (copyRep X d) Y :=
  fun i j a ↦
    ∑ r : Fin d, (c r i j a).comp (homVertex (copyRep X d) X (biproduct.π (fun _ : Fin d ↦ X) r) i)

/-- Pulling back `universalCocycleLeft c` along the `r`-th inclusion `biproduct.ι _ r` recovers
`c r`. -/
theorem homArrowMapLeft_ι_universalCocycleLeft {X Y : QuiverRep.{u, v, w, t} k Q} {d : ℕ}
    (c : Fin d → HomArrow X Y) (r : Fin d) :
    homArrowMapLeft (biproduct.ι (fun _ : Fin d ↦ X) r) Y (universalCocycleLeft c) = c r := by
  ext i j a x
  simp only [homArrowMapLeft_apply, universalCocycleLeft, LinearMap.comp_apply,
    LinearMap.sum_apply]
  rw [Finset.sum_eq_single r]
  · have hcomp : homVertex (copyRep X d) X (biproduct.π (fun _ : Fin d ↦ X) r) i
        (homVertex X (copyRep X d) (biproduct.ι (fun _ : Fin d ↦ X) r) i x) = x := by
      rw [← homVertex_comp_apply, biproduct.ι_π_self, homVertex_apply]
      rfl
    rw [hcomp]
  · intro s _ hsr
    have hcomp : homVertex (copyRep X d) X (biproduct.π (fun _ : Fin d ↦ X) s) i
        (homVertex X (copyRep X d) (biproduct.ι (fun _ : Fin d ↦ X) r) i x) = 0 := by
      rw [← homVertex_comp_apply, biproduct.ι_π_ne _ (Ne.symm hsr), homVertex_apply]
      rfl
    rw [hcomp, map_zero]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

/-- Dual universal cocycle `HomArrow X (copyRep Y d)` from `c : Fin d → HomArrow X Y`. -/
noncomputable def universalCocycleRight {X Y : QuiverRep.{u, v, w, t} k Q} {d : ℕ}
    (c : Fin d → HomArrow X Y) : HomArrow X (copyRep Y d) :=
  fun i j a ↦
    ∑ r : Fin d,
      (homVertex Y (copyRep Y d) (biproduct.ι (fun _ : Fin d ↦ Y) r) j).comp (c r i j a)

/-- Pushing forward `universalCocycleRight c` along the `r`-th projection `biproduct.π _ r`
recovers `c r`. -/
theorem homArrowMapRight_π_universalCocycleRight {X Y : QuiverRep.{u, v, w, t} k Q} {d : ℕ}
    (c : Fin d → HomArrow X Y) (r : Fin d) :
    homArrowMapRight X (biproduct.π (fun _ : Fin d ↦ Y) r) (universalCocycleRight c) = c r := by
  ext i j a x
  simp only [homArrowMapRight_apply, universalCocycleRight, LinearMap.comp_apply,
    LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single r]
  · rw [← homVertex_comp_apply, biproduct.ι_π_self, homVertex_apply]
    rfl
  · intro s _ hsr
    rw [← homVertex_comp_apply, biproduct.ι_π_ne _ hsr, homVertex_apply]
    rfl
  · intro hr; exact (hr (Finset.mem_univ r)).elim

/-- If `Module.finrank k (M ⟶ M) = 1` over a quiver with finitely many vertices, then every
endomorphism `f : M ⟶ M` is a scalar multiple `c • 𝟙 M`. -/
theorem IsExceptional.exists_smul_id_of_finrank_eq_one [Finite Q] {M : QuiverRep.{u, v, w, t} k Q}
    (hM : IsExceptional M) (h1 : Module.finrank k (M ⟶ M) = 1) (f : M ⟶ M) :
    ∃ c : k, f = c • 𝟙 M := by
  have _ : FiniteDimensional k (M ⟶ M) := finiteDimensional_hom hM.isFinDim hM.isFinDim
  have hid : (𝟙 M : M ⟶ M) ≠ 0 := fun h0 ↦ hM.not_isZero ((IsZero.iff_id_eq_zero M).mpr h0)
  have hspan : Submodule.span k {(𝟙 M : M ⟶ M)} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hid, h1]
  have hf : f ∈ Submodule.span k {(𝟙 M : M ⟶ M)} := hspan.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
  exact ⟨c, hc.symm⟩

/-- Every morphism `X ⟶ copyRep X d` is a `k`-linear combination of the canonical inclusions
`biproduct.ι _ r` whenever `finrank k (X ⟶ X) = 1`. -/
theorem IsExceptional.hom_copyRep_right_eq_sum_ι [Finite Q] {X : QuiverRep.{u, v, w, t} k Q}
    (hX : IsExceptional X) (h1 : Module.finrank k (X ⟶ X) = 1) {d : ℕ}
    (φ : X ⟶ copyRep X d) :
    ∃ a : Fin d → k, φ = ∑ r : Fin d, a r • biproduct.ι (fun _ : Fin d ↦ X) r := by
  choose a ha using fun r : Fin d ↦
    hX.exists_smul_id_of_finrank_eq_one h1 (φ ≫ biproduct.π (fun _ : Fin d ↦ X) r)
  refine ⟨a, ?_⟩
  apply biproduct.hom_ext; intro s
  rw [ha s, Preadditive.sum_comp, Finset.sum_eq_single s]
  · rw [Linear.smul_comp, biproduct.ι_π_self]
  · intro r _ hrs
    rw [Linear.smul_comp, biproduct.ι_π_ne _ hrs, smul_zero]
  · intro hs; exact (hs (Finset.mem_univ s)).elim

/-- Dually, every morphism `copyRep Y d ⟶ Y` is a `k`-linear combination of the canonical
projections `biproduct.π _ r` whenever `finrank k (Y ⟶ Y) = 1`. -/
theorem IsExceptional.hom_copyRep_left_eq_sum_π [Finite Q] {Y : QuiverRep.{u, v, w, t} k Q}
    (hY : IsExceptional Y) (h1 : Module.finrank k (Y ⟶ Y) = 1) {d : ℕ}
    (φ : copyRep Y d ⟶ Y) :
    ∃ a : Fin d → k, φ = ∑ r : Fin d, a r • biproduct.π (fun _ : Fin d ↦ Y) r := by
  choose a ha using fun r : Fin d ↦
    hY.exists_smul_id_of_finrank_eq_one h1 (biproduct.ι (fun _ : Fin d ↦ Y) r ≫ φ)
  refine ⟨a, ?_⟩
  apply biproduct.hom_ext'; intro s
  rw [ha s, Preadditive.comp_sum, Finset.sum_eq_single s]
  · rw [Linear.comp_smul, biproduct.ι_π_self]
  · intro r _ hrs
    rw [Linear.comp_smul, biproduct.ι_π_ne _ (Ne.symm hrs), smul_zero]
  · intro hs; exact (hs (Finset.mem_univ s)).elim

/-- Helper: split a finite biproduct `⨁ R` as `R j ⊞ ⨁_{t ≠ j} R t`. -/
private noncomputable def biproductSplitAt {n : ℕ} (R : Fin n → QuiverRep.{u, v, w, t} k Q)
    (j : Fin n) : (⨁ R) ≅ R j ⊞ (⨁ fun t : {t : Fin n // t ≠ j} ↦ R t.1) :=
  { hom := biproduct.desc fun t ↦
      if h : t = j then eqToHom (by rw [h]) ≫ biprod.inl
      else biproduct.ι (fun s : {s : Fin n // s ≠ j} ↦ R s.1) ⟨t, h⟩ ≫ biprod.inr
    inv := biprod.desc (biproduct.ι R j)
      (biproduct.desc fun s : {s : Fin n // s ≠ j} ↦ biproduct.ι R s.1)
    hom_inv_id := by
      apply biproduct.hom_ext'; intro t
      rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]
      by_cases h : t = j
      · subst h
        simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, biprod.inl_desc]
      · simp only [dite_eq_right (by intro hc; exact (h hc).elim), Category.assoc, biprod.inr_desc,
          biproduct.ι_desc]
    inv_hom_id := by
      apply biprod.hom_ext'
      · rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, biproduct.ι_desc]
        simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
      · rw [Category.comp_id, ← Category.assoc, biprod.inr_desc]
        apply biproduct.hom_ext'; intro s
        rw [← Category.assoc, biproduct.ι_desc, biproduct.ι_desc,
          dite_eq_right (by intro hc; exact (s.2 hc).elim)] }

/-- Helper: `dimVector (R j) v ≤ dimVector I v` when `eIr : I ≅ ⨁ R`. -/
private lemma dimVector_le_of_biproduct_summand {I : QuiverRep.{u, v, w, t} k Q}
    (hIfd : IsFinDim k Q I) {n : ℕ} {R : Fin n → QuiverRep.{u, v, w, t} k Q}
    (eIr : I ≅ ⨁ R) (j : Fin n) (v : Q) : dimVector (R j) v ≤ dimVector I v := by
  let rem := biproductSplitAt R j
  have hrem_fd : IsFinDim k Q (⨁ fun t : {t : Fin n // t ≠ j} ↦ R t.1) :=
    ((hIfd.of_iso eIr).of_iso rem).of_mono biprod.inr
  have hRj_fd : IsFinDim k Q (R j) := ((hIfd.of_iso eIr).of_iso rem).of_mono biprod.inl
  have hsum := congrFun (dimVector_biprod (R j) (⨁ fun t : {t : Fin n // t ≠ j} ↦ R t.1)
    (fun a ↦ isFinDim_iff.mp hRj_fd a) (fun a ↦ isFinDim_iff.mp hrem_fd a)) v
  rw [dimVector_eq_of_iso eIr, dimVector_eq_of_iso rem, hsum]
  exact Nat.le_add_right _ _

/-- Helper: build `⨁ (Sum.elim P R) ≅ E ⊞ I` from `eE : E ≅ ⨁ P` and `eIr : I ≅ ⨁ R`. -/
private noncomputable def biproductSumElimIso {m n : ℕ}
    {P : Fin m → QuiverRep.{u, v, w, t} k Q} {R : Fin n → QuiverRep.{u, v, w, t} k Q}
    {E I : QuiverRep.{u, v, w, t} k Q} (eE : E ≅ ⨁ P) (eIr : I ≅ ⨁ R) :
    (⨁ Sum.elim P R) ≅ E ⊞ I :=
  let PR : Fin m ⊕ Fin n → QuiverRep.{u, v, w, t} k Q := Sum.elim P R
  let fPR : (⨁ PR) ⟶ E ⊞ I :=
    biproduct.desc fun s ↦ match s with
      | .inl i => biproduct.ι P i ≫ eE.inv ≫ biprod.inl
      | .inr j => biproduct.ι R j ≫ eIr.inv ≫ biprod.inr
  let gE : (⨁ P) ⟶ ⨁ PR := biproduct.desc fun i ↦ biproduct.ι PR (Sum.inl i)
  let gI : (⨁ R) ⟶ ⨁ PR := biproduct.desc fun j ↦ biproduct.ι PR (Sum.inr j)
  let gPR : E ⊞ I ⟶ ⨁ PR := biprod.desc (eE.hom ≫ gE) (eIr.hom ≫ gI)
  have hfPR_inl : ∀ i : Fin m, biproduct.ι PR (Sum.inl i) ≫ fPR =
      biproduct.ι P i ≫ eE.inv ≫ biprod.inl := fun i ↦ biproduct.ι_desc _ (Sum.inl i)
  have hfPR_inr : ∀ j : Fin n, biproduct.ι PR (Sum.inr j) ≫ fPR =
      biproduct.ι R j ≫ eIr.inv ≫ biprod.inr := fun j ↦ biproduct.ι_desc _ (Sum.inr j)
  { hom := fPR
    inv := gPR
    hom_inv_id := by
      apply biproduct.hom_ext'
      rintro (i | j)
      · rw [Category.comp_id, ← Category.assoc, hfPR_inl i]
        have hstep : (biproduct.ι P i ≫ eE.inv ≫ biprod.inl) ≫ gPR =
            biproduct.ι PR (Sum.inl i) := by
          rw [Category.assoc, Category.assoc, biprod.inl_desc, eE.inv_hom_id_assoc]
          exact biproduct.ι_desc (fun i ↦ biproduct.ι PR (Sum.inl i)) i
        exact hstep
      · rw [Category.comp_id, ← Category.assoc, hfPR_inr j]
        have hstep : (biproduct.ι R j ≫ eIr.inv ≫ biprod.inr) ≫ gPR =
            biproduct.ι PR (Sum.inr j) := by
          rw [Category.assoc, Category.assoc, biprod.inr_desc, eIr.inv_hom_id_assoc]
          exact biproduct.ι_desc (fun j ↦ biproduct.ι PR (Sum.inr j)) j
        exact hstep
    inv_hom_id := by
      apply biprod.hom_ext'
      · have hgE : gE ≫ fPR = eE.inv ≫ biprod.inl := by
          apply biproduct.hom_ext'; intro i
          rw [← Category.assoc]
          exact (congrArg (· ≫ fPR)
            (biproduct.ι_desc (fun i ↦ biproduct.ι PR (Sum.inl i)) i)).trans (hfPR_inl i)
        rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, Category.assoc, hgE,
          eE.hom_inv_id_assoc]
      · have hgI : gI ≫ fPR = eIr.inv ≫ biprod.inr := by
          apply biproduct.hom_ext'; intro j
          rw [← Category.assoc]
          exact (congrArg (· ≫ fPR)
            (biproduct.ι_desc (fun j ↦ biproduct.ι PR (Sum.inr j)) j)).trans (hfPR_inr j)
        rw [Category.comp_id, ← Category.assoc, biprod.inr_desc, Category.assoc, hgI,
          eIr.hom_inv_id_assoc] }

/-- **Crawley-Boevey / Ringel Evaluation Dichotomy**: for an exceptional pair `(X, Y)` over a
quiver with finitely many vertices and `finrank k (X ⟶ X) = 1`, let `ev : copyRep X d ⟶ Y` be the
canonical evaluation map induced by a `k`-basis of `X ⟶ Y`. Then `ev` is either a monomorphism or
an epimorphism. -/
theorem mono_or_epi_eval [Finite Q] {X Y : QuiverRep.{u, v, w, t} k Q}
    (hXY : IsExceptionalPair X Y) (h1 : Module.finrank k (X ⟶ X) = 1)
    {d : ℕ} (b : Module.Basis (Fin d) k (X ⟶ Y)) :
    Mono (biproduct.desc b) ∨ Epi (biproduct.desc b) := by
  classical
  let ev : copyRep X d ⟶ Y := biproduct.desc b
  let I : QuiverRep.{u, v, w, t} k Q := image ev
  let p : copyRep X d ⟶ I := factorThruImage ev
  let ι : I ⟶ Y := image.ι ev
  have hfac : p ≫ ι = ev := image.fac ev
  have hXfd : IsFinDim k Q X := hXY.left.isFinDim
  have hYfd : IsFinDim k Q Y := hXY.right.isFinDim
  have hXd_fd : IsFinDim k Q (copyRep X d) := isFinDim_copyRep hXfd d
  have hIfd : IsFinDim k Q I := hYfd.of_mono ι
  by_cases hd0 : d = 0
  · left
    have hZ : IsZero (copyRep X d) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ (hd0 ▸ i).elim0)
    exact ⟨fun _ _ _ ↦ hZ.eq_of_tgt _ _⟩
  · by_cases hIzero : IsZero I
    · exfalso
      have hev0 : ev = 0 := by rw [← hfac, hIzero.eq_of_src ι 0, comp_zero]
      have hb0 : b ⟨0, Nat.pos_of_ne_zero hd0⟩ = 0 := by
        calc b ⟨0, Nat.pos_of_ne_zero hd0⟩
            = biproduct.ι (fun _ : Fin d ↦ X) ⟨0, Nat.pos_of_ne_zero hd0⟩ ≫ ev :=
              (biproduct.ι_desc b ⟨0, Nat.pos_of_ne_zero hd0⟩).symm
          _ = 0 := by rw [hev0, comp_zero]
      exact b.ne_zero ⟨0, Nat.pos_of_ne_zero hd0⟩ hb0
    · let K : QuiverRep.{u, v, w, t} k Q := kernel p
      have hKfd : IsFinDim k Q K := hXd_fd.of_mono (kernel.ι p)
      have hSK : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
          inferInstance inferInstance
      obtain ⟨cI, eI, -, -⟩ := exists_arrowExtension_iso_fixing_ends hSK
      obtain ⟨cY, hcY⟩ := extSpaceMapLeft_surjective_of_mono ι K (Submodule.Quotient.mk cI)
      induction cY using Submodule.Quotient.induction_on with
      | H c =>
        rw [extSpaceMapLeft_mk] at hcY
        obtain ⟨ePull, h1p, h2p⟩ := (exists_arrowExtension_hom_fixing_ends_iff I K _ cI).mpr hcY
        have : IsIso ePull :=
          isIso_of_arrowExtension_fixing_ends (arrowExtensionComplex_shortExact I K cI) _ ePull
            h1p h2p
        let E : QuiverRep.{u, v, w, t} k Q := arrowExtension Y K c
        obtain ⟨hαβ, hMV⟩ := shortExact_pullback_mayerVietoris ι c
        have hIso1 : arrowExtension I K (homArrowMapLeft ι K c) ≅ copyRep X d :=
          asIso ePull ≪≫ eI
        have hExtYXd : ExtZero Y (copyRep X d) := hXY.extZero_right_left.copyRep_right d
        have hExtY : ExtZero Y (arrowExtension I K (homArrowMapLeft ι K c)) :=
          (extZero_congr (Iso.refl Y) hIso1).mpr hExtYXd
        obtain ⟨sp⟩ := hExtY.nonempty_splitting hMV rfl rfl
        have hBiprod : E ⊞ I ≅ copyRep X d ⊞ Y :=
          sp.isoBinaryBiproduct ≪≫ biprod.mapIso hIso1 (Iso.refl Y)
        have hEfd : IsFinDim k Q E :=
          (IsFinDim.isExtensionClosed k Q).1
            ((ExactStructure.abelian_conflation _).mpr (arrowExtensionComplex_shortExact Y K c))
            hKfd hYfd
        obtain ⟨m, P, hP, hPfd, ⟨eE⟩⟩ := exists_indecomposable_iso_biproduct E hEfd
        obtain ⟨n, R, hR, hRfd, ⟨eIr⟩⟩ := exists_indecomposable_iso_biproduct I hIfd
        let PR := Sum.elim P R
        let XdY : Fin d ⊕ Fin 1 → QuiverRep.{u, v, w, t} k Q :=
          Sum.elim (fun _ ↦ X) (fun _ ↦ Y)
        have hPR : ∀ s, Indecomposable (PR s) := fun s ↦ by cases s <;> simp [PR, hP, hR]
        have hXdY : ∀ s, Indecomposable (XdY s) := fun s ↦ by
          cases s <;> simp [XdY, hXY.left.indecomposable, hXY.right.indecomposable]
        have hfdPR : IsFinDim k Q (⨁ PR) :=
          isFinDim_biproduct PR fun s ↦ by
            cases s with
            | inl i => exact hPfd i
            | inr j => exact hRfd j
        let eY1 : Y ≅ copyRep Y 1 :=
          { hom := biproduct.lift fun _ ↦ 𝟙 Y
            inv := biproduct.π (fun _ : Fin 1 ↦ Y) 0
            hom_inv_id := biproduct.lift_π _ 0
            inv_hom_id := by
              apply biproduct.hom_ext; intro i
              rw [Category.id_comp, Category.assoc, biproduct.lift_π, Category.comp_id,
                Fin.eq_zero i] }
        let ePR : (⨁ PR) ≅ E ⊞ I := biproductSumElimIso eE eIr
        let eXdY : copyRep X d ⊞ Y ≅ ⨁ XdY :=
          (biproductSumElimIso (Iso.refl (copyRep X d)) eY1).symm
        obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso hfdPR (ePR ≪≫ hBiprod ≪≫ eXdY)
          hPR hXdY
        by_cases hY_in_I : ∃ j : Fin n, σ (.inr j) = .inr 0
        · right
          obtain ⟨j, hj⟩ := hY_in_I
          obtain ⟨eRj⟩ := hσ (.inr j)
          rw [hj] at eRj
          have hRjY : R j ≅ Y := eRj
          have hYI : ∀ v, dimVector Y v ≤ dimVector I v := fun v ↦ by
            rw [← dimVector_eq_of_iso hRjY]
            exact dimVector_le_of_biproduct_summand hIfd eIr j v
          let C := cokernel ι
          have hSC : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
            ShortComplex.ShortExact.mk'
              (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι))
              inferInstance inferInstance
          have hCfd : IsFinDim k Q C := hYfd.of_epi (cokernel.π ι)
          have hCzero : IsZero C := by
            refine isZero_of_dimVector_eq_zero (fun v ↦ isFinDim_iff.mp hCfd v) ?_
            funext v
            have hadd := congrFun (dimVector_add_of_shortExact hSC
              (fun a ↦ isFinDim_iff.mp hIfd a) (fun a ↦ isFinDim_iff.mp hCfd a)) v
            have hle := hYI v
            change dimVector Y v = dimVector I v + dimVector C v at hadd
            simp only [Pi.zero_apply]
            omega
          have hι_epi : Epi ι := Abelian.epi_of_cokernel_π_eq_zero ι (hCzero.eq_of_tgt _ _)
          change Epi ev
          rw [← hfac]
          exact epi_comp p ι
        · left
          push Not at hY_in_I
          have hRX : ∀ j : Fin n, Nonempty (R j ≅ X) := fun j ↦ by
            obtain ⟨eRj⟩ := hσ (.inr j)
            cases hσj : σ (.inr j) with
            | inl _ => rw [hσj] at eRj; exact ⟨eRj⟩
            | inr u => rw [Fin.eq_zero u] at hσj; exact (hY_in_I j hσj).elim
          let eRX : ∀ j : Fin n, R j ≅ X := fun j ↦ Classical.choice (hRX j)
          let eI_copy : I ≅ copyRep X n :=
            eIr ≪≫
              { hom := biproduct.desc fun j ↦ (eRX j).hom ≫ biproduct.ι (fun _ : Fin n ↦ X) j
                inv := biproduct.desc fun j ↦ (eRX j).inv ≫ biproduct.ι R j
                hom_inv_id := by
                  apply biproduct.hom_ext'; intro j
                  rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc, Category.assoc,
                    biproduct.ι_desc, Iso.hom_inv_id_assoc]
                inv_hom_id := by
                  apply biproduct.hom_ext'; intro j
                  rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc, Category.assoc,
                    biproduct.ι_desc, Iso.inv_hom_id_assoc] }
          have hdn : d ≤ n := by
            let _ : FiniteDimensional k (X ⟶ X) := finiteDimensional_hom hXfd hXfd
            let _ : FiniteDimensional k (X ⟶ copyRep X d) := finiteDimensional_hom hXfd hXd_fd
            let _ : FiniteDimensional k (X ⟶ I) := finiteDimensional_hom hXfd hIfd
            let _ : FiniteDimensional k (X ⟶ copyRep X n) :=
              finiteDimensional_hom hXfd (isFinDim_copyRep hXfd n)
            have hinj : Function.Injective (fun φ : X ⟶ copyRep X d ↦ φ ≫ p) := by
              intro φ₁ φ₂ hφ
              dsimp only at hφ
              have hev_eq : φ₁ ≫ ev = φ₂ ≫ ev := by
                rw [← hfac, ← Category.assoc, ← Category.assoc, hφ]
              obtain ⟨a₁, rfl⟩ := hXY.left.hom_copyRep_right_eq_sum_ι h1 φ₁
              obtain ⟨a₂, rfl⟩ := hXY.left.hom_copyRep_right_eq_sum_ι h1 φ₂
              have hlin : ∑ r : Fin d, a₁ r • b r = ∑ r : Fin d, a₂ r • b r := by
                simpa only [ev, Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_desc]
                  using hev_eq
              have ha : a₁ = a₂ := by
                funext r
                have hdiff0 : ∑ s : Fin d, (a₁ s - a₂ s) • b s = 0 := by
                  simp only [sub_smul, Finset.sum_sub_distrib, hlin, sub_self]
                exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent
                  (fun s ↦ a₁ s - a₂ s) hdiff0 r)
              rw [ha]
            let fLin : (X ⟶ copyRep X d) →ₗ[k] (X ⟶ I) :=
              { toFun := fun φ ↦ φ ≫ p
                map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
                map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _ }
            have hle_fin := LinearMap.finrank_le_finrank_of_injective (f := fLin) hinj
            have hd_rank : Module.finrank k (X ⟶ copyRep X d) = d := by
              rw [(homCopyRepRightEquiv X X d).finrank_eq, Module.finrank_pi_fintype,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h1, mul_one]
            have hn_rank : Module.finrank k (X ⟶ I) = n := by
              let eHom : (X ⟶ I) ≃ₗ[k] (X ⟶ copyRep X n) :=
                { toFun := fun φ ↦ φ ≫ eI_copy.hom
                  invFun := fun ψ ↦ ψ ≫ eI_copy.inv
                  left_inv := fun φ ↦ by simp
                  right_inv := fun ψ ↦ by simp
                  map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
                  map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _ }
              rw [eHom.finrank_eq, (homCopyRepRightEquiv X X n).finrank_eq,
                Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, h1, mul_one]
            omega
          have hKzero : IsZero K := by
            refine isZero_of_dimVector_eq_zero (fun v ↦ isFinDim_iff.mp hKfd v) ?_
            funext v
            have hadd := congrFun (dimVector_add_of_shortExact hSK
              (fun a ↦ isFinDim_iff.mp hKfd a) (fun a ↦ isFinDim_iff.mp hIfd a)) v
            change dimVector (copyRep X d) v = dimVector K v + dimVector I v at hadd
            rw [dimVector_copyRep hXfd d, dimVector_eq_of_iso eI_copy,
              dimVector_copyRep hXfd n] at hadd
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadd ⊢
            have hmul : d * dimVector X v ≤ n * dimVector X v := Nat.mul_le_mul_right _ hdn
            omega
          have hp_mono : Mono p := Abelian.mono_of_kernel_ι_eq_zero p (hKzero.eq_of_src _ _)
          change Mono ev
          rw [← hfac]
          exact mono_comp p ι

/-- **Dual Crawley-Boevey / Ringel Coevaluation Dichotomy**: for an exceptional pair `(X, Y)` over
a quiver with finitely many vertices and `finrank k (Y ⟶ Y) = 1`, let `coev : X ⟶ copyRep Y d` be
the canonical coevaluation map induced by a `k`-basis of `X ⟶ Y`. Then `coev` is either a
monomorphism or an epimorphism. -/
theorem mono_or_epi_coeval [Finite Q] {X Y : QuiverRep.{u, v, w, t} k Q}
    (hXY : IsExceptionalPair X Y) (h1 : Module.finrank k (Y ⟶ Y) = 1)
    {d : ℕ} (b : Module.Basis (Fin d) k (X ⟶ Y)) :
    Mono (biproduct.lift b) ∨ Epi (biproduct.lift b) := by
  classical
  let coev : X ⟶ copyRep Y d := biproduct.lift b
  let I : QuiverRep.{u, v, w, t} k Q := image coev
  let p : X ⟶ I := factorThruImage coev
  let ι : I ⟶ copyRep Y d := image.ι coev
  have hfac : p ≫ ι = coev := image.fac coev
  have hXfd : IsFinDim k Q X := hXY.left.isFinDim
  have hYfd : IsFinDim k Q Y := hXY.right.isFinDim
  have hYd_fd : IsFinDim k Q (copyRep Y d) := isFinDim_copyRep hYfd d
  have hIfd : IsFinDim k Q I := hYd_fd.of_mono ι
  by_cases hd0 : d = 0
  · right
    have hZ : IsZero (copyRep Y d) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ (hd0 ▸ i).elim0)
    exact ⟨fun _ _ _ ↦ hZ.eq_of_src _ _⟩
  · by_cases hIzero : IsZero I
    · exfalso
      have hcoev0 : coev = 0 := by rw [← hfac, hIzero.eq_of_src ι 0, comp_zero]
      have hb0 : b ⟨0, Nat.pos_of_ne_zero hd0⟩ = 0 := by
        calc b ⟨0, Nat.pos_of_ne_zero hd0⟩
            = coev ≫ biproduct.π (fun _ : Fin d ↦ Y) ⟨0, Nat.pos_of_ne_zero hd0⟩ :=
              (biproduct.lift_π b ⟨0, Nat.pos_of_ne_zero hd0⟩).symm
          _ = 0 := by rw [hcoev0, zero_comp]
      exact b.ne_zero ⟨0, Nat.pos_of_ne_zero hd0⟩ hb0
    · let K : QuiverRep.{u, v, w, t} k Q := kernel p
      have hKfd : IsFinDim k Q K := hXfd.of_mono (kernel.ι p)
      have hSK : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
          inferInstance inferInstance
      obtain ⟨cI, eI, -, -⟩ := exists_arrowExtension_iso_fixing_ends hSK
      obtain ⟨cYd, hcYd⟩ := extSpaceMapLeft_surjective_of_mono ι K (Submodule.Quotient.mk cI)
      induction cYd using Submodule.Quotient.induction_on with
      | H c =>
        rw [extSpaceMapLeft_mk] at hcYd
        obtain ⟨ePull, h1p, h2p⟩ := (exists_arrowExtension_hom_fixing_ends_iff I K _ cI).mpr hcYd
        have : IsIso ePull :=
          isIso_of_arrowExtension_fixing_ends (arrowExtensionComplex_shortExact I K cI) _ ePull
            h1p h2p
        let E : QuiverRep.{u, v, w, t} k Q := arrowExtension (copyRep Y d) K c
        obtain ⟨hαβ, hMV⟩ := shortExact_pullback_mayerVietoris ι c
        have hIso1 : arrowExtension I K (homArrowMapLeft ι K c) ≅ X :=
          asIso ePull ≪≫ eI
        have hExtYdX : ExtZero (copyRep Y d) X := hXY.extZero_right_left.copyRep_left d
        have hExtYd : ExtZero (copyRep Y d) (arrowExtension I K (homArrowMapLeft ι K c)) :=
          (extZero_congr (Iso.refl (copyRep Y d)) hIso1).mpr hExtYdX
        obtain ⟨sp⟩ := hExtYd.nonempty_splitting hMV rfl rfl
        have hBiprod : E ⊞ I ≅ X ⊞ copyRep Y d :=
          sp.isoBinaryBiproduct ≪≫ biprod.mapIso hIso1 (Iso.refl (copyRep Y d))
        have hEfd : IsFinDim k Q E :=
          (IsFinDim.isExtensionClosed k Q).1
            ((ExactStructure.abelian_conflation _).mpr
              (arrowExtensionComplex_shortExact (copyRep Y d) K c))
            hKfd hYd_fd
        obtain ⟨m, P, hP, hPfd, ⟨eE⟩⟩ := exists_indecomposable_iso_biproduct E hEfd
        obtain ⟨n, R, hR, hRfd, ⟨eIr⟩⟩ := exists_indecomposable_iso_biproduct I hIfd
        let PR := Sum.elim P R
        let XYd : Fin 1 ⊕ Fin d → QuiverRep.{u, v, w, t} k Q :=
          Sum.elim (fun _ ↦ X) (fun _ ↦ Y)
        have hPR : ∀ s, Indecomposable (PR s) := fun s ↦ by cases s <;> simp [PR, hP, hR]
        have hXYd : ∀ s, Indecomposable (XYd s) := fun s ↦ by
          cases s <;> simp [XYd, hXY.left.indecomposable, hXY.right.indecomposable]
        have hfdPR : IsFinDim k Q (⨁ PR) :=
          isFinDim_biproduct PR fun s ↦ by
            cases s with
            | inl i => exact hPfd i
            | inr j => exact hRfd j
        let eX1 : X ≅ copyRep X 1 :=
          { hom := biproduct.lift fun _ ↦ 𝟙 X
            inv := biproduct.π (fun _ : Fin 1 ↦ X) 0
            hom_inv_id := biproduct.lift_π _ 0
            inv_hom_id := by
              apply biproduct.hom_ext; intro i
              rw [Category.id_comp, Category.assoc, biproduct.lift_π, Category.comp_id,
                Fin.eq_zero i] }
        let ePR : (⨁ PR) ≅ E ⊞ I := biproductSumElimIso eE eIr
        let eXYd : X ⊞ copyRep Y d ≅ ⨁ XYd :=
          (biproductSumElimIso eX1 (Iso.refl (copyRep Y d))).symm
        obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso hfdPR (ePR ≪≫ hBiprod ≪≫ eXYd)
          hPR hXYd
        by_cases hX_in_I : ∃ j : Fin n, σ (.inr j) = .inl 0
        · left
          obtain ⟨j, hj⟩ := hX_in_I
          obtain ⟨eRj⟩ := hσ (.inr j)
          rw [hj] at eRj
          have hRjX : R j ≅ X := eRj
          have hXI : ∀ v, dimVector X v ≤ dimVector I v := fun v ↦ by
            rw [← dimVector_eq_of_iso hRjX]
            exact dimVector_le_of_biproduct_summand hIfd eIr j v
          have hKzero : IsZero K := by
            refine isZero_of_dimVector_eq_zero (fun v ↦ isFinDim_iff.mp hKfd v) ?_
            funext v
            have hadd := congrFun (dimVector_add_of_shortExact hSK
              (fun a ↦ isFinDim_iff.mp hKfd a) (fun a ↦ isFinDim_iff.mp hIfd a)) v
            have hle := hXI v
            change dimVector X v = dimVector K v + dimVector I v at hadd
            simp only [Pi.zero_apply]
            omega
          have hp_mono : Mono p := Abelian.mono_of_kernel_ι_eq_zero p (hKzero.eq_of_src _ _)
          change Mono coev
          rw [← hfac]
          exact mono_comp p ι
        · right
          push Not at hX_in_I
          have hRY : ∀ j : Fin n, Nonempty (R j ≅ Y) := fun j ↦ by
            obtain ⟨eRj⟩ := hσ (.inr j)
            cases hσj : σ (.inr j) with
            | inl u => rw [Fin.eq_zero u] at hσj; exact (hX_in_I j hσj).elim
            | inr _ => rw [hσj] at eRj; exact ⟨eRj⟩
          let eRY : ∀ j : Fin n, R j ≅ Y := fun j ↦ Classical.choice (hRY j)
          let eI_copy : I ≅ copyRep Y n :=
            eIr ≪≫
              { hom := biproduct.desc fun j ↦ (eRY j).hom ≫ biproduct.ι (fun _ : Fin n ↦ Y) j
                inv := biproduct.desc fun j ↦ (eRY j).inv ≫ biproduct.ι R j
                hom_inv_id := by
                  apply biproduct.hom_ext'; intro j
                  rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc, Category.assoc,
                    biproduct.ι_desc, Iso.hom_inv_id_assoc]
                inv_hom_id := by
                  apply biproduct.hom_ext'; intro j
                  rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc, Category.assoc,
                    biproduct.ι_desc, Iso.inv_hom_id_assoc] }
          have hdn : d ≤ n := by
            let _ : FiniteDimensional k (Y ⟶ Y) := finiteDimensional_hom hYfd hYfd
            let _ : FiniteDimensional k (copyRep Y d ⟶ Y) := finiteDimensional_hom hYd_fd hYfd
            let _ : FiniteDimensional k (I ⟶ Y) := finiteDimensional_hom hIfd hYfd
            let _ : FiniteDimensional k (copyRep Y n ⟶ Y) :=
              finiteDimensional_hom (isFinDim_copyRep hYfd n) hYfd
            have hinj : Function.Injective (fun φ : copyRep Y d ⟶ Y ↦ ι ≫ φ) := by
              intro φ₁ φ₂ hφ
              dsimp only at hφ
              have hcoev_eq : coev ≫ φ₁ = coev ≫ φ₂ := by
                rw [← hfac, Category.assoc, Category.assoc, hφ]
              obtain ⟨a₁, rfl⟩ := hXY.right.hom_copyRep_left_eq_sum_π h1 φ₁
              obtain ⟨a₂, rfl⟩ := hXY.right.hom_copyRep_left_eq_sum_π h1 φ₂
              have hlin : ∑ r : Fin d, a₁ r • b r = ∑ r : Fin d, a₂ r • b r := by
                simpa only [coev, Preadditive.comp_sum, Linear.comp_smul, biproduct.lift_π]
                  using hcoev_eq
              have ha : a₁ = a₂ := by
                funext r
                have hdiff0 : ∑ s : Fin d, (a₁ s - a₂ s) • b s = 0 := by
                  simp only [sub_smul, Finset.sum_sub_distrib, hlin, sub_self]
                exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent
                  (fun s ↦ a₁ s - a₂ s) hdiff0 r)
              rw [ha]
            let fLin : (copyRep Y d ⟶ Y) →ₗ[k] (I ⟶ Y) :=
              { toFun := fun φ ↦ ι ≫ φ
                map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
                map_smul' := fun _ _ ↦ Linear.comp_smul _ _ _ _ _ _ }
            have hle_fin := LinearMap.finrank_le_finrank_of_injective (f := fLin) hinj
            have hd_rank : Module.finrank k (copyRep Y d ⟶ Y) = d := by
              rw [(homCopyRepLeftEquiv Y Y d).finrank_eq, Module.finrank_pi_fintype,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h1, mul_one]
            have hn_rank : Module.finrank k (I ⟶ Y) = n := by
              let eHom : (I ⟶ Y) ≃ₗ[k] (copyRep Y n ⟶ Y) :=
                { toFun := fun φ ↦ eI_copy.inv ≫ φ
                  invFun := fun ψ ↦ eI_copy.hom ≫ ψ
                  left_inv := fun φ ↦ by simp
                  right_inv := fun ψ ↦ by simp
                  map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
                  map_smul' := fun _ _ ↦ Linear.comp_smul _ _ _ _ _ _ }
              rw [eHom.finrank_eq, (homCopyRepLeftEquiv Y Y n).finrank_eq,
                Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, h1, mul_one]
            omega
          let C := cokernel ι
          have hSC : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
            ShortComplex.ShortExact.mk'
              (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι))
              inferInstance inferInstance
          have hCfd : IsFinDim k Q C := hYd_fd.of_epi (cokernel.π ι)
          have hCzero : IsZero C := by
            refine isZero_of_dimVector_eq_zero (fun v ↦ isFinDim_iff.mp hCfd v) ?_
            funext v
            have hadd := congrFun (dimVector_add_of_shortExact hSC
              (fun a ↦ isFinDim_iff.mp hIfd a) (fun a ↦ isFinDim_iff.mp hCfd a)) v
            change dimVector (copyRep Y d) v = dimVector I v + dimVector C v at hadd
            rw [dimVector_copyRep hYfd d, dimVector_eq_of_iso eI_copy,
              dimVector_copyRep hYfd n] at hadd
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadd ⊢
            have hmul : d * dimVector Y v ≤ n * dimVector Y v := Nat.mul_le_mul_right _ hdn
            omega
          have hι_epi : Epi ι := Abelian.epi_of_cokernel_π_eq_zero ι (hCzero.eq_of_tgt _ _)
          change Epi coev
          rw [← hfac]
          exact epi_comp p ι

end UniversalAndEval

end TauCeti.QuiverRep
