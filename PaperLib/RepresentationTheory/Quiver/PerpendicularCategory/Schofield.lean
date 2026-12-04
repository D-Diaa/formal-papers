module

public import PaperLib.RepresentationTheory.Quiver.PerpendicularCategory.Gabriel
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.RepresentationTheory.Quiver.ContragredientDuality
import PaperLib.RepresentationTheory.Quiver.PerpendicularCategory.PolynomialPencil
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Schofield's Perpendicular Category Theorem for Acyclic Quivers

Over an algebraically closed field `k` and a finite acyclic quiver `Q`, the finite-dimensional
right and left perpendicular categories `fdRightPerp E` (`E^⊥`) and `fdLeftPerp E` (`^⊥ E`) of any
exceptional representation `E`, and more generally `fdRightPerpFamily X` and `fdLeftPerpFamily X`
of any exceptional sequence `X : Fin r → QuiverRep k Q`, are `k`-linearly equivalent to
`fdRep k Q'` for finite acyclic quivers `Q'` on `|Q₀| - 1` (respectively `|Q₀| - r`) vertices.

## Proof architecture

1. **Small-quiver right perpendicular generator (`exists_small_rightPerp_directed_generator`)**:
   On a small finite acyclic quiver `Q₀ : Type` (`[Quiver.{0} Q₀]`), each vertex projective
   `P i := indecProjRep k Q₀ i` is finite-dimensional and projective in `QuiverRep k Q₀`.
   * *Universal extension*: `0 ⟶ P i ⟶ P̃ i ⟶ E^{d_i} ⟶ 0` with `d_i = dim_k Ext¹(E, P i)` gives
     `ExtZero E (P̃ i)` while preserving `Hom(-, M)` and `Ext¹(-, M)` on `fdRightPerp E`.
   * *Universal evaluation cokernel*: `ev_i : E^{c_i} ⟶ P̃ i` (`c_i = dim_k Hom(E, P̃ i)`) factors
     through `P i`; hereditariness (`ExtZero.of_mono_left`) and Krull–Schmidt force `Mono ev_i`, so
     `Q_i := cokernel ev_i` is `Ext¹`-projective in `fdRightPerp E` representing `(P i ⟶ M)`.
   * *Directed brick generator & rank count*: decomposing `⨁_i Q_i`, deduplicating up to
     isomorphism, and sorting by nondecreasing total dimension yields a directed `fdRightPerp E`-
     projective brick generator `G : Fin m → QuiverRep k Q₀` with `m = Fintype.card Q₀ - 1`.
2. **Universe-polymorphic right perpendicular (`exists_rightPerp_acyclic_quiver_equiv`)**:
   Normalizing `Q` to `SmallQuiver Q`, transporting `G`, and applying
   `exists_acyclic_quiver_equiv_of_directed_generator` yields `Q' : Type v` on `|Q| - 1` vertices.
3. **Left perpendicular via contragredient duality (`exists_leftPerp_acyclic_quiver_equiv`)**:
   `finDimDualFunctor` identifies `(fdLeftPerp E).FullSubcategory` contravariantly with
   `(fdRightPerp (dualRep E)).FullSubcategory` over `Qᵒᵖ`; applying the right-perpendicular theorem
   on `Qᵒᵖ` and taking opposite categories yields `fdRep k Q₁ᵒᵖ`.
4. **Exceptional-sequence induction (`exists_rightPerpFamily_acyclic_quiver_equiv`,
   `exists_leftPerpFamily_acyclic_quiver_equiv`)**:
   Peeling off `X (Fin.last r)` and `X 0` proves `r ≤ Fintype.card Q` and `|Q'| = |Q| - r`.

## Main declarations

* `TauCeti.QuiverRep.exists_rightPerp_acyclic_quiver_equiv`: Schofield's theorem for
  `fdRightPerp E`.
* `TauCeti.QuiverRep.exists_leftPerp_acyclic_quiver_equiv`: Schofield's theorem for `fdLeftPerp E`.
* `TauCeti.QuiverRep.exists_rightPerpFamily_acyclic_quiver_equiv`: family form for
  `fdRightPerpFamily X`.
* `TauCeti.QuiverRep.exists_leftPerpFamily_acyclic_quiver_equiv`: family form for
  `fdLeftPerpFamily X`.
* `TauCeti.QuiverRep.exists_schofield_rightPerp_witness_kronecker`: authentic `[Nontrivial]`
  witness on `Quiver.Kronecker (Fin 2)` over `AlgebraicClosure ℚ`.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open PaperLib.RepresentationTheory.Quiver
open scoped BigOperators ZeroObject

universe u v w v' w'

/-! ### 1. Biproduct & Wide-Subcategory Restriction Helpers -/

section Helpers

variable {k : Type u} [Field k]

private noncomputable def biproductSuccIso {Q : Type v} [Quiver.{w} Q] {n : ℕ}
    (F : Fin (n + 1) → QuiverRep.{u, v, w, u} k Q) :
    (⨁ F) ≅ F 0 ⊞ (⨁ fun s : Fin n ↦ F s.succ) where
  hom := biproduct.desc fun s ↦
    Fin.cases biprod.inl (fun t ↦ biproduct.ι (fun u : Fin n ↦ F u.succ) t ≫ biprod.inr) s
  inv := biprod.desc (biproduct.ι F 0) (biproduct.desc fun t : Fin n ↦ biproduct.ι F t.succ)
  hom_inv_id := by
    apply biproduct.hom_ext'; intro s; refine Fin.cases ?_ ?_ s
    · rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]
      simp only [Fin.cases_zero, biprod.inl_desc]
    · intro t; rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]
      simp only [Fin.cases_succ, Category.assoc, biprod.inr_desc, biproduct.ι_desc]
  inv_hom_id := by
    apply biprod.hom_ext'
    · rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, biproduct.ι_desc]; rfl
    · rw [Category.comp_id, ← Category.assoc, biprod.inr_desc]
      apply biproduct.hom_ext'; intro t
      rw [← Category.assoc, biproduct.ι_desc, biproduct.ι_desc]; rfl

private lemma extZero_biproduct_fin_left {Q : Type v} [Quiver.{w} Q]
    {d : ℕ} {F : Fin d → QuiverRep.{u, v, w, u} k Q} {M : QuiverRep.{u, v, w, u} k Q}
    (hF : ∀ s : Fin d, ExtZero (F s) M) : ExtZero (⨁ F) M := by
  induction d with
  | zero =>
    have hZ : IsZero (⨁ F) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun s ↦ Fin.elim0 s)
    rw [extZero_iff]; intro c; refine ⟨0, ?_⟩; ext i j a x
    let _ : Subsingleton (vertexSpace k Q (⨁ F) i) :=
      ModuleCat.subsingleton_of_isZero ((Functor.isZero_iff _).mp hZ ((Paths.of Q).obj i))
    have hx : x = 0 := Subsingleton.elim x 0; simp [hx]
  | succ n ih =>
    let F' : Fin n → QuiverRep.{u, v, w, u} k Q := fun s ↦ F s.succ
    have hS : (ShortComplex.mk (biprod.inl : F 0 ⟶ F 0 ⊞ ⨁ F') biprod.snd
        biprod.inl_snd).ShortExact :=
      (ShortComplex.Splitting.ofHasBinaryBiproduct (F 0) (⨁ F')).shortExact
    exact (extZero_congr (biproductSuccIso F) (Iso.refl M)).mpr
      (ExtZero.of_shortExact_left hS (hF 0) (ih fun s ↦ hF s.succ))

private lemma dimVector_biproduct_fin_eq {Q : Type v} [Quiver.{w} Q]
    {d : ℕ} (F : Fin d → QuiverRep.{u, v, w, u} k Q) (hF : ∀ s, IsFinDim k Q (F s)) (q : Q) :
    dimVector (⨁ F) q = ∑ s : Fin d, dimVector (F s) q := by
  induction d with
  | zero =>
    have hZ : IsZero (⨁ F) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun s ↦ Fin.elim0 s)
    let _ : Subsingleton ((⨁ F).obj ((Paths.of Q).obj q)) :=
      ModuleCat.subsingleton_of_isZero ((Functor.isZero_iff _).mp hZ _)
    simp [dimVector_apply, Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    let F' : Fin n → QuiverRep.{u, v, w, u} k Q := fun s ↦ F s.succ
    have hF'fd : IsFinDim k Q (⨁ F') := isFinDim_biproduct_fin fun s ↦ hF s.succ
    have hS : (ShortComplex.mk (biprod.inl : F 0 ⟶ F 0 ⊞ ⨁ F') biprod.snd
        biprod.inl_snd).ShortExact :=
      (ShortComplex.Splitting.ofHasBinaryBiproduct (F 0) (⨁ F')).shortExact
    have hadd := congrFun (dimVector_add_of_shortExact hS
      (fun a ↦ isFinDim_iff.mp (hF 0) a) (fun a ↦ isFinDim_iff.mp hF'fd a)) q
    change dimVector (F 0 ⊞ ⨁ F') q = dimVector (F 0) q + dimVector (⨁ F') q at hadd
    rw [congrFun (dimVector_eq_of_iso (biproductSuccIso F)) q, hadd,
      ih F' (fun s ↦ hF s.succ), Fin.sum_univ_succ]

private noncomputable def biproductSumIso {Q : Type v} [Quiver.{w} Q] {m n : ℕ}
    {P : Fin m → QuiverRep.{u, v, w, u} k Q} {R : Fin n → QuiverRep.{u, v, w, u} k Q}
    {A B : QuiverRep.{u, v, w, u} k Q} (eA : A ≅ ⨁ P) (eB : B ≅ ⨁ R) :
    (⨁ Sum.elim P R) ≅ A ⊞ B :=
  let PR : Fin m ⊕ Fin n → QuiverRep.{u, v, w, u} k Q := Sum.elim P R
  let fPR : (⨁ PR) ⟶ A ⊞ B := biproduct.desc fun s ↦ match s with
    | .inl i => biproduct.ι P i ≫ eA.inv ≫ biprod.inl
    | .inr j => biproduct.ι R j ≫ eB.inv ≫ biprod.inr
  let gA : (⨁ P) ⟶ ⨁ PR := biproduct.desc fun i ↦ biproduct.ι PR (Sum.inl i)
  let gB : (⨁ R) ⟶ ⨁ PR := biproduct.desc fun j ↦ biproduct.ι PR (Sum.inr j)
  let gPR : A ⊞ B ⟶ ⨁ PR := biprod.desc (eA.hom ≫ gA) (eB.hom ≫ gB)
  have hfPR_inl : ∀ i : Fin m, biproduct.ι PR (Sum.inl i) ≫ fPR =
      biproduct.ι P i ≫ eA.inv ≫ biprod.inl := fun i ↦ biproduct.ι_desc _ (Sum.inl i)
  have hfPR_inr : ∀ j : Fin n, biproduct.ι PR (Sum.inr j) ≫ fPR =
      biproduct.ι R j ≫ eB.inv ≫ biprod.inr := fun j ↦ biproduct.ι_desc _ (Sum.inr j)
  { hom := fPR, inv := gPR
    hom_inv_id := by
      apply biproduct.hom_ext'; rintro (i | j)
      · rw [Category.comp_id, ← Category.assoc, hfPR_inl i]
        have hstep : (biproduct.ι P i ≫ eA.inv ≫ biprod.inl) ≫ gPR =
            biproduct.ι PR (Sum.inl i) := by
          rw [Category.assoc, Category.assoc, biprod.inl_desc, eA.inv_hom_id_assoc]
          exact biproduct.ι_desc (fun i ↦ biproduct.ι PR (Sum.inl i)) i
        exact hstep
      · rw [Category.comp_id, ← Category.assoc, hfPR_inr j]
        have hstep : (biproduct.ι R j ≫ eB.inv ≫ biprod.inr) ≫ gPR =
            biproduct.ι PR (Sum.inr j) := by
          rw [Category.assoc, Category.assoc, biprod.inr_desc, eB.inv_hom_id_assoc]
          exact biproduct.ι_desc (fun j ↦ biproduct.ι PR (Sum.inr j)) j
        exact hstep
    inv_hom_id := by
      apply biprod.hom_ext'
      · have hgA : gA ≫ fPR = eA.inv ≫ biprod.inl := by
          apply biproduct.hom_ext'; intro i; rw [← Category.assoc]
          exact (congrArg (· ≫ fPR)
            (biproduct.ι_desc (fun i ↦ biproduct.ι PR (Sum.inl i)) i)).trans (hfPR_inl i)
        rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, Category.assoc, hgA,
          eA.hom_inv_id_assoc]
      · have hgB : gB ≫ fPR = eB.inv ≫ biprod.inr := by
          apply biproduct.hom_ext'; intro j; rw [← Category.assoc]
          exact (congrArg (· ≫ fPR)
            (biproduct.ι_desc (fun j ↦ biproduct.ι PR (Sum.inr j)) j)).trans (hfPR_inr j)
        rw [Category.comp_id, ← Category.assoc, biprod.inr_desc, Category.assoc, hgB,
          eB.hom_inv_id_assoc] }

private noncomputable def biproductSplitIso {Q : Type v} [Quiver.{w} Q] {n : ℕ}
    (F : Fin n → QuiverRep.{u, v, w, u} k Q) (j : Fin n) :
    (⨁ F) ≅ F j ⊞ (⨁ fun t : { t : Fin n // t ≠ j } ↦ F t.1) where
  hom := biproduct.desc fun t ↦
    if h : t = j then eqToHom (by rw [h]) ≫ biprod.inl
    else biproduct.ι (fun s : { s : Fin n // s ≠ j } ↦ F s.1) ⟨t, h⟩ ≫ biprod.inr
  inv := biprod.desc (biproduct.ι F j)
    (biproduct.desc fun s : { s : Fin n // s ≠ j } ↦ biproduct.ι F s.1)
  hom_inv_id := by
    apply biproduct.hom_ext'; intro t
    rw [Category.comp_id, ← Category.assoc, biproduct.ι_desc]
    by_cases h : t = j
    · subst h; simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, biprod.inl_desc]
    · simp only [dite_eq_right fun hc ↦ (h hc).elim, Category.assoc, biprod.inr_desc,
        biproduct.ι_desc]
  inv_hom_id := by
    apply biprod.hom_ext'
    · rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, biproduct.ι_desc]
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
    · rw [Category.comp_id, ← Category.assoc, biprod.inr_desc]
      apply biproduct.hom_ext'; intro s
      rw [← Category.assoc, biproduct.ι_desc, biproduct.ι_desc,
        dite_eq_right fun hc ↦ (s.2 hc).elim]

private lemma mono_comp_explicit {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Mono f) (hg : Mono g) : Mono (f ≫ g) :=
  let _ := hf; let _ := hg; mono_comp f g

private lemma exists_restrictWideSubpropertyEquiv
    {Q₁ : Type v} [Quiver.{w} Q₁] {Q₂ : Type v'} [Quiver.{w'} Q₂]
    {W : ObjectProperty (QuiverRep.{u, v, w, u} k Q₁)}
    {R : ObjectProperty (QuiverRep.{u, v', w', u} k Q₂)}
    (Ψ : W.FullSubcategory ≌ R.FullSubcategory) [Ψ.functor.Linear k]
    (P : ObjectProperty (QuiverRep.{u, v, w, u} k Q₁)) [IsWide P]
    (P' : ObjectProperty (QuiverRep.{u, v', w', u} k Q₂)) [IsWide P']
    (hPW : ∀ M, P M → W M) (hP'R : ∀ N, P' N → R N)
    (hiff : ∀ X : W.FullSubcategory, P X.obj ↔ P' (Ψ.functor.obj X).obj) :
    ∃ Φ : P.FullSubcategory ≌ P'.FullSubcategory, Nonempty (Φ.functor.Linear k) := by
  let toW (X : P.FullSubcategory) : W.FullSubcategory := ⟨X.obj, hPW X.obj X.property⟩
  let F : P.FullSubcategory ⥤ P'.FullSubcategory :=
    { obj := fun X ↦ ⟨(Ψ.functor.obj (toW X)).obj, (hiff (toW X)).mp X.property⟩
      map := fun {X₁ X₂} f ↦ ObjectProperty.homMk
        (Ψ.functor.map (ObjectProperty.homMk (X := toW X₁) (Y := toW X₂) f.hom)).hom
      map_id := fun X ↦ ObjectProperty.hom_ext _
        (congrArg (fun m ↦ m.hom) (Ψ.functor.map_id (toW X)))
      map_comp := fun {X₁ X₂ X₃} f g ↦ ObjectProperty.hom_ext _ <| by
        have hm := Ψ.functor.map_comp
          (ObjectProperty.homMk (X := toW X₁) (Y := toW X₂) f.hom)
          (ObjectProperty.homMk (X := toW X₂) (Y := toW X₃) g.hom)
        exact congrArg (fun m ↦ m.hom) hm }
  have hFF : F.FullyFaithful :=
    { preimage := fun g ↦ ObjectProperty.homMk (Ψ.functor.preimage (ObjectProperty.homMk g.hom)).hom
      map_preimage := fun {X₁ X₂} g ↦ ObjectProperty.hom_ext _ <| by
        have hm := Ψ.functor.map_preimage
          (ObjectProperty.homMk (X := Ψ.functor.obj (toW X₁)) (Y := Ψ.functor.obj (toW X₂)) g.hom)
        exact congrArg (fun m ↦ m.hom) hm
      preimage_map := fun f ↦ ObjectProperty.hom_ext _ <| by
        change (Ψ.functor.preimage (ObjectProperty.homMk (F.map f).hom)).hom = f.hom
        have h : ObjectProperty.homMk (X := Ψ.functor.obj (toW _)) (Y := Ψ.functor.obj (toW _))
            (F.map f).hom = Ψ.functor.map (ObjectProperty.homMk f.hom) :=
          ObjectProperty.hom_ext _ rfl
        rw [h, Ψ.functor.preimage_map]; rfl }
  have _ : F.Full := hFF.full; have _ : F.Faithful := hFF.faithful
  have _ : F.EssSurj :=
    { mem_essImage := fun Z ↦ by
        let Zr : R.FullSubcategory := ⟨Z.obj, hP'R Z.obj Z.property⟩
        let Xw : W.FullSubcategory := Ψ.inverse.obj Zr
        have hCounit : (Ψ.functor.obj Xw).obj ≅ Z.obj := R.ι.mapIso (Ψ.counitIso.app Zr)
        exact ⟨⟨Xw.obj, (hiff Xw).mpr (P'.prop_of_iso hCounit.symm Z.property)⟩,
          ⟨ObjectProperty.isoMk _ hCounit⟩⟩ }
  have _ : F.IsEquivalence := {}
  let Φ := F.asEquivalence
  have _ : F.Additive := F.additive_of_preserves_binary_products
  have hLin : Φ.functor.Linear k :=
    { map_smul := fun {X₁ X₂} f c ↦ ObjectProperty.hom_ext _ <| by
        have hm := Functor.map_smul Ψ.functor c
          (ObjectProperty.homMk (X := toW X₁) (Y := toW X₂) f.hom)
        exact congrArg (fun m ↦ m.hom) hm }
  exact ⟨Φ, ⟨hLin⟩⟩

private lemma exists_equivOfSameFullSubcategory {Q : Type v} [Quiver.{w} Q]
    (P R : ObjectProperty (QuiverRep.{u, v, w, u} k Q)) (hPR : ∀ M, P M ↔ R M) :
    ∃ Φ : P.FullSubcategory ≌ R.FullSubcategory, Nonempty (Φ.functor.Linear k) := by
  let F : P.FullSubcategory ⥤ R.FullSubcategory :=
    { obj := fun X ↦ ⟨X.obj, (hPR X.obj).mp X.property⟩
      map := fun f ↦ ObjectProperty.homMk f.hom
      map_id := fun _ ↦ ObjectProperty.hom_ext _ rfl
      map_comp := fun _ _ ↦ ObjectProperty.hom_ext _ rfl }
  have hFF : F.FullyFaithful :=
    { preimage := fun g ↦ ObjectProperty.homMk g.hom
      map_preimage := fun _ ↦ ObjectProperty.hom_ext _ rfl
      preimage_map := fun _ ↦ ObjectProperty.hom_ext _ rfl }
  have _ : F.Full := hFF.full; have _ : F.Faithful := hFF.faithful
  have _ : F.EssSurj :=
    { mem_essImage := fun Y ↦
        ⟨⟨Y.obj, (hPR Y.obj).mpr Y.property⟩, ⟨ObjectProperty.isoMk _ (Iso.refl Y.obj)⟩⟩ }
  have _ : F.IsEquivalence := {}
  let Φ := F.asEquivalence
  have _ : F.Additive := { map_add := fun {_ _ _ _} ↦ ObjectProperty.hom_ext _ rfl }
  exact ⟨Φ, ⟨{ map_smul := fun {_ _ _ _} ↦ ObjectProperty.hom_ext _ rfl }⟩⟩

end Helpers

/-! ### 2. Small-Quiver Directed Projective Generator of `fdRightPerp E` -/

section SmallRightPerp

private lemma finite_path_of_isAcyclic {Q₀ : Type} [Quiver.{0} Q₀] [Finite Q₀]
    [∀ a b : Q₀, Finite (a ⟶ b)] (hAcyc : Quiver.IsAcyclic Q₀) (i j : Q₀) :
    Finite (Quiver.Path i j) := by
  have _ : Finite (Σ a b : Q₀, Quiver.Path a b) := TauCeti.finite_paths_of_isAcyclic hAcyc
  exact Finite.of_injective (fun p : Quiver.Path i j ↦ (⟨i, j, p⟩ : Σ a b : Q₀, Quiver.Path a b))
    fun _ _ h ↦ by
      obtain ⟨-, h1⟩ := Sigma.mk.inj h; obtain ⟨-, h2⟩ := Sigma.mk.inj (eq_of_heq h1)
      exact eq_of_heq h2

private lemma isFinDim_indecProjRep_of_isAcyclic {k : Type u} [Field k]
    {Q₀ : Type} [Quiver.{0} Q₀] [Finite Q₀] [∀ a b : Q₀, Finite (a ⟶ b)]
    (hAcyc : Quiver.IsAcyclic Q₀) (i : Q₀) :
    IsFinDim k Q₀ (indecProjRep k Q₀ i) :=
  isFinDim_iff.mpr fun j ↦ by
    change Q₀ at j; let _ := finite_path_of_isAcyclic hAcyc i j
    exact finiteDimensional_indecProjRep_obj i j

private lemma extZero_indecProjRep {k : Type u} [Field k] {Q₀ : Type} [Quiver.{0} Q₀]
    (i : Q₀) (N : QuiverRep.{u, 0, 0, u} k Q₀) :
    ExtZero (indecProjRep k Q₀ i) N :=
  (extZero_iff_all_extensions_split _ N).mpr fun _ _ _ _ hS ↦ ⟨hS.splittingOfProjective⟩

section SmallConstructions

variable {k : Type u} [Field k] [IsAlgClosed k]
  {Q₀ : Type} [Quiver.{0} Q₀] [Fintype Q₀] [∀ a b : Q₀, Finite (a ⟶ b)]

private noncomputable abbrev projExtRank (E : QuiverRep.{u, 0, 0, u} k Q₀) (i : Q₀) : ℕ :=
  Module.finrank k (extSpace E (indecProjRep k Q₀ i))

private noncomputable abbrev projUnivCocycle (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) (i : Q₀) :
    HomArrow (copyRep E (projExtRank E i)) (indecProjRep k Q₀ i) :=
  let _ : FiniteDimensional k (extSpace E (indecProjRep k Q₀ i)) :=
    finiteDimensional_extSpace hE.isFinDim (isFinDim_indecProjRep_of_isAcyclic hAcyc i)
  let b := Module.finBasis k (extSpace E (indecProjRep k Q₀ i))
  universalCocycleLeft (fun r ↦ Classical.choose (Submodule.Quotient.mk_surjective _ (b r)))

private noncomputable abbrev projUnivExt (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) (i : Q₀) :
    QuiverRep.{u, 0, 0, u} k Q₀ :=
  arrowExtension (copyRep E (projExtRank E i)) (indecProjRep k Q₀ i) (projUnivCocycle hAcyc hE i)

private noncomputable abbrev projUnivInl (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) (i : Q₀) :
    indecProjRep k Q₀ i ⟶ projUnivExt hAcyc hE i :=
  arrowExtensionInl (copyRep E (projExtRank E i)) (indecProjRep k Q₀ i) (projUnivCocycle hAcyc hE i)

private noncomputable abbrev projUnivSnd (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) (i : Q₀) :
    projUnivExt hAcyc hE i ⟶ copyRep E (projExtRank E i) :=
  arrowExtensionSnd (copyRep E (projExtRank E i)) (indecProjRep k Q₀ i) (projUnivCocycle hAcyc hE i)

private lemma projUnivExt_props (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) (i : Q₀) :
    (arrowExtensionComplex (copyRep E (projExtRank E i)) (indecProjRep k Q₀ i)
      (projUnivCocycle hAcyc hE i)).ShortExact ∧
    IsFinDim k Q₀ (projUnivExt hAcyc hE i) ∧
    ExtZero E (projUnivExt hAcyc hE i) ∧
    (∀ f : E ⟶ projUnivExt hAcyc hE i, f ≫ projUnivSnd hAcyc hE i = 0) ∧
    (∀ {M : QuiverRep.{u, 0, 0, u} k Q₀}, IsHomExtOrthogonal E M →
      ExtZero (projUnivExt hAcyc hE i) M ∧
      Function.Bijective (fun g : projUnivExt hAcyc hE i ⟶ M ↦ projUnivInl hAcyc hE i ≫ g)) := by
  let P_i := indecProjRep k Q₀ i
  have hP_fd : IsFinDim k Q₀ P_i := isFinDim_indecProjRep_of_isAcyclic hAcyc i
  let d := projExtRank E i; let coc := projUnivCocycle hAcyc hE i
  have hS : (arrowExtensionComplex (copyRep E d) P_i coc).ShortExact :=
    arrowExtensionComplex_shortExact (copyRep E d) P_i coc
  have hPtilde_fd : IsFinDim k Q₀ (projUnivExt hAcyc hE i) :=
    (mem_fdRep_iff _).mp <| (fdRep k Q₀).prop_X₂_of_shortExact hS
      ((mem_fdRep_iff _).mpr hP_fd) ((mem_fdRep_iff _).mpr (isFinDim_copyRep hE.isFinDim d))
  let _ : FiniteDimensional k (extSpace E P_i) := finiteDimensional_extSpace hE.isFinDim hP_fd
  let b := Module.finBasis k (extSpace E P_i)
  let δ : (E ⟶ copyRep E d) →ₗ[k] extSpace E P_i := extSpaceConnectingRight hS E
  have hδ_ι : ∀ r : Fin d, δ (biproduct.ι (fun _ : Fin d ↦ E) r) = b r := fun r ↦ by
    change extSpaceConnectingRight (arrowExtensionComplex_shortExact (copyRep E d) P_i coc) E
      (biproduct.ι (fun _ : Fin d ↦ E) r) = b r
    rw [extSpaceConnectingRight_arrowExtensionComplex, homArrowMapLeft_ι_universalCocycleLeft]
    exact Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b r))
  have hδ_surj : Function.Surjective δ := fun e ↦
    ⟨∑ r : Fin d, b.repr e r • biproduct.ι (fun _ : Fin d ↦ E) r, by
      rw [map_sum]; simp_rw [map_smul, hδ_ι]; exact b.sum_repr e⟩
  have hδ_inj : Function.Injective δ := by
    rw [injective_iff_map_eq_zero]; intro φ hφ
    obtain ⟨a, rfl⟩ := hE.hom_copyRep_right_eq_sum_ι hE.finrank_hom_self_eq_one φ
    rw [map_sum] at hφ; simp_rw [map_smul, hδ_ι] at hφ
    have ha : ∀ r, a r = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent a hφ
    simp [ha]
  have hExt_E : ExtZero E (projUnivExt hAcyc hE i) := by
    rw [extZero_iff_subsingleton]; refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    have hge : extSpaceMapRight E (projUnivSnd hAcyc hE i) e = 0 :=
      Subsingleton.elim (h := (extZero_iff_subsingleton _ _).mp (hE.extZero.copyRep_right d)) _ _
    obtain ⟨e', rfl⟩ := (extSpace_covariant_exact_ext_to_ext hS E e).mp hge
    obtain ⟨φ, rfl⟩ := hδ_surj e'
    exact (extSpace_covariant_exact_ext_to_ext₁ hS E _).mpr ⟨φ, rfl⟩
  have hHom_g0 : ∀ f : E ⟶ projUnivExt hAcyc hE i, f ≫ projUnivSnd hAcyc hE i = 0 := fun f ↦
    hδ_inj ((extSpace_covariant_exact_hom_to_ext hS E (f ≫ projUnivSnd hAcyc hE i)).mpr ⟨f, rfl⟩
      |>.trans (map_zero δ).symm)
  refine ⟨hS, hPtilde_fd, hExt_E, hHom_g0, fun {M} hM ↦ ?_⟩
  obtain ⟨hM_hom, hM_ext⟩ := (isHomExtOrthogonal_iff E M).mp hM
  refine ⟨ExtZero.of_shortExact_left hS (extZero_indecProjRep i M) (hM_ext.copyRep_left d),
    ⟨fun g₁ g₂ hg ↦ ?_, fun φ ↦ ?_⟩⟩
  · change projUnivInl hAcyc hE i ≫ g₁ = projUnivInl hAcyc hE i ≫ g₂ at hg
    have hsub : projUnivInl hAcyc hE i ≫ (g₁ - g₂) = 0 := by
      rw [Preadditive.comp_sub, hg, sub_self]
    obtain ⟨h, hh⟩ := hom_contravariant_exact hS (g₁ - g₂) hsub
    have hh0 : (h : copyRep E d ⟶ M) = 0 := hom_copyRep_left_eq_zero hM_hom d h
    exact sub_eq_zero.mp (hh.symm.trans
      ((congrArg ((arrowExtensionComplex (copyRep E d) P_i coc).g ≫ ·) hh0).trans comp_zero))
  · have hδM : extSpaceConnectingLeft hS M φ = 0 :=
      Subsingleton.elim (h := (extZero_iff_subsingleton _ _).mp (hM_ext.copyRep_left d)) _ _
    exact (extSpace_contravariant_exact_hom_to_ext hS M φ).mp hδM

private noncomputable abbrev perpProjEval (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) (i : Q₀) :
    copyRep E (Module.finrank k (E ⟶ projUnivExt hAcyc hE i)) ⟶ projUnivExt hAcyc hE i :=
  let _ : FiniteDimensional k (E ⟶ projUnivExt hAcyc hE i) :=
    finiteDimensional_hom hE.isFinDim (projUnivExt_props hAcyc hE i).2.1
  biproduct.desc (Module.finBasis k (E ⟶ projUnivExt hAcyc hE i))

private lemma mono_perpProjEval (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) (i : Q₀) :
    Mono (perpProjEval hAcyc hE i) := by
  classical
  obtain ⟨hS_ext, hPtilde_fd, -, hHom_g0, -⟩ := projUnivExt_props hAcyc hE i
  let Ptilde := projUnivExt hAcyc hE i
  let c := Module.finrank k (E ⟶ Ptilde)
  have hev_g0 : perpProjEval hAcyc hE i ≫ projUnivSnd hAcyc hE i = 0 :=
    biproduct.hom_ext' _ _ fun r ↦ by rw [← Category.assoc, comp_zero]; exact hHom_g0 _
  obtain ⟨ev₀_raw, hev₀_raw⟩ := hom_covariant_exact hS_ext (perpProjEval hAcyc hE i) hev_g0
  let ev₀ : copyRep E c ⟶ indecProjRep k Q₀ i := ev₀_raw
  have hev₀ : ev₀ ≫ projUnivInl hAcyc hE i = perpProjEval hAcyc hE i := hev₀_raw
  suffices hMonoEv0 : Mono ev₀ by
    rw [← hev₀]; exact mono_comp_explicit ev₀ (projUnivInl hAcyc hE i) hMonoEv0 hS_ext.mono_f
  let I := Limits.image ev₀; let p : copyRep E c ⟶ I := factorThruImage ev₀; let K := kernel p
  have hS_ker : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
      inferInstance inferInstance
  obtain ⟨sp⟩ := (ExtZero.of_mono_left (extZero_indecProjRep i K)
    (Limits.image.ι ev₀)).nonempty_splitting hS_ker rfl rfl
  have hKZero : IsZero K := by
    by_contra hKne
    have hK_fd : IsFinDim k Q₀ K := (isFinDim_copyRep hE.isFinDim c).of_mono (kernel.ι p)
    have hI_fd : IsFinDim k Q₀ I :=
      (isFinDim_indecProjRep_of_isAcyclic hAcyc i).of_mono (Limits.image.ι ev₀)
    obtain ⟨mK, PK, hPK_ind, hPK_fd, ⟨eK⟩⟩ := exists_indecomposable_iso_biproduct K hK_fd
    obtain ⟨mI, PI, hPI_ind, hPI_fd, ⟨eI⟩⟩ := exists_indecomposable_iso_biproduct I hI_fd
    have hmK : 0 < mK := by
      by_contra h0; have hm0 : mK = 0 := Nat.eq_zero_of_not_pos h0; subst hm0
      exact hKne <| ((IsZero.iff_id_eq_zero (⨁ PK)).mpr
        (biproduct.hom_ext' _ _ fun s ↦ Fin.elim0 s)).of_iso eK
    let KI := Sum.elim PK PI
    have hKI_ind : ∀ s, Indecomposable (KI s) := fun s ↦ by cases s <;> simp [KI, hPK_ind, hPI_ind]
    have hKI_fd : IsFinDim k Q₀ (⨁ KI) := isFinDim_biproduct KI fun s ↦ by
      cases s with | inl u => exact hPK_fd u | inr v => exact hPI_fd v
    let eTot : (⨁ KI) ≅ copyRep E c := biproductSumIso eK eI ≪≫ sp.isoBinaryBiproduct.symm
    obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso hKI_fd eTot hKI_ind
      (fun _ ↦ hE.indecomposable)
    obtain ⟨eKE⟩ := hσ (.inl ⟨0, hmK⟩)
    let eKE' : PK ⟨0, hmK⟩ ≅ E := eKE
    let ι₀ : PK ⟨0, hmK⟩ ⟶ ⨁ PK := biproduct.ι PK ⟨0, hmK⟩
    have hSplit₀ : SplitMono ι₀ := ⟨biproduct.π PK _, biproduct.ι_π_self _ _⟩
    have hMono2 : Mono (eK.inv ≫ kernel.ι p) := mono_comp eK.inv (kernel.ι p)
    have hMono3 : Mono (ι₀ ≫ (eK.inv ≫ kernel.ι p)) :=
      mono_comp_explicit ι₀ (eK.inv ≫ kernel.ι p) (@SplitMono.mono _ _ _ _ ι₀ hSplit₀) hMono2
    let s_map : E ⟶ copyRep E c := eKE'.inv ≫ (ι₀ ≫ (eK.inv ≫ kernel.ι p))
    have hMonoS : Mono s_map := mono_comp_explicit eKE'.inv _ inferInstance hMono3
    have hs_ev : s_map ≫ perpProjEval hAcyc hE i = 0 := by
      have hm₁ : kernel.ι p ≫ ev₀ = 0 := by
        rw [← Limits.image.fac ev₀, ← Category.assoc, kernel.condition p, zero_comp]
      have hs_ev₀ : s_map ≫ ev₀ = 0 := by
        dsimp only [s_map]
        rw [Category.assoc, Category.assoc, Category.assoc, hm₁, comp_zero, comp_zero, comp_zero]
      rw [← hev₀, ← Category.assoc, hs_ev₀, zero_comp]
    let _ : FiniteDimensional k (E ⟶ Ptilde) := finiteDimensional_hom hE.isFinDim hPtilde_fd
    let b := Module.finBasis k (E ⟶ Ptilde)
    obtain ⟨a, ha⟩ := hE.hom_copyRep_right_eq_sum_ι hE.finrank_hom_self_eq_one s_map
    have hlin : ∑ r : Fin c, a r • b r = 0 := by
      rw [ha] at hs_ev
      simpa only [perpProjEval, Preadditive.sum_comp, Linear.smul_comp,
        biproduct.ι_desc] using hs_ev
    have ha0 : ∀ r, a r = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent a hlin
    have hs0 : s_map = 0 := by simp [ha, ha0]
    have hid0 : (𝟙 E : E ⟶ E) = 0 :=
      (@cancel_mono _ _ _ _ _ s_map hMonoS (𝟙 E) 0).mp (by rw [Category.id_comp, hs0]; simp)
    exact hE.not_isZero ((IsZero.iff_id_eq_zero E).mpr hid0)
  have hMonoP : Mono p := Abelian.mono_of_kernel_ι_eq_zero p (hKZero.eq_of_src _ _)
  rw [← Limits.image.fac ev₀]
  exact mono_comp_explicit p (Limits.image.ι ev₀) hMonoP inferInstance

private noncomputable abbrev perpProjRep (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) (i : Q₀) :
    QuiverRep.{u, 0, 0, u} k Q₀ :=
  cokernel (perpProjEval hAcyc hE i)

private lemma perpProjRep_props (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) (i : Q₀) :
    fdRightPerp E (perpProjRep hAcyc hE i) ∧
    (∀ {M : QuiverRep.{u, 0, 0, u} k Q₀}, fdRightPerp E M → ExtZero (perpProjRep hAcyc hE i) M) ∧
    (∀ {M : QuiverRep.{u, 0, 0, u} k Q₀}, fdRightPerp E M →
      Subsingleton (perpProjRep hAcyc hE i ⟶ M) → Subsingleton (indecProjRep k Q₀ i ⟶ M)) ∧
    ∃ (c d : ℕ), ∀ q : Q₀,
      dimVector (perpProjRep hAcyc hE i) q + c * dimVector E q =
        dimVector (indecProjRep k Q₀ i) q + d * dimVector E q := by
  obtain ⟨hS_ext, hPtilde_fd, hExt_E_Ptilde, -, hPtilde_M⟩ := projUnivExt_props hAcyc hE i
  let Ptilde := projUnivExt hAcyc hE i
  let c := Module.finrank k (E ⟶ Ptilde); let d := projExtRank E i
  let ev := perpProjEval hAcyc hE i; let Q_i := perpProjRep hAcyc hE i
  have _ : Mono ev := mono_perpProjEval hAcyc hE i
  let S_ev := ShortComplex.mk ev (cokernel.π ev) (cokernel.condition ev)
  have hS_ev : S_ev.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ev))
      inferInstance inferInstance
  have hQi_fd : IsFinDim k Q₀ Q_i := hPtilde_fd.of_epi (cokernel.π ev)
  let _ : FiniteDimensional k (E ⟶ Ptilde) := finiteDimensional_hom hE.isFinDim hPtilde_fd
  let b := Module.finBasis k (E ⟶ Ptilde)
  have hev_surj : ∀ ψ : E ⟶ Ptilde, ∃ φ : E ⟶ copyRep E c, φ ≫ ev = ψ := fun ψ ↦
    ⟨∑ r : Fin c, b.repr ψ r • biproduct.ι (fun _ : Fin c ↦ E) r, by
      simp only [ev, perpProjEval, Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_desc]
      exact b.sum_repr ψ⟩
  have hExt_E_Qi : ExtZero E Q_i := hExt_E_Ptilde.of_epi_right (cokernel.π ev)
  have hHom_E_Qi : ∀ f : E ⟶ Q_i, f = 0 := fun f ↦ by
    have hδ0 : extSpaceConnectingRight hS_ev E f = 0 :=
      Subsingleton.elim (h := (extZero_iff_subsingleton _ _).mp (hE.extZero.copyRep_right c)) _ _
    obtain ⟨ψ, hψ⟩ := (extSpace_covariant_exact_hom_to_ext hS_ev E f).mp hδ0
    obtain ⟨φ, rfl⟩ := hev_surj ψ
    rw [← hψ, Category.assoc]; change φ ≫ S_ev.f ≫ S_ev.g = 0; rw [S_ev.zero, comp_zero]
  have hQi_mem : fdRightPerp E Q_i := (mem_fdRightPerp_iff E Q_i).mpr
    ⟨hQi_fd, (isHomExtOrthogonal_iff E Q_i).mpr ⟨hHom_E_Qi, hExt_E_Qi⟩⟩
  have hQi_ext : ∀ {M : QuiverRep.{u, 0, 0, u} k Q₀}, fdRightPerp E M → ExtZero Q_i M := by
    intro M hM; obtain ⟨-, hM_orth⟩ := (mem_fdRightPerp_iff E M).mp hM
    obtain ⟨hM_hom, -⟩ := (isHomExtOrthogonal_iff E M).mp hM_orth
    rw [extZero_iff_subsingleton]; refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    have hge : extSpaceMapLeft S_ev.g M e = 0 :=
      Subsingleton.elim (h := (extZero_iff_subsingleton _ M).mp (hPtilde_M hM_orth).1) _ _
    obtain ⟨φ, rfl⟩ := (extSpace_contravariant_exact_ext_to_ext₃ hS_ev M e).mp hge
    rw [hom_copyRep_left_eq_zero hM_hom c φ, map_zero]
  have hQi_sub : ∀ {M : QuiverRep.{u, 0, 0, u} k Q₀}, fdRightPerp E M →
      Subsingleton (Q_i ⟶ M) → Subsingleton (indecProjRep k Q₀ i ⟶ M) := by
    intro M hM hSub; obtain ⟨-, hM_orth⟩ := (mem_fdRightPerp_iff E M).mp hM
    obtain ⟨hM_hom, -⟩ := (isHomExtOrthogonal_iff E M).mp hM_orth
    refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
    obtain ⟨ψ, hψ⟩ := (hPtilde_M hM_orth).2.2 φ
    change projUnivInl hAcyc hE i ≫ ψ = φ at hψ
    obtain ⟨g, hg⟩ := hom_contravariant_exact hS_ev ψ (hom_copyRep_left_eq_zero hM_hom c (ev ≫ ψ))
    have hg0 : (g : Q_i ⟶ M) = 0 := Subsingleton.elim g 0
    have hψ0 : ψ = 0 := by rw [← hg, hg0, comp_zero]
    rw [← hψ, hψ0, comp_zero]
  refine ⟨hQi_mem, hQi_ext, hQi_sub, c, d, fun q ↦ ?_⟩
  have hP_fd : IsFinDim k Q₀ (indecProjRep k Q₀ i) := isFinDim_indecProjRep_of_isAcyclic hAcyc i
  have h1 := congrFun (dimVector_add_of_shortExact hS_ext
    (fun a ↦ isFinDim_iff.mp hP_fd a)
    (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hE.isFinDim d) a)) q
  have h2 := congrFun (dimVector_add_of_shortExact hS_ev
    (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hE.isFinDim c) a)
    (fun a ↦ isFinDim_iff.mp hQi_fd a)) q
  change dimVector Ptilde q = dimVector (indecProjRep k Q₀ i) q + dimVector (copyRep E d) q at h1
  change dimVector Ptilde q =
    dimVector (copyRep E c) q + dimVector (perpProjRep hAcyc hE i) q at h2
  rw [dimVector_copyRep hE.isFinDim d] at h1; rw [dimVector_copyRep hE.isFinDim c] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2; omega

end SmallConstructions

section SmallEuler

private def ratEuler {Q₀ : Type} [Quiver.{0} Q₀] [Fintype Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
    (x y : Q₀ → ℚ) : ℚ :=
  (∑ q : Q₀, x q * y q) - ∑ a : Q₀, ∑ b : Q₀, (Fintype.card (a ⟶ b) : ℚ) * (x a * y b)

private lemma ratEuler_intCast {Q₀ : Type} [Quiver.{0} Q₀] [Fintype Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] (x y : Q₀ → ℤ) :
    ratEuler (fun q ↦ (x q : ℚ)) (fun q ↦ (y q : ℚ)) = (eulerForm Q₀ x y : ℚ) := by
  rw [ratEuler, eulerForm_eq_sum_card]; push_cast; rfl

private lemma ratEuler_sum_right {Q₀ : Type} [Quiver.{0} Q₀] [Fintype Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] {n : ℕ} (x : Q₀ → ℚ) (c : Fin n → ℚ) (f : Fin n → (Q₀ → ℚ)) :
    ratEuler x (∑ s : Fin n, c s • f s) = ∑ s : Fin n, c s * ratEuler x (f s) := by
  simp only [ratEuler, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
  rw [Finset.sum_sub_distrib]; congr 1
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp_rw [Finset.mul_sum]
    have h1 : (∑ a : Q₀, ∑ b : Q₀, ∑ s : Fin n,
        (Fintype.card (a ⟶ b) : ℚ) * (x a * (c s * f s b))) =
        ∑ a : Q₀, ∑ s : Fin n, ∑ b : Q₀,
          c s * ((Fintype.card (a ⟶ b) : ℚ) * (x a * f s b)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    exact h1.trans Finset.sum_comm

private lemma ratEuler_sum_left {Q₀ : Type} [Quiver.{0} Q₀] [Fintype Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] (c : Q₀ → ℚ) (f : Q₀ → (Q₀ → ℚ)) (y : Q₀ → ℚ) :
    ratEuler (∑ i : Q₀, c i • f i) y = ∑ i : Q₀, c i * ratEuler (f i) y := by
  simp only [ratEuler, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
  rw [Finset.sum_sub_distrib]; congr 1
  · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    have h1 : (∑ a : Q₀, ∑ b : Q₀, ∑ i : Q₀,
        (Fintype.card (a ⟶ b) : ℚ) * (c i * f i a * y b)) =
        ∑ a : Q₀, ∑ i : Q₀, ∑ b : Q₀,
          c i * ((Fintype.card (a ⟶ b) : ℚ) * (f i a * y b)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    exact h1.trans Finset.sum_comm

end SmallEuler

private lemma exists_small_rightPerp_directed_generator
    {k : Type u} [Field k] [IsAlgClosed k]
    {Q₀ : Type} [Quiver.{0} Q₀] [Fintype Q₀] [∀ a b : Q₀, Finite (a ⟶ b)]
    (hAcyc : Quiver.IsAcyclic Q₀)
    {E : QuiverRep.{u, 0, 0, u} k Q₀} (hE : IsExceptional E) :
    1 ≤ Fintype.card Q₀ ∧
    ∃ (G : Fin (Fintype.card Q₀ - 1) → QuiverRep.{u, 0, 0, u} k Q₀),
      IsDirectedWideGenerator (fdRightPerp E) G := by
  classical
  let _ : ∀ a b : Q₀, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  have hCardPos : 1 ≤ Fintype.card Q₀ := by
    by_contra h0; have hEmpty : IsEmpty Q₀ := Fintype.card_eq_zero_iff.mp (by omega)
    exact hE.not_isZero ((Functor.isZero_iff E).mpr fun q ↦ by
      change Q₀ at q; exact IsEmpty.elim hEmpty q)
  let n := Fintype.card Q₀
  let vEqv : Fin n ≃ Q₀ := (Fintype.equivFin Q₀).symm
  let Q_fam : Fin n → QuiverRep.{u, 0, 0, u} k Q₀ := fun t ↦ perpProjRep hAcyc hE (vEqv t)
  have hQ_props := fun i : Q₀ ↦ perpProjRep_props hAcyc hE i
  let Q_tot : QuiverRep.{u, 0, 0, u} k Q₀ := ⨁ Q_fam
  have hQtot_fd : IsFinDim k Q₀ Q_tot :=
    isFinDim_biproduct_fin fun t ↦ ((mem_fdRightPerp_iff E _).mp (hQ_props (vEqv t)).1).1
  have hQtot_mem : fdRightPerp E Q_tot := by
    let Qs : Fin n → (fdRightPerp E).FullSubcategory := fun t ↦ ⟨Q_fam t, (hQ_props (vEqv t)).1⟩
    exact (fdRightPerp E).prop_of_iso ((fdRightPerp E).ι.mapBiproduct Qs) (⨁ Qs).property
  have hQtot_ext : ∀ {M : QuiverRep.{u, 0, 0, u} k Q₀}, fdRightPerp E M → ExtZero Q_tot M :=
    fun hM ↦ extZero_biproduct_fin_left fun t ↦ (hQ_props (vEqv t)).2.1 hM
  obtain ⟨r_raw, R, hR_ind, hR_fd, ⟨eQtot⟩⟩ := exists_indecomposable_iso_biproduct Q_tot hQtot_fd
  obtain ⟨-, hQtot_orth⟩ := (mem_fdRightPerp_iff E Q_tot).mp hQtot_mem
  obtain ⟨hQtot_hom, hQtot_extE⟩ := (isHomExtOrthogonal_iff E Q_tot).mp hQtot_orth
  have hR_mem : ∀ s : Fin r_raw, fdRightPerp E (R s) := fun s ↦ by
    let inc : R s ⟶ Q_tot := biproduct.ι R s ≫ eQtot.inv
    let prj : Q_tot ⟶ R s := eQtot.hom ≫ biproduct.π R s
    have _ : SplitMono (biproduct.ι R s) := ⟨biproduct.π R s, biproduct.ι_π_self R s⟩
    have _ : SplitEpi (biproduct.π R s) := ⟨biproduct.ι R s, biproduct.ι_π_self R s⟩
    have _ : Mono inc := mono_comp _ _; have _ : Epi prj := epi_comp _ _
    exact (mem_fdRightPerp_iff E (R s)).mpr ⟨hR_fd s,
      (isHomExtOrthogonal_iff E (R s)).mpr
        ⟨fun f ↦ (cancel_mono inc).mp ((hQtot_hom (f ≫ inc)).trans zero_comp.symm),
         hQtot_extE.of_epi_right prj⟩⟩
  have hR_ext : ∀ (s : Fin r_raw) {M : QuiverRep.{u, 0, 0, u} k Q₀},
      fdRightPerp E M → ExtZero (R s) M := fun s {_} hM ↦ by
    have _ : SplitMono (biproduct.ι R s) := ⟨biproduct.π R s, biproduct.ι_π_self R s⟩
    have _ : Mono (biproduct.ι R s ≫ eQtot.inv) := mono_comp _ _
    exact (hQtot_ext hM).of_mono_left (biproduct.ι R s ≫ eQtot.inv)
  have hR_exc : ∀ s : Fin r_raw, IsExceptional (R s) := fun s ↦
    (isExceptional_iff (R s)).mpr ⟨hR_fd s, hR_ind s, hR_ext s (hR_mem s)⟩
  let reps : Finset (Fin r_raw) :=
    Finset.univ.filter fun s ↦ ∀ s' < s, ¬ Nonempty (R s' ≅ R s)
  have h_to_rep : ∀ t : Fin r_raw, ∃ s ∈ reps, Nonempty (R s ≅ R t) := fun t ↦ by
    let St : Finset (Fin r_raw) := Finset.univ.filter fun s ↦ Nonempty (R s ≅ R t)
    have hne : St.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨Iso.refl _⟩⟩⟩
    obtain ⟨-, ⟨e_st⟩⟩ := Finset.mem_filter.mp (St.min'_mem hne)
    refine ⟨St.min' hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s' hs' ⟨e_s'⟩ ↦ ?_⟩, ⟨e_st⟩⟩
    exact not_le_of_gt hs'
      (St.min'_le s' (Finset.mem_filter.mpr ⟨Finset.mem_univ s', ⟨e_s' ≪≫ e_st⟩⟩))
  have h_rep_noniso : ∀ {s₁ s₂ : Fin r_raw}, s₁ ∈ reps → s₂ ∈ reps → s₁ ≠ s₂ →
      ¬ Nonempty (R s₁ ≅ R s₂) := by
    intro s₁ s₂ hs₁ hs₂ hne ⟨e⟩
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact (Finset.mem_filter.mp hs₂).2 s₁ hlt ⟨e⟩
    · exact hne rfl
    · exact (Finset.mem_filter.mp hs₁).2 s₂ hgt ⟨e.symm⟩
  let m := Fintype.card { s : Fin r_raw // s ∈ reps }
  let eRep0 : Fin m ≃ { s : Fin r_raw // s ∈ reps } := (Fintype.equivFin _).symm
  let totDim (M : QuiverRep.{u, 0, 0, u} k Q₀) : ℕ := ∑ q : Q₀, dimVector M q
  let key0 : Fin m → ℕ := fun a ↦ totDim (R (eRep0 a).1)
  let idx : Fin m ≃ { s : Fin r_raw // s ∈ reps } := (Tuple.sort key0).trans eRep0
  let G : Fin m → QuiverRep.{u, 0, 0, u} k Q₀ := fun a ↦ R (idx a).1
  have hG_mono_dim : ∀ ⦃a b : Fin m⦄, b ≤ a → totDim (G b) ≤ totDim (G a) :=
    fun a b hba ↦ Tuple.monotone_sort key0 hba
  have hG_noniso : ∀ ⦃a b : Fin m⦄, a ≠ b → ¬ Nonempty (G a ≅ G b) := fun a b hab ↦
    h_rep_noniso (idx a).2 (idx b).2 fun h ↦ hab (idx.injective (Subtype.ext h))
  have hR_iso_G : ∀ t : Fin r_raw, ∃ a : Fin m, Nonempty (R t ≅ G a) := fun t ↦ by
    obtain ⟨s, hs, ⟨e⟩⟩ := h_to_rep t
    exact ⟨idx.symm ⟨s, hs⟩, ⟨e.symm ≪≫ eqToIso (by simp [G])⟩⟩
  have hG_mem : ∀ a : Fin m, fdRightPerp E (G a) := fun a ↦ hR_mem (idx a).1
  have hG_exc : ∀ a : Fin m, IsExceptional (G a) := fun a ↦ hR_exc (idx a).1
  have hG_ext : ∀ ⦃a : Fin m⦄ ⦃M : QuiverRep.{u, 0, 0, u} k Q₀⦄,
      fdRightPerp E M → ExtZero (G a) M := fun a _ hM ↦ hR_ext (idx a).1 hM
  have hG_dir : ∀ ⦃i j : Fin m⦄, j < i → Subsingleton (G i ⟶ G j) := by
    intro i j hij; refine subsingleton_of_forall_eq 0 fun f ↦ ?_; by_contra hf
    let I := Limits.image f; let p : G i ⟶ I := factorThruImage f; let K := kernel p
    have hS_ker : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
        inferInstance inferInstance
    obtain ⟨hGi_fd, hGi_orth⟩ := (mem_fdRightPerp_iff E (G i)).mp (hG_mem i)
    obtain ⟨hGj_fd, hGj_orth⟩ := (mem_fdRightPerp_iff E (G j)).mp (hG_mem j)
    obtain ⟨-, hGi_extE⟩ := (isHomExtOrthogonal_iff E (G i)).mp hGi_orth
    obtain ⟨hGj_homE, -⟩ := (isHomExtOrthogonal_iff E (G j)).mp hGj_orth
    have hI_orth : IsHomExtOrthogonal E I := (isHomExtOrthogonal_iff E I).mpr
      ⟨fun φ ↦ (cancel_mono (Limits.image.ι f)).mp
        ((hGj_homE (φ ≫ Limits.image.ι f)).trans zero_comp.symm), hGi_extE.of_epi_right p⟩
    have hK_mem : fdRightPerp E K := (mem_fdRightPerp_iff E K).mpr
      ⟨hGi_fd.of_mono (kernel.ι p),
       (isHomExtOrthogonal_shortExact_right hS_ker E).2.2 hGi_orth hI_orth⟩
    obtain ⟨sp⟩ := (ExtZero.of_mono_left (hG_ext hK_mem)
      (Limits.image.ι f)).nonempty_splitting hS_ker rfl rfl
    have hI_ne : ¬ IsZero I := fun hI0 ↦ hf (by
      rw [← Limits.image.fac f, hI0.eq_of_src (Limits.image.ι f) 0, comp_zero])
    have hK_zero : IsZero K :=
      ((hG_exc i).indecomposable.2 K I sp.isoBinaryBiproduct).resolve_right hI_ne
    have hMonoP : Mono p := Abelian.mono_of_kernel_ι_eq_zero p (hK_zero.eq_of_src _ _)
    have _ : Mono f := by
      rw [← Limits.image.fac f]; exact mono_comp_explicit p (Limits.image.ι f) hMonoP inferInstance
    have hdim_le : ∀ q : Q₀, dimVector (G i) q ≤ dimVector (G j) q := fun q ↦ by
      have hinj : Function.Injective (f.app ((Paths.of Q₀).obj q)).hom :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      let _ : FiniteDimensional k ((G j).obj ((Paths.of Q₀).obj q)) := isFinDim_iff.mp hGj_fd q
      simpa only [dimVector_apply] using LinearMap.finrank_le_finrank_of_injective hinj
    have hdim_ne : dimVector (G i) ≠ dimVector (G j) := fun heq ↦ by
      have _ : IsIso f := isIso_of_mono_of_dimVector_eq hGi_fd hGj_fd heq f
      exact hG_noniso (ne_of_gt hij) ⟨asIso f⟩
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Q₀, dimVector (G i) q₀ < dimVector (G j) q₀ := by
      by_contra! hall; exact hdim_ne (funext fun q ↦ le_antisymm (hdim_le q) (hall q))
    exact not_lt_of_ge (hG_mono_dim (le_of_lt hij))
      (Finset.sum_lt_sum (fun q _ ↦ hdim_le q) ⟨q₀, Finset.mem_univ q₀, hq₀⟩)
  let qDim (M : QuiverRep.{u, 0, 0, u} k Q₀) : Q₀ → ℚ := fun q ↦ ((dimVector M q : ℤ) : ℚ)
  let fam : Fin (m + 1) → (Q₀ → ℚ) := Fin.lastCases (qDim E) (fun a ↦ qDim (G a))
  have hPair_diag : ∀ s : Fin (m + 1), ratEuler (fam s) (fam s) = 1 := fun s ↦ by
    refine Fin.lastCases ?_ ?_ s
    · simp only [fam, Fin.lastCases_last, qDim]
      rw [ratEuler_intCast, hE.eulerForm_self_eq_one]; norm_num
    · intro a; simp only [fam, Fin.lastCases_castSucc, qDim]
      rw [ratEuler_intCast, (hG_exc a).eulerForm_self_eq_one]; norm_num
  have hPair_lt : ∀ {s t : Fin (m + 1)}, t < s → ratEuler (fam s) (fam t) = 0 := by
    intro s t; refine Fin.lastCases ?_ ?_ s
    · refine Fin.lastCases (fun hlt ↦ absurd hlt (lt_irrefl _)) (fun a _ ↦ ?_) t
      simp only [fam, Fin.lastCases_last, Fin.lastCases_castSucc, qDim]; rw [ratEuler_intCast]
      obtain ⟨hGa_fd, hGa_orth⟩ := (mem_fdRightPerp_iff E (G a)).mp (hG_mem a)
      obtain ⟨hGa_hom, hGa_ext⟩ := (isHomExtOrthogonal_iff E (G a)).mp hGa_orth
      have _ : Subsingleton (E ⟶ G a) := subsingleton_of_forall_eq 0 hGa_hom
      have _ : Subsingleton (extSpace E (G a)) := (extZero_iff_subsingleton _ _).mp hGa_ext
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hE.isFinDim hGa_fd,
        Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]; simp
    · intro a; refine Fin.lastCases
        (fun hlt ↦ absurd (lt_trans (Fin.castSucc_lt_last a) hlt) (lt_irrefl _)) (fun b hba ↦ ?_) t
      simp only [fam, Fin.lastCases_castSucc, qDim]; rw [ratEuler_intCast]
      have _ : Subsingleton (G a ⟶ G b) := hG_dir (Fin.castSucc_lt_castSucc_iff.mp hba)
      have _ : Subsingleton (extSpace (G a) (G b)) :=
        (extZero_iff_subsingleton _ _).mp (hG_ext (hG_mem b))
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext (hG_exc a).isFinDim (hG_exc b).isFinDim,
        Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]; simp
  have hFam_li : LinearIndependent ℚ fam := by
    rw [Fintype.linearIndependent_iff]; intro coeff hsum
    have hZero : ∀ (k_step : ℕ) (s : Fin (m + 1)), m - s.val = k_step → coeff s = 0 := by
      intro k_step; induction k_step using Nat.strongRecOn with
      | ind k_step ih =>
        intro s hs
        have h0 : ratEuler (fam s) (∑ t : Fin (m + 1), coeff t • fam t) = 0 := by
          rw [hsum]; simp [ratEuler]
        rw [ratEuler_sum_right, Finset.sum_eq_single s] at h0
        · rwa [hPair_diag s, mul_one] at h0
        · intro t _ hts; rcases lt_trichotomy t s with hlt | rfl | hgt
          · rw [hPair_lt hlt, mul_zero]
          · exact absurd rfl hts
          · rw [ih (m - t.val) (by omega) t rfl, zero_mul]
        · simp
    exact fun s ↦ hZero (m - s.val) s rfl
  let projFam : Q₀ → (Q₀ → ℚ) := fun i ↦ qDim (indecProjRep k Q₀ i)
  have hProj_li : LinearIndependent ℚ projFam := by
    rw [Fintype.linearIndependent_iff]; intro coeff hsum j
    let ej : Q₀ → ℤ := Pi.single j 1
    have h0 : ratEuler (∑ i : Q₀, coeff i • projFam i) (fun q ↦ (ej q : ℚ)) = 0 := by
      rw [hsum]; simp [ratEuler]
    rw [ratEuler_sum_left, Finset.sum_eq_single j] at h0
    · have hj1 : ratEuler (projFam j) (fun q ↦ (ej q : ℚ)) = 1 := by
        let _ : ∀ a : Q₀, Finite (Quiver.Path j a) := finite_path_of_isAcyclic hAcyc j
        simp only [projFam, qDim, ej]
        rw [ratEuler_intCast, eulerForm_dimVector_indecProjRep, Pi.single_eq_same]; norm_num
      rwa [hj1, mul_one] at h0
    · intro i _ hij
      have hi0 : ratEuler (projFam i) (fun q ↦ (ej q : ℚ)) = 0 := by
        let _ : ∀ a : Q₀, Finite (Quiver.Path i a) := finite_path_of_isAcyclic hAcyc i
        simp only [projFam, qDim, ej]
        rw [ratEuler_intCast, eulerForm_dimVector_indecProjRep, Pi.single_eq_of_ne hij]; norm_num
      rw [hi0, mul_zero]
    · simp
  have hProj_in_span : ∀ i : Q₀, projFam i ∈ Submodule.span ℚ (Set.range fam) := by
    intro i; let t₀ : Fin n := vEqv.symm i; have ht₀ : vEqv t₀ = i := vEqv.apply_symm_apply i
    let Q_rem := ⨁ fun t : { t : Fin n // t ≠ t₀ } ↦ Q_fam t.1
    have hQrem_fd : IsFinDim k Q₀ Q_rem :=
      isFinDim_biproduct _ fun t ↦ ((mem_fdRightPerp_iff E _).mp (hQ_props (vEqv t.1)).1).1
    obtain ⟨k₁, S₁, hS₁_ind, hS₁_fd, ⟨eS₁⟩⟩ :=
      exists_indecomposable_iso_biproduct (Q_fam t₀)
        (((mem_fdRightPerp_iff E _).mp (hQ_props (vEqv t₀)).1).1)
    obtain ⟨k₂, S₂, hS₂_ind, hS₂_fd, ⟨eS₂⟩⟩ :=
      exists_indecomposable_iso_biproduct Q_rem hQrem_fd
    let S_all := Sum.elim S₁ S₂
    have hSall_ind : ∀ s, Indecomposable (S_all s) :=
      fun s ↦ by cases s <;> simp [S_all, hS₁_ind, hS₂_ind]
    have hSall_fd : IsFinDim k Q₀ (⨁ S_all) := isFinDim_biproduct S_all fun s ↦ by
      cases s with | inl u => exact hS₁_fd u | inr v => exact hS₂_fd v
    let eAll : (⨁ S_all) ≅ ⨁ R :=
      biproductSumIso eS₁ eS₂ ≪≫ (biproductSplitIso Q_fam t₀).symm ≪≫ eQtot
    obtain ⟨τ, hτ⟩ := exists_equiv_iso_of_biproduct_iso hSall_fd eAll hSall_ind hR_ind
    have hQi_span : qDim (perpProjRep hAcyc hE i) ∈ Submodule.span ℚ (Set.range fam) := by
      have hQi_eq : qDim (perpProjRep hAcyc hE i) = ∑ u : Fin k₁, qDim (S₁ u) := by
        funext q
        have hdim_t₀ : dimVector (perpProjRep hAcyc hE i) q = ∑ u : Fin k₁, dimVector (S₁ u) q := by
          rw [← ht₀]; exact (congrFun (dimVector_eq_of_iso eS₁) q).trans
            (dimVector_biproduct_fin_eq S₁ hS₁_fd q)
        simp only [qDim, Finset.sum_apply, hdim_t₀]; push_cast; rfl
      rw [hQi_eq]; refine Submodule.sum_mem _ fun u _ ↦ ?_
      obtain ⟨e_uR⟩ := hτ (.inl u); obtain ⟨a, ⟨e_RG⟩⟩ := hR_iso_G (τ (.inl u))
      have hd : qDim (S₁ u) = fam (Fin.castSucc a) := by
        funext q
        have hdim_eq : dimVector (S₁ u) q = dimVector (G a) q :=
          congrFun (dimVector_eq_of_iso (e_uR ≪≫ e_RG)) q
        simp only [fam, Fin.lastCases_castSucc, qDim, hdim_eq]
      rw [hd]; exact Submodule.subset_span ⟨Fin.castSucc a, rfl⟩
    obtain ⟨c_i, d_i, hcd⟩ := (hQ_props i).2.2.2
    have hPi_eq : projFam i =
        qDim (perpProjRep hAcyc hE i) + ((c_i : ℚ) - (d_i : ℚ)) • fam (Fin.last m) := by
      funext q
      have hq : ((dimVector (perpProjRep hAcyc hE i) q : ℤ) : ℚ) +
          c_i * ((dimVector E q : ℤ) : ℚ) =
          ((dimVector (indecProjRep k Q₀ i) q : ℤ) : ℚ) +
            d_i * ((dimVector E q : ℤ) : ℚ) := by exact_mod_cast hcd q
      simp only [projFam, qDim, fam, Fin.lastCases_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [hPi_eq]; exact Submodule.add_mem _ hQi_span
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, rfl⟩))
  have hRank_proj : Module.finrank ℚ (Submodule.span ℚ (Set.range projFam)) = n :=
    finrank_span_eq_card hProj_li
  have hRank_fam : Module.finrank ℚ (Submodule.span ℚ (Set.range fam)) = m + 1 := by
    simpa using finrank_span_eq_card hFam_li
  have hn_le_m1 : n ≤ m + 1 := by
    have hmono := Submodule.finrank_mono
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hProj_in_span))
    omega
  have hm1_le_n : m + 1 ≤ n := by
    have hle := hFam_li.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_pi] at hle
  have hm_eq : n - 1 = m := by omega
  let G' : Fin (n - 1) → QuiverRep.{u, 0, 0, u} k Q₀ := fun a ↦ G (Fin.cast hm_eq a)
  refine ⟨hCardPos, G', ?_⟩
  exact
    { le_fdRep := fun M hM ↦ (mem_fdRep_iff M).mpr ((mem_fdRightPerp_iff E M).mp hM).1
      mem := fun a ↦ hG_mem (Fin.cast hm_eq a)
      end_finrank_one := fun a ↦ (hG_exc (Fin.cast hm_eq a)).finrank_hom_self_eq_one
      hom_zero_of_lt := fun a b hij ↦ hG_dir (show Fin.cast hm_eq b < Fin.cast hm_eq a from hij)
      extZero := fun a _ hM ↦ hG_ext (a := Fin.cast hm_eq a) hM
      generates := fun M hM hSubG' ↦ by
        have hSubR : ∀ t : Fin r_raw, Subsingleton (R t ⟶ M) := fun t ↦ by
          obtain ⟨a, ⟨e⟩⟩ := hR_iso_G t
          have _ : Subsingleton (G a ⟶ M) := by simpa [G'] using hSubG' (Fin.cast hm_eq.symm a)
          exact Equiv.subsingleton
            { toFun := fun f ↦ e.inv ≫ f, invFun := fun g ↦ e.hom ≫ g,
              left_inv := fun f ↦ by simp, right_inv := fun g ↦ by simp }
        have hSubQtot : Subsingleton (Q_tot ⟶ M) := subsingleton_of_forall_eq 0 fun f ↦ by
          have h0 : eQtot.inv ≫ f = 0 := biproduct.hom_ext' _ _ fun t ↦ by
            rw [comp_zero]; exact Subsingleton.elim (biproduct.ι R t ≫ eQtot.inv ≫ f) 0
          simpa using eQtot.hom ≫= h0
        refine (Functor.isZero_iff M).mpr fun q ↦ ?_
        change Q₀ at q; let t := vEqv.symm q
        have hSubQi : Subsingleton (Q_fam t ⟶ M) := subsingleton_of_forall_eq 0 fun f ↦ by
          have h0 : biproduct.π Q_fam t ≫ f = 0 := Subsingleton.elim _ 0
          simpa using biproduct.ι Q_fam t ≫= h0
        have hSubPi : Subsingleton (indecProjRep k Q₀ q ⟶ M) :=
          (vEqv.apply_symm_apply q) ▸ (hQ_props (vEqv t)).2.2.1 hM hSubQi
        let _ : Subsingleton (M.obj ((Paths.of Q₀).obj q)) :=
          (indecProjRepHomEquiv q M).symm.toEquiv.subsingleton
        exact ModuleCat.isZero_of_subsingleton (M.obj ((Paths.of Q₀).obj q)) }

end SmallRightPerp

/-! ### 3. Schofield's Single-Object Right and Left Perpendicular Theorems -/

/-- **Schofield's Right Perpendicular Category Theorem (Single Exceptional Object)**:
over an algebraically closed field `k` and a finite acyclic quiver `Q`, for any exceptional
representation `E : QuiverRep.{u, v, w, u} k Q`, `1 ≤ Fintype.card Q` and there exist a finite
acyclic quiver `Q' : Type v` with `Fintype.card Q' = Fintype.card Q - 1` and a `k`-linear
categorical equivalence
`(fdRightPerp E).FullSubcategory ≌ (fdRep.{u, v, w, u} k Q').FullSubcategory`. -/
theorem exists_rightPerp_acyclic_quiver_equiv
    {k : Type u} [Field k] [IsAlgClosed k]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hAcyc : Quiver.IsAcyclic Q)
    {E : QuiverRep.{u, v, w, u} k Q} (hE : IsExceptional E) :
    1 ≤ Fintype.card Q ∧
    ∃ (Q' : Type v) (_ : Fintype Q') (_ : Quiver.{w} Q') (_ : ∀ a b : Q', Fintype (a ⟶ b))
      (_ : Quiver.IsAcyclic Q')
      (Φ : (fdRightPerp E).FullSubcategory ≌ (fdRep.{u, v, w, u} k Q').FullSubcategory),
      Fintype.card Q' = Fintype.card Q - 1 ∧ Nonempty (Φ.functor.Linear k) := by
  classical
  let _ : ∀ a b : Q, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  let E_small := fdRepSmallQuiverEquiv.{u, v, w, u} (k := k) (Q := Q)
  let E_fd : (fdRep.{u, v, w, u} k Q).FullSubcategory := ⟨E, (mem_fdRep_iff E).mpr hE.isFinDim⟩
  let E₀ : QuiverRep.{u, 0, 0, u} k (SmallQuiver Q) := (E_small.functor.obj E_fd).obj
  have hAcyc₀ : Quiver.IsAcyclic (SmallQuiver Q) := isAcyclic_smallQuiver_iff.mpr hAcyc
  have hE₀ : IsExceptional E₀ := (wideEquiv_isExceptional_iff le_rfl le_rfl E_small E_fd).mpr hE
  obtain ⟨hCard₀, G₀, hG₀⟩ := exists_small_rightPerp_directed_generator hAcyc₀ hE₀
  rw [card_smallQuiver] at hCard₀
  obtain ⟨Φ_perp, ⟨hLin_perp⟩⟩ := exists_restrictWideSubpropertyEquiv E_small
    (fdRightPerp E) (fdRightPerp E₀)
    (fun M hM ↦ (mem_fdRep_iff M).mpr ((mem_fdRightPerp_iff E M).mp hM).1)
    (fun N hN ↦ (mem_fdRep_iff N).mpr ((mem_fdRightPerp_iff E₀ N).mp hN).1)
    (fun X ↦ by
      rw [mem_fdRightPerp_iff, mem_fdRightPerp_iff]
      exact and_congr ((mem_fdRep_iff X.obj).symm.trans (iff_of_true X.property
        ((mem_fdRep_iff _).mp (E_small.functor.obj X).property)))
        (wideEquiv_isHomExtOrthogonal_iff E_small E_fd X).symm)
  have _ : Φ_perp.symm.functor.Linear k := inferInstanceAs (Φ_perp.inverse.Linear k)
  have hG : IsDirectedWideGenerator (fdRightPerp E)
      (fun a ↦ (Φ_perp.symm.functor.obj ⟨G₀ a, hG₀.mem a⟩).obj) :=
    hG₀.ofWideEquiv
      (fun M hM ↦ (mem_fdRep_iff M).mpr ((mem_fdRightPerp_iff E M).mp hM).1) Φ_perp.symm
  obtain ⟨Q', instFinQ', instQ', instFinHom', hAcyc', Φ, hCard', hLin⟩ :=
    exists_acyclic_quiver_equiv_of_directed_generator.{u, v, w, 0} hG
  rw [card_smallQuiver] at hCard'
  exact ⟨hCard₀, Q', instFinQ', instQ', instFinHom', hAcyc', Φ, hCard', hLin⟩

section ContragredientLeftPerp

private def pathUnopAux {Q : Type v} [Quiver.{w} Q] :
    ∀ {a b : Qᵒᵖ}, Quiver.Path a b → Quiver.Path (unop b) (unop a)
  | _, _, .nil => .nil
  | _, _, .cons p e => e.unop.toPath.comp (pathUnopAux p)

private lemma length_pathUnopAux {Q : Type v} [Quiver.{w} Q] {a b : Qᵒᵖ} (p : Quiver.Path a b) :
    (pathUnopAux p).length = p.length := by
  induction p with
  | nil => simp [pathUnopAux]
  | cons p e ih =>
    simp only [pathUnopAux, Quiver.Path.length_comp, Quiver.Path.length_toPath,
      Quiver.Path.length_cons, ih]; omega

private lemma isAcyclic_op_quiver {Q : Type v} [Quiver.{w} Q] (h : Quiver.IsAcyclic Q) :
    Quiver.IsAcyclic Qᵒᵖ := by
  rw [Quiver.isAcyclic_def] at h ⊢; intro a p
  have hlen := congrArg Quiver.Path.length (h (pathUnopAux p))
  rw [length_pathUnopAux, Quiver.Path.length_nil] at hlen
  exact Quiver.Path.eq_nil_of_length_zero p hlen

private lemma hom_dualRep_zero_iff {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {M N : QuiverRep.{u, v, w, u} k Q} (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) :
    (∀ φ : dualRep N ⟶ dualRep M, φ = 0) ↔ (∀ f : M ⟶ N, f = 0) := by
  let D := finDimDualFunctor.{u, v, w} k Q
  refine ⟨fun h f ↦ ?_, fun h φ ↦ ?_⟩
  · have h0 : (dualFunctor k Q).map f.op = (dualFunctor k Q).map (0 : M ⟶ N).op := by
      simp only [dualFunctor_map, Opposite.unop_op]
      exact (h (dualMap f)).trans (dualMap_zero (M := M) (N := N)).symm
    exact Quiver.Hom.op_inj ((dualFunctor k Q).map_injective h0)
  · obtain ⟨f_fd, hf_fd⟩ := D.map_surjective
      (X := ⟨M, hM⟩) (Y := ⟨N, hN⟩) (ObjectProperty.homMk φ).op
    have hφ : dualMap f_fd.hom = φ := congrArg (fun m ↦ m.hom) (Quiver.Hom.op_inj hf_fd)
    rw [← hφ, h f_fd.hom, dualMap_zero]

private lemma extZero_dualRep_iff {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {M N : QuiverRep.{u, v, w, u} k Q} (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) :
    ExtZero (dualRep N) (dualRep M) ↔ ExtZero M N := by
  let D := finDimDualFunctor.{u, v, w} k Q
  rw [extZero_iff_all_extensions_split, extZero_iff_all_extensions_split]
  constructor
  · intro h Z f g hfg hS
    have hZ : IsFinDim k Q Z := (mem_fdRep_iff Z).mp <|
      (fdRep k Q).prop_X₂_of_shortExact hS ((mem_fdRep_iff N).mpr hN) ((mem_fdRep_iff M).mpr hM)
    obtain ⟨sp'⟩ := h (dualRep Z) (dualMap g) (dualMap f) _
      ((shortExact_dualMap_iff f g hfg).mpr hS)
    obtain ⟨s_fd, hs_fd⟩ := D.map_surjective
      (X := ⟨M, hM⟩) (Y := ⟨Z, hZ⟩) (ObjectProperty.homMk sp'.r).op
    obtain ⟨r_fd, hr_fd⟩ := D.map_surjective
      (X := ⟨Z, hZ⟩) (Y := ⟨N, hN⟩) (ObjectProperty.homMk sp'.s).op
    have hs : dualMap s_fd.hom = sp'.r := congrArg (fun m ↦ m.hom) (Quiver.Hom.op_inj hs_fd)
    have hr : dualMap r_fd.hom = sp'.s := congrArg (fun m ↦ m.hom) (Quiver.Hom.op_inj hr_fd)
    have hinj : ∀ {A B : QuiverRep.{u, v, w, u} k Q} {u₁ u₂ : A ⟶ B},
        dualMap u₁ = dualMap u₂ → u₁ = u₂ := fun h_eq ↦
      Quiver.Hom.op_inj ((dualFunctor k Q).map_injective h_eq)
    exact ⟨{ r := r_fd.hom, s := s_fd.hom,
             f_r := hinj (by rw [dualMap_comp, hr, dualMap_id, sp'.s_g]),
             s_g := hinj (by rw [dualMap_comp, hs, dualMap_id, sp'.f_r]),
             id := hinj (by rw [dualMap_add, dualMap_comp, dualMap_comp, hr, hs, dualMap_id,
               add_comm, sp'.id]) }⟩
  · intro h W f' g' hf'g' hS'
    have hW : IsFinDim k Qᵒᵖ W := (mem_fdRep_iff W).mp <|
      (fdRep k Qᵒᵖ).prop_X₂_of_shortExact hS'
        ((mem_fdRep_iff _).mpr (isFinDim_dualRep hM)) ((mem_fdRep_iff _).mpr (isFinDim_dualRep hN))
    let W_fd : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Qᵒᵖ) := ⟨W, hW⟩
    let Z_fd := D.objPreimage (op W_fd)
    let eW : W ≅ dualRep Z_fd.obj :=
      (ObjectProperty.ι (IsFinDim.{u, v, w, u} k Qᵒᵖ)).mapIso (D.objObjPreimageIso (op W_fd)).unop
    obtain ⟨g_fd, hg_fd⟩ := D.map_surjective
      (X := Z_fd) (Y := ⟨M, hM⟩) (ObjectProperty.homMk (f' ≫ eW.hom)).op
    obtain ⟨f_fd, hf_fd⟩ := D.map_surjective
      (X := ⟨N, hN⟩) (Y := Z_fd) (ObjectProperty.homMk (eW.inv ≫ g')).op
    have hg : dualMap g_fd.hom = f' ≫ eW.hom := congrArg (fun m ↦ m.hom) (Quiver.Hom.op_inj hg_fd)
    have hf : dualMap f_fd.hom = eW.inv ≫ g' := congrArg (fun m ↦ m.hom) (Quiver.Hom.op_inj hf_fd)
    have hfg : f_fd.hom ≫ g_fd.hom = 0 := Quiver.Hom.op_inj <| (dualFunctor k Q).map_injective <| by
      change dualMap (f_fd.hom ≫ g_fd.hom) = dualMap 0
      rw [dualMap_comp, hg, hf, dualMap_zero, Category.assoc, Iso.hom_inv_id_assoc, hf'g']
    let eSC : ShortComplex.mk f' g' hf'g' ≅
        ShortComplex.mk (dualMap g_fd.hom) (dualMap f_fd.hom)
          (by rw [← dualMap_comp, hfg, dualMap_zero]) :=
      ShortComplex.isoMk (Iso.refl _) eW (Iso.refl _) (by simp [hg]) (by simp [hf])
    obtain ⟨sp⟩ := h Z_fd.obj f_fd.hom g_fd.hom hfg
      ((shortExact_dualMap_iff f_fd.hom g_fd.hom hfg).mp (ShortComplex.shortExact_of_iso eSC hS'))
    let spDual : (ShortComplex.mk (dualMap g_fd.hom) (dualMap f_fd.hom)
        (by rw [← dualMap_comp, hfg, dualMap_zero])).Splitting :=
      { r := dualMap sp.s, s := dualMap sp.r
        f_r := by
          change dualMap g_fd.hom ≫ dualMap sp.s = 𝟙 _; rw [← dualMap_comp, sp.s_g, dualMap_id]
        s_g := by
          change dualMap sp.r ≫ dualMap f_fd.hom = 𝟙 _; rw [← dualMap_comp, sp.f_r, dualMap_id]
        id := by
          change dualMap sp.s ≫ dualMap g_fd.hom + dualMap f_fd.hom ≫ dualMap sp.r = 𝟙 _
          rw [← dualMap_comp, ← dualMap_comp, ← dualMap_add, add_comm, sp.id, dualMap_id] }
    exact ⟨ShortComplex.Splitting.ofIso spDual eSC.symm⟩

private lemma isExceptional_dualRep {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {E : QuiverRep.{u, v, w, u} k Q} (hE : IsExceptional E) :
    IsExceptional (dualRep E) := by
  let D := finDimDualFunctor.{u, v, w} k Q
  have hInd : Indecomposable (dualRep E) := by
    obtain ⟨hNotZero, hIdem⟩ :=
      (TauCeti.indecomposable_iff_idempotent_eq_zero_or_id (X := E)).mp hE.indecomposable
    refine (TauCeti.indecomposable_iff_idempotent_eq_zero_or_id (X := dualRep E)).mpr
      ⟨fun h0 ↦ ?_, fun p hp ↦ ?_⟩
    · have hid0 : dualMap (𝟙 E) = dualMap (0 : E ⟶ E) := by
        rw [dualMap_id, dualMap_zero, (IsZero.iff_id_eq_zero _).mp h0]
      exact hNotZero ((IsZero.iff_id_eq_zero E).mpr
        (Quiver.Hom.op_inj ((dualFunctor k Q).map_injective hid0)))
    · obtain ⟨q_fd, hq_fd⟩ := D.map_surjective
        (X := ⟨E, hE.isFinDim⟩) (Y := ⟨E, hE.isFinDim⟩) (ObjectProperty.homMk p).op
      have hq : dualMap q_fd.hom = p := congrArg (fun m ↦ m.hom) (Quiver.Hom.op_inj hq_fd)
      have hqq : q_fd.hom ≫ q_fd.hom = q_fd.hom :=
        Quiver.Hom.op_inj <| (dualFunctor k Q).map_injective <| by
          change dualMap (q_fd.hom ≫ q_fd.hom) = dualMap q_fd.hom; rw [dualMap_comp, hq, hp]
      rcases hIdem q_fd.hom hqq with h0 | h1
      · left; rw [← hq, h0, dualMap_zero]
      · right; rw [← hq, h1, dualMap_id]
  exact (isExceptional_iff (dualRep E)).mpr
    ⟨isFinDim_dualRep hE.isFinDim, hInd,
     (extZero_dualRep_iff hE.isFinDim hE.isFinDim).mpr hE.extZero⟩

private lemma exists_dualSubpropertyEquiv {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    (P : ObjectProperty (QuiverRep.{u, v, w, u} k Q))
    (R : ObjectProperty (QuiverRep.{u, v, w, u} k Qᵒᵖ)) [R.IsClosedUnderIsomorphisms]
    (hPfd : ∀ M, P M → IsFinDim k Q M) (hRfd : ∀ N, R N → IsFinDim k Qᵒᵖ N)
    (hMem : ∀ {M}, IsFinDim k Q M → (R (dualRep M) ↔ P M)) :
    ∃ Φ : P.FullSubcategory ≌ (R.FullSubcategory)ᵒᵖ, Nonempty (Φ.functor.Linear k) := by
  let D := finDimDualFunctor.{u, v, w} k Q
  let F_obj (X : P.FullSubcategory) : R.FullSubcategory :=
    ⟨dualRep X.obj, (hMem (hPfd X.obj X.property)).mpr X.property⟩
  let F : P.FullSubcategory ⥤ (R.FullSubcategory)ᵒᵖ :=
    { obj := fun X ↦ op (F_obj X)
      map := fun {X Y} f ↦ (ObjectProperty.homMk (X := F_obj Y) (Y := F_obj X) (dualMap f.hom)).op
      map_id := fun X ↦ Quiver.Hom.unop_inj <| ObjectProperty.hom_ext _ <| by
        change dualMap (𝟙 X.obj) = 𝟙 (dualRep X.obj); exact dualMap_id X.obj
      map_comp := fun {_ _ _} f g ↦ Quiver.Hom.unop_inj <| ObjectProperty.hom_ext _ <| by
        change dualMap (f.hom ≫ g.hom) = dualMap g.hom ≫ dualMap f.hom
        exact dualMap_comp f.hom g.hom }
  have _ : F.Faithful :=
    { map_injective := fun {_ _} _ _ h ↦ ObjectProperty.hom_ext _ <| Quiver.Hom.op_inj <|
        (dualFunctor k Q).map_injective (congrArg (fun m ↦ m.hom) (Quiver.Hom.op_inj h)) }
  have _ : F.Full :=
    { map_surjective := fun {X Y} g ↦ by
        let X_fd : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Q) :=
          ⟨X.obj, hPfd X.obj X.property⟩
        let Y_fd : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Q) :=
          ⟨Y.obj, hPfd Y.obj Y.property⟩
        obtain ⟨f_fd, hf_fd⟩ := D.map_surjective
          (ObjectProperty.homMk (X := unop (D.obj Y_fd)) (Y := unop (D.obj X_fd)) g.unop.hom).op
        exact ⟨ObjectProperty.homMk f_fd.hom, Quiver.Hom.unop_inj
          (ObjectProperty.hom_ext _ (congrArg (fun m ↦ m.hom) (Quiver.Hom.op_inj hf_fd)))⟩ }
  have _ : F.EssSurj :=
    { mem_essImage := fun Y_op ↦ by
        let Y := unop Y_op
        let Y_fd : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Qᵒᵖ) :=
          ⟨Y.obj, hRfd Y.obj Y.property⟩
        let X_fd := D.objPreimage (op Y_fd)
        let eXY : Y.obj ≅ dualRep X_fd.obj :=
          (ObjectProperty.ι (IsFinDim.{u, v, w, u} k Qᵒᵖ)).mapIso
            (D.objObjPreimageIso (op Y_fd)).unop
        exact ⟨⟨X_fd.obj, (hMem X_fd.property).mp (R.prop_of_iso eXY Y.property)⟩,
          ⟨(ObjectProperty.isoMk _ eXY).op⟩⟩ }
  have _ : F.IsEquivalence := {}
  let Φ := F.asEquivalence
  have _ : F.Additive :=
    { map_add := fun {_ _} f g ↦ Quiver.Hom.unop_inj <| ObjectProperty.hom_ext _ <| by
        change dualMap (f.hom + g.hom) = dualMap f.hom + dualMap g.hom
        exact dualMap_add f.hom g.hom }
  have hLin : Φ.functor.Linear k :=
    { map_smul := fun {_ _} f c ↦ Quiver.Hom.unop_inj <| ObjectProperty.hom_ext _ <| by
        change dualMap (c • f.hom) = c • dualMap f.hom
        exact dualMap_smul c f.hom }
  exact ⟨Φ, ⟨hLin⟩⟩

end ContragredientLeftPerp

/-- **Schofield's Left Perpendicular Category Theorem (Single Exceptional Object)**:
over an algebraically closed field `k` and a finite acyclic quiver `Q`, for any exceptional
representation `E : QuiverRep.{u, v, w, u} k Q`, `1 ≤ Fintype.card Q` and there exist a finite
acyclic quiver `Q' : Type v` with `Fintype.card Q' = Fintype.card Q - 1` and a `k`-linear
categorical equivalence
`(fdLeftPerp E).FullSubcategory ≌ (fdRep.{u, v, w, u} k Q').FullSubcategory`. -/
theorem exists_leftPerp_acyclic_quiver_equiv
    {k : Type u} [Field k] [IsAlgClosed k]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hAcyc : Quiver.IsAcyclic Q)
    {E : QuiverRep.{u, v, w, u} k Q} (hE : IsExceptional E) :
    1 ≤ Fintype.card Q ∧
    ∃ (Q' : Type v) (_ : Fintype Q') (_ : Quiver.{w} Q') (_ : ∀ a b : Q', Fintype (a ⟶ b))
      (_ : Quiver.IsAcyclic Q')
      (Φ : (fdLeftPerp E).FullSubcategory ≌ (fdRep.{u, v, w, u} k Q').FullSubcategory),
      Fintype.card Q' = Fintype.card Q - 1 ∧ Nonempty (Φ.functor.Linear k) := by
  let _ : Fintype Qᵒᵖ := Fintype.ofEquiv Q Opposite.equivToOpposite
  let _ : ∀ a b : Qᵒᵖ, Finite (a ⟶ b) :=
    fun a b ↦ Finite.of_equiv (unop b ⟶ unop a) Quiver.Hom.opEquiv
  have hCardOp : Fintype.card Qᵒᵖ = Fintype.card Q :=
    Fintype.card_congr Opposite.equivToOpposite.symm
  obtain ⟨h1Op, Q₁, instFinQ₁, instQ₁, instFinHom₁, hAcyc₁, Φ₁, hCard₁, ⟨hLin₁⟩⟩ :=
    exists_rightPerp_acyclic_quiver_equiv (isAcyclic_op_quiver hAcyc) (isExceptional_dualRep hE)
  rw [hCardOp] at h1Op hCard₁
  let _ := instFinQ₁; let _ := instQ₁; let _ := instFinHom₁
  let Q' : Type v := Q₁ᵒᵖ
  let instFinQ' : Fintype Q' := Fintype.ofEquiv Q₁ Opposite.equivToOpposite
  let instFinHom' : ∀ a b : Q', Fintype (a ⟶ b) :=
    fun a b ↦ Fintype.ofEquiv (unop b ⟶ unop a) Quiver.Hom.opEquiv
  have hCardQ' : @Fintype.card Q' instFinQ' = Fintype.card Q - 1 :=
    (Fintype.card_congr Opposite.equivToOpposite.symm).trans hCard₁
  obtain ⟨E_dual_perp, ⟨hLin_dp⟩⟩ := exists_dualSubpropertyEquiv (fdLeftPerp E)
    (fdRightPerp (dualRep E))
    (fun M hM ↦ ((mem_fdLeftPerp_iff E M).mp hM).1)
    (fun N hN ↦ ((mem_fdRightPerp_iff (dualRep E) N).mp hN).1)
    (fun {M} hM ↦ by
      rw [mem_fdRightPerp_iff, mem_fdLeftPerp_iff, isHomExtOrthogonal_iff, isHomExtOrthogonal_iff,
        hom_dualRep_zero_iff hM hE.isFinDim, extZero_dualRep_iff hM hE.isFinDim]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨hM, h⟩, fun ⟨_, h⟩ ↦ ⟨isFinDim_dualRep hM, h⟩⟩)
  obtain ⟨E_rep_op, ⟨hLin_ro⟩⟩ := exists_dualSubpropertyEquiv (fdRep.{u, v, w, u} k Q₁)
    (fdRep.{u, v, w, u} k Q') (fun M hM ↦ (mem_fdRep_iff M).mp hM)
    (fun N hN ↦ (mem_fdRep_iff N).mp hN)
    (fun hM ↦ by rw [mem_fdRep_iff, mem_fdRep_iff]; exact ⟨fun _ ↦ hM, isFinDim_dualRep⟩)
  let E_unop : ((fdRep.{u, v, w, u} k Q₁).FullSubcategory)ᵒᵖ ≌
      (fdRep.{u, v, w, u} k Q').FullSubcategory := E_rep_op.op.trans (opOpEquivalence _)
  have _ : E_dual_perp.functor.Additive := E_dual_perp.functor.additive_of_preserves_binary_products
  have _ : E_dual_perp.functor.Linear k := hLin_dp
  have _ : Φ₁.functor.Additive := Φ₁.functor.additive_of_preserves_binary_products
  have _ : Φ₁.functor.Linear k := hLin₁
  have _ : Φ₁.op.functor.Additive :=
    { map_add := fun {_ _} f g ↦ Quiver.Hom.unop_inj (by
        change Φ₁.functor.map (f.unop + g.unop) = Φ₁.functor.map f.unop + Φ₁.functor.map g.unop
        exact Φ₁.functor.map_add) }
  have _ : Φ₁.op.functor.Linear k :=
    { map_smul := fun {_ _} f c ↦ Quiver.Hom.unop_inj (by
        change Φ₁.functor.map (c • f.unop) = c • Φ₁.functor.map f.unop
        exact Functor.map_smul Φ₁.functor c f.unop) }
  have _ : E_rep_op.functor.Additive := E_rep_op.functor.additive_of_preserves_binary_products
  have _ : E_rep_op.functor.Linear k := hLin_ro
  have _ : E_rep_op.op.functor.Additive :=
    { map_add := fun {_ _} f g ↦ Quiver.Hom.unop_inj (by
        change E_rep_op.functor.map (f.unop + g.unop) =
          E_rep_op.functor.map f.unop + E_rep_op.functor.map g.unop
        exact E_rep_op.functor.map_add) }
  have _ : E_rep_op.op.functor.Linear k :=
    { map_smul := fun {_ _} f c ↦ Quiver.Hom.unop_inj (by
        change E_rep_op.functor.map (c • f.unop) = c • E_rep_op.functor.map f.unop
        exact Functor.map_smul E_rep_op.functor c f.unop) }
  have _ : (opOpEquivalence (fdRep.{u, v, w, u} k Q').FullSubcategory).functor.Additive :=
    { map_add := fun {_ _ _ _} ↦ rfl }
  have _ : (opOpEquivalence (fdRep.{u, v, w, u} k Q').FullSubcategory).functor.Linear k :=
    { map_smul := fun {_ _ _ _} ↦ rfl }
  have _ : E_unop.functor.Linear k :=
    inferInstanceAs ((E_rep_op.op.functor ⋙ (opOpEquivalence _).functor).Linear k)
  have _ : (Φ₁.op.trans E_unop).functor.Linear k :=
    inferInstanceAs ((Φ₁.op.functor ⋙ E_unop.functor).Linear k)
  let Φ : (fdLeftPerp E).FullSubcategory ≌ (fdRep.{u, v, w, u} k Q').FullSubcategory :=
    E_dual_perp.trans (Φ₁.op.trans E_unop)
  have hLin : Φ.functor.Linear k :=
    inferInstanceAs ((E_dual_perp.functor ⋙ (Φ₁.op.trans E_unop).functor).Linear k)
  exact ⟨h1Op, Q', instFinQ', inferInstance, instFinHom', isAcyclic_op_quiver hAcyc₁,
    Φ, hCardQ', ⟨hLin⟩⟩

/-! ### 4. Schofield's Family Perpendicular Theorems (Exceptional Sequences) -/

/-- **Schofield's Right Perpendicular Category Theorem (Exceptional Sequence)**:
over an algebraically closed field `k` and a finite acyclic quiver `Q`, for any exceptional
sequence `X : Fin r → QuiverRep.{u, v, w, u} k Q`, `r ≤ Fintype.card Q` and there exist a finite
acyclic quiver `Q' : Type v` with `Fintype.card Q' = Fintype.card Q - r` and a `k`-linear
categorical equivalence
`(fdRightPerpFamily X).FullSubcategory ≌ (fdRep.{u, v, w, u} k Q').FullSubcategory`. -/
theorem exists_rightPerpFamily_acyclic_quiver_equiv
    {k : Type u} [Field k] [IsAlgClosed k]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hAcyc : Quiver.IsAcyclic Q)
    {r : ℕ} {X : Fin r → QuiverRep.{u, v, w, u} k Q} (hX : IsExceptionalSeq X) :
    r ≤ Fintype.card Q ∧
    ∃ (Q' : Type v) (_ : Fintype Q') (_ : Quiver.{w} Q') (_ : ∀ a b : Q', Fintype (a ⟶ b))
      (_ : Quiver.IsAcyclic Q')
      (Φ : (fdRightPerpFamily X).FullSubcategory ≌ (fdRep.{u, v, w, u} k Q').FullSubcategory),
      Fintype.card Q' = Fintype.card Q - r ∧ Nonempty (Φ.functor.Linear k) := by
  induction r generalizing Q with
  | zero =>
    classical
    let _ : ∀ a b : Q, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
    obtain ⟨Φ₀, hLin₀⟩ := exists_equivOfSameFullSubcategory (fdRightPerpFamily X) (fdRep k Q)
      (fun M ↦ by simp [mem_fdRightPerpFamily_iff])
    exact ⟨Nat.zero_le _, Q, inferInstance, inferInstance, inferInstance, hAcyc, Φ₀,
      (Nat.sub_zero _).symm, hLin₀⟩
  | succ r ih =>
    let E := X (Fin.last r)
    obtain ⟨h1, Q₁, instFinQ₁, instQ₁, instFinHom₁, hAcyc₁, Φ₁, hCard₁, ⟨hLin₁⟩⟩ :=
      exists_rightPerp_acyclic_quiver_equiv hAcyc (hX.isExceptional (Fin.last r))
    let _ := instFinQ₁; let _ := instQ₁; let _ := instFinHom₁
    have _ : Φ₁.functor.Linear k := hLin₁
    let Y : Fin r → (fdRightPerp E).FullSubcategory := fun i ↦
      ⟨X (Fin.castSucc i), (mem_fdRightPerp_iff E _).mpr
        ⟨(hX.isExceptional (Fin.castSucc i)).isFinDim,
         (isHomExtOrthogonal_iff E _).mpr
           ⟨hX.hom_eq_zero (Fin.castSucc_lt_last i), hX.extZero (Fin.castSucc_lt_last i)⟩⟩⟩
    let X' : Fin r → QuiverRep.{u, v, w, u} k Q₁ := fun i ↦ (Φ₁.functor.obj (Y i)).obj
    have hY_seq : IsExceptionalSeq (fun i ↦ (Y i).obj) :=
      (isExceptionalSeq_iff _).mpr ⟨fun i ↦ hX.isExceptional (Fin.castSucc i),
        fun i j hij ↦ ⟨hX.hom_eq_zero (Fin.castSucc_lt_castSucc_iff.mpr hij),
          hX.extZero (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩⟩
    have hX' : IsExceptionalSeq X' :=
      (wideEquiv_isExceptionalSeq_iff
        (fun M hM ↦ (mem_fdRep_iff M).mpr ((mem_fdRightPerp_iff E M).mp hM).1)
        le_rfl Φ₁ Y).mpr hY_seq
    obtain ⟨hr₁, Q', instFinQ', instQ', instFinHom', hAcyc', Φ₂, hCard₂, ⟨hLin₂⟩⟩ :=
      ih hAcyc₁ hX'
    obtain ⟨Φ_step, ⟨hLin_step⟩⟩ := exists_restrictWideSubpropertyEquiv Φ₁
      (fdRightPerpFamily X) (fdRightPerpFamily X')
      (fun M hM ↦ by
        obtain ⟨hfd, hall⟩ := (mem_fdRightPerpFamily_iff X M).mp hM
        exact (mem_fdRightPerp_iff E M).mpr ⟨hfd, hall (Fin.last r)⟩)
      (fun N hN ↦ (mem_fdRep_iff N).mpr ((mem_fdRightPerpFamily_iff X' N).mp hN).1)
      (fun M ↦ by
        rw [mem_fdRightPerpFamily_iff, mem_fdRightPerpFamily_iff, Fin.forall_fin_succ']
        have hM_perp := (mem_fdRightPerp_iff E M.obj).mp M.property
        have hΦM_fd : IsFinDim k Q₁ (Φ₁.functor.obj M).obj :=
          (mem_fdRep_iff _).mp (Φ₁.functor.obj M).property
        refine ⟨fun ⟨_, hInit, _⟩ ↦ ⟨hΦM_fd, fun i ↦
          (wideEquiv_isHomExtOrthogonal_iff Φ₁ (Y i) M).mpr (hInit i)⟩,
          fun ⟨_, hInit'⟩ ↦ ⟨hM_perp.1, fun i ↦
            (wideEquiv_isHomExtOrthogonal_iff Φ₁ (Y i) M).mp (hInit' i), hM_perp.2⟩⟩)
    have _ : Φ_step.functor.Additive := Φ_step.functor.additive_of_preserves_binary_products
    have _ : Φ_step.functor.Linear k := hLin_step
    have _ : Φ₂.functor.Additive := Φ₂.functor.additive_of_preserves_binary_products
    have _ : Φ₂.functor.Linear k := hLin₂
    let Φ := Φ_step.trans Φ₂
    have hLin : Φ.functor.Linear k := inferInstanceAs ((Φ_step.functor ⋙ Φ₂.functor).Linear k)
    exact ⟨by omega, Q', instFinQ', instQ', instFinHom', hAcyc', Φ, by omega, ⟨hLin⟩⟩

/-- **Schofield's Left Perpendicular Category Theorem (Exceptional Sequence)**:
over an algebraically closed field `k` and a finite acyclic quiver `Q`, for any exceptional
sequence `X : Fin r → QuiverRep.{u, v, w, u} k Q`, `r ≤ Fintype.card Q` and there exist a finite
acyclic quiver `Q' : Type v` with `Fintype.card Q' = Fintype.card Q - r` and a `k`-linear
categorical equivalence
`(fdLeftPerpFamily X).FullSubcategory ≌ (fdRep.{u, v, w, u} k Q').FullSubcategory`. -/
theorem exists_leftPerpFamily_acyclic_quiver_equiv
    {k : Type u} [Field k] [IsAlgClosed k]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hAcyc : Quiver.IsAcyclic Q)
    {r : ℕ} {X : Fin r → QuiverRep.{u, v, w, u} k Q} (hX : IsExceptionalSeq X) :
    r ≤ Fintype.card Q ∧
    ∃ (Q' : Type v) (_ : Fintype Q') (_ : Quiver.{w} Q') (_ : ∀ a b : Q', Fintype (a ⟶ b))
      (_ : Quiver.IsAcyclic Q')
      (Φ : (fdLeftPerpFamily X).FullSubcategory ≌ (fdRep.{u, v, w, u} k Q').FullSubcategory),
      Fintype.card Q' = Fintype.card Q - r ∧ Nonempty (Φ.functor.Linear k) := by
  induction r generalizing Q with
  | zero =>
    classical
    let _ : ∀ a b : Q, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
    obtain ⟨Φ₀, hLin₀⟩ := exists_equivOfSameFullSubcategory (fdLeftPerpFamily X) (fdRep k Q)
      (fun M ↦ by simp [mem_fdLeftPerpFamily_iff])
    exact ⟨Nat.zero_le _, Q, inferInstance, inferInstance, inferInstance, hAcyc, Φ₀,
      (Nat.sub_zero _).symm, hLin₀⟩
  | succ r ih =>
    let E := X 0
    obtain ⟨h1, Q₁, instFinQ₁, instQ₁, instFinHom₁, hAcyc₁, Φ₁, hCard₁, ⟨hLin₁⟩⟩ :=
      exists_leftPerp_acyclic_quiver_equiv hAcyc (hX.isExceptional 0)
    let _ := instFinQ₁; let _ := instQ₁; let _ := instFinHom₁
    have _ : Φ₁.functor.Linear k := hLin₁
    let Y : Fin r → (fdLeftPerp E).FullSubcategory := fun i ↦
      ⟨X i.succ, (mem_fdLeftPerp_iff E _).mpr
        ⟨(hX.isExceptional i.succ).isFinDim,
         (isHomExtOrthogonal_iff _ E).mpr
           ⟨hX.hom_eq_zero (Fin.succ_pos i), hX.extZero (Fin.succ_pos i)⟩⟩⟩
    let X' : Fin r → QuiverRep.{u, v, w, u} k Q₁ := fun i ↦ (Φ₁.functor.obj (Y i)).obj
    have hY_seq : IsExceptionalSeq (fun i ↦ (Y i).obj) :=
      (isExceptionalSeq_iff _).mpr ⟨fun i ↦ hX.isExceptional i.succ,
        fun i j hij ↦ ⟨hX.hom_eq_zero (Fin.succ_lt_succ_iff.mpr hij),
          hX.extZero (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
    have hX' : IsExceptionalSeq X' :=
      (wideEquiv_isExceptionalSeq_iff
        (fun M hM ↦ (mem_fdRep_iff M).mpr ((mem_fdLeftPerp_iff E M).mp hM).1)
        le_rfl Φ₁ Y).mpr hY_seq
    obtain ⟨hr₁, Q', instFinQ', instQ', instFinHom', hAcyc', Φ₂, hCard₂, ⟨hLin₂⟩⟩ :=
      ih hAcyc₁ hX'
    obtain ⟨Φ_step, ⟨hLin_step⟩⟩ := exists_restrictWideSubpropertyEquiv Φ₁
      (fdLeftPerpFamily X) (fdLeftPerpFamily X')
      (fun M hM ↦ by
        obtain ⟨hfd, hall⟩ := (mem_fdLeftPerpFamily_iff X M).mp hM
        exact (mem_fdLeftPerp_iff E M).mpr ⟨hfd, hall 0⟩)
      (fun N hN ↦ (mem_fdRep_iff N).mpr ((mem_fdLeftPerpFamily_iff X' N).mp hN).1)
      (fun M ↦ by
        rw [mem_fdLeftPerpFamily_iff, mem_fdLeftPerpFamily_iff, Fin.forall_fin_succ]
        have hM_perp := (mem_fdLeftPerp_iff E M.obj).mp M.property
        have hΦM_fd : IsFinDim k Q₁ (Φ₁.functor.obj M).obj :=
          (mem_fdRep_iff _).mp (Φ₁.functor.obj M).property
        refine ⟨fun ⟨_, _, hTail⟩ ↦ ⟨hΦM_fd, fun i ↦
          (wideEquiv_isHomExtOrthogonal_iff Φ₁ M (Y i)).mpr (hTail i)⟩,
          fun ⟨_, hTail'⟩ ↦ ⟨hM_perp.1, hM_perp.2, fun i ↦
            (wideEquiv_isHomExtOrthogonal_iff Φ₁ M (Y i)).mp (hTail' i)⟩⟩)
    have _ : Φ_step.functor.Additive := Φ_step.functor.additive_of_preserves_binary_products
    have _ : Φ_step.functor.Linear k := hLin_step
    have _ : Φ₂.functor.Additive := Φ₂.functor.additive_of_preserves_binary_products
    have _ : Φ₂.functor.Linear k := hLin₂
    let Φ := Φ_step.trans Φ₂
    have hLin : Φ.functor.Linear k := inferInstanceAs ((Φ_step.functor ⋙ Φ₂.functor).Linear k)
    exact ⟨by omega, Q', instFinQ', instQ', instFinHom', hAcyc', Φ, by omega, ⟨hLin⟩⟩

/-! ### 5. Authentic `[Nontrivial]` Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Positive & negative non-vacuity witness**: on the 2-vertex Kronecker quiver
`Quiver.Kronecker (Fin 2)` over `AlgebraicClosure ℚ`, `E := simpleRep (AlgebraicClosure ℚ) _ .tgt`
is exceptional (`IsExceptional E`), `fdRightPerp E` contains the nontrivial vertex simple
`M := simpleRep (AlgebraicClosure ℚ) _ .src` while excluding `E`, and Schofield's theorem realizes
`(fdRightPerp E).FullSubcategory` as `fdRep (AlgebraicClosure ℚ) Q'` for a finite acyclic quiver
`Q'` on `1` vertex. -/
theorem exists_schofield_rightPerp_witness_kronecker :
    let K := AlgebraicClosure ℚ
    let Q := Quiver.Kronecker (Fin 2)
    let E : QuiverRep.{0, 0, 0, 0} K Q := simpleRep K Q .tgt
    let M : QuiverRep.{0, 0, 0, 0} K Q := simpleRep K Q .src
    IsExceptional E ∧
    Nontrivial (M.obj ((Paths.of Q).obj .src)) ∧
    fdRightPerp E M ∧
    ¬ fdRightPerp E E ∧
    ∃ (Q' : Type) (_ : Fintype Q') (_ : Quiver.{0} Q') (_ : ∀ a b : Q', Fintype (a ⟶ b))
      (_ : Quiver.IsAcyclic Q')
      (Φ : (fdRightPerp E).FullSubcategory ≌ (fdRep.{0, 0, 0, 0} K Q').FullSubcategory),
      Fintype.card Q' = 1 ∧ Nonempty (Φ.functor.Linear K) := by
  intro K Q E M
  have hFinDimSimple : ∀ v₀ : Q, IsFinDim K Q (simpleRep K Q v₀) := fun v₀ ↦
    isFinDim_iff.mpr fun v ↦ by
      by_cases hv : v₀ = v
      · subst hv; rw [simpleRep_obj_self]; exact inferInstanceAs (FiniteDimensional K K)
      · let _ : Subsingleton ((simpleRep K Q v₀).obj v) :=
          ModuleCat.subsingleton_of_isZero (isZero_simpleRep_obj (Ne.symm hv))
        infer_instance
  have hExtTgtLeft : ∀ N : QuiverRep.{0, 0, 0, 0} K Q, ExtZero E N := fun N ↦ by
    rw [extZero_iff]; intro c; refine ⟨0, ?_⟩; ext i j a x
    cases i <;> cases j
    · exact PEmpty.elim a
    · let _ : Subsingleton (E.obj .src) :=
        ModuleCat.subsingleton_of_isZero (isZero_simpleRep_obj (by decide))
      have hx : x = 0 := Subsingleton.elim (α := E.obj .src) x 0; simp [hx]
    · exact PEmpty.elim a
    · exact PEmpty.elim a
  have hE : IsExceptional E :=
    (isExceptional_iff E).mpr ⟨hFinDimSimple .tgt, indecomposable_of_simple E, hExtTgtLeft E⟩
  have hNt : Nontrivial (M.obj ((Paths.of Q).obj .src)) :=
    ⟨⟨simpleRepGenerator K (Q := Q) .src, 0, simpleRepGenerator_ne_zero K (Q := Q) .src⟩⟩
  have hEM_hom : ∀ f : E ⟶ M, f = 0 := fun f ↦
    (simpleRep_hom_eq_zero_iff f).mpr
      ((isZero_simpleRep_obj Quiver.Kronecker.src_ne_tgt.symm).eq_of_tgt _ _)
  have hEM_mem : fdRightPerp E M := (mem_fdRightPerp_iff E M).mpr
    ⟨hFinDimSimple .src, (isHomExtOrthogonal_iff E M).mpr ⟨hEM_hom, hExtTgtLeft M⟩⟩
  have hNotEE : ¬ fdRightPerp E E := fun hEE ↦
    hE.not_isZero ((IsZero.iff_id_eq_zero E).mpr
      (((isHomExtOrthogonal_iff E E).mp ((mem_fdRightPerp_iff E E).mp hEE).2).1 (𝟙 E)))
  obtain ⟨-, Q', instFinQ', instQ', instFinHom', hAcyc', Φ, hCard', hLin⟩ :=
    exists_rightPerp_acyclic_quiver_equiv Quiver.Kronecker.isAcyclic hE
  rw [Quiver.Kronecker.card_eq_two] at hCard'
  exact ⟨hE, hNt, hEM_mem, hNotEE, Q', instFinQ', instQ', instFinHom', hAcyc', Φ, hCard', hLin⟩

end NonVacuityWitness

end TauCeti.QuiverRep
