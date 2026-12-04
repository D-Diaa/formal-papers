module

public import PaperLib.RepresentationTheory.Quiver.ExceptionalSequence.ExtSequence
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt
public import TauCeti.RepresentationTheory.Quiver.Representation.Simple

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Happel–Ringel Lemma, Exceptional Quiver Representations, Pairs, and Sequences

Building on the hereditary 6-term `Hom`–`Ext¹` exact sequences in
`PaperLib.RepresentationTheory.Quiver.ExceptionalSequence.ExtSequence`, this module establishes:

1. **Happel–Ringel Lemma (1982, Lemma 4.1)**:
   For finite-dimensional indecomposable representations `X, Y` over a finite-vertex quiver with
   `ExtZero Y X` (`Ext¹(Y, X) = 0`), every nonzero morphism `f : X ⟶ Y` is either a monomorphism
   or an epimorphism. The proof lifts the kernel–image extension along `im f ↪ Y`, forms the
   pullback Mayer–Vietoris short exact sequence `0 ⟶ X ⟶ E ⊞ im f ⟶ Y ⟶ 0`, splits it via
   `ExtZero Y X`, and invokes Krull–Schmidt (`TauCeti.QuiverRep.exists_equiv_iso_of_biproduct_iso`).
2. **Exceptional representations (`IsExceptional`)**:
   Pointwise finite-dimensional, indecomposable, rigid (`ExtZero M M`) quiver representations.
   Every exceptional representation has division-ring endomorphism algebra (`divisionRingEnd`),
   and over an algebraically closed field satisfies `finrank k (End M) = 1` and
   `eulerForm Q (dim M) (dim M) = 1`.
3. **Exceptional pairs and sequences (`IsExceptionalPair`, `IsExceptionalSeq`)**:
   We prove isomorphism invariance, irreflexivity, and Ringel's dichotomy
   (`IsExceptionalPair.hom_zero_or_extZero`): for any exceptional pair `(X, Y)`, at most one of
   `Hom(X, Y)` and `Ext¹(X, Y)` is nonzero.
4. **Authentic `[Nontrivial]` witnesses**:
   Positive and negative witnesses over `ℚ` on the Kronecker quiver `Quiver.Kronecker (Fin 2)`.

## Main declarations

* `TauCeti.QuiverRep.mono_or_epi_of_extZero`: the Happel–Ringel lemma.
* `TauCeti.QuiverRep.IsExceptional`, `TauCeti.QuiverRep.isExceptional_def`,
  `TauCeti.QuiverRep.isExceptional_iff`, `TauCeti.QuiverRep.IsExceptional.of_iso`,
  `TauCeti.QuiverRep.isExceptional_congr`, `TauCeti.QuiverRep.IsExceptional.isIso_of_ne_zero`,
  `TauCeti.QuiverRep.IsExceptional.divisionRingEnd`,
  `TauCeti.QuiverRep.IsExceptional.finrank_end_eq_one`,
  `TauCeti.QuiverRep.IsExceptional.finrank_hom_self_eq_one`,
  `TauCeti.QuiverRep.IsExceptional.eulerForm_self_eq_one`.
* `TauCeti.QuiverRep.IsExceptionalPair`, `TauCeti.QuiverRep.isExceptionalPair_def`,
  `TauCeti.QuiverRep.isExceptionalPair_iff`, `TauCeti.QuiverRep.IsExceptionalPair.of_iso`,
  `TauCeti.QuiverRep.not_isExceptionalPair_self`,
  `TauCeti.QuiverRep.IsExceptionalPair.hom_zero_or_extZero`.
* `TauCeti.QuiverRep.IsExceptionalSeq`, `TauCeti.QuiverRep.isExceptionalSeq_def`,
  `TauCeti.QuiverRep.isExceptionalSeq_iff`, `TauCeti.QuiverRep.isExceptionalSeq_pair_iff`,
  `TauCeti.QuiverRep.IsExceptionalSeq.pair`.
* `TauCeti.QuiverRep.isExceptional_simpleRep_kronecker_tgt_rat`,
  `TauCeti.QuiverRep.not_isExceptional_biprod_simpleRep_kronecker_tgt_rat`.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits

/-! ### 1. The Happel–Ringel Lemma (1982) -/

section HappelRingel
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- Given a morphism `ι : I ⟶ Y` and an arrow family `c : HomArrow Y K`, the pullback diagram of
`0 ⟶ K ⟶ E(c) ⟶ Y ⟶ 0` along `ι` yields a short exact sequence
`0 ⟶ E(ι^* c) ⟶ E(c) ⊞ I ⟶ Y ⟶ 0` (the Mayer–Vietoris sequence of the pullback square). -/
theorem shortExact_pullback_mayerVietoris {K I Y : QuiverRep.{u, v, w, t} k Q}
    (ι : I ⟶ Y) (c : HomArrow Y K) :
    let E' := arrowExtension I K (homArrowMapLeft ι K c)
    let E := arrowExtension Y K c
    let α : E' ⟶ E ⊞ I := biprod.lift (arrowExtensionPullbackHom ι c) (arrowExtensionSnd I K _)
    let β : E ⊞ I ⟶ Y := biprod.desc (arrowExtensionSnd Y K c) (-ι)
    ∃ hαβ : α ≫ β = 0, (ShortComplex.mk α β hαβ).ShortExact := by
  intro E' E α β
  have hcomm : arrowExtensionPullbackHom ι c ≫ arrowExtensionSnd Y K c =
      arrowExtensionSnd I K (homArrowMapLeft ι K c) ≫ ι := by
    apply NatTrans.ext; funext i; apply ModuleCat.hom_ext; ext x
    change Q at i
    change vertexSpace k Q K i × vertexSpace k Q I i at x
    change ((arrowExtensionSnd Y K c).app ((Paths.of Q).obj i)).hom
        (((arrowExtensionPullbackHom ι c).app ((Paths.of Q).obj i)).hom x) =
      (ι.app ((Paths.of Q).obj i)).hom
        (((arrowExtensionSnd I K (homArrowMapLeft ι K c)).app ((Paths.of Q).obj i)).hom x)
    rw [arrowExtensionPullbackHom_app_apply, arrowExtensionSnd_app_apply,
      arrowExtensionSnd_app_apply, homVertex_apply]
  have hαβ : α ≫ β = 0 := by
    simp only [α, β, biprod.lift_desc, Preadditive.comp_neg, hcomm, add_neg_cancel]
  refine ⟨hαβ, ?_⟩
  have hrefl : JointlyReflectIsomorphisms
      (fun i : Paths Q ↦ (evaluation (Paths Q) (ModuleCat k)).obj i) :=
    ⟨fun f _ ↦ by
      have : ∀ i, IsIso (f.app i) := fun i ↦ inferInstanceAs
        (IsIso (((evaluation (Paths Q) (ModuleCat k)).obj i).map f))
      exact NatIso.isIso_of_isIso_app f⟩
  refine (hrefl.shortExact_iff _).mpr fun i ↦ ?_
  change Q at i
  let EV := (evaluation (Paths Q) (ModuleCat k)).obj ((Paths.of Q).obj i)
  let bInl : E ⟶ E ⊞ I := biprod.inl
  let bInr : I ⟶ E ⊞ I := biprod.inr
  let bFst : E ⊞ I ⟶ E := biprod.fst
  let bSnd : E ⊞ I ⟶ I := biprod.snd
  have hα_fst : ∀ w : vertexSpace k Q K i × vertexSpace k Q I i,
      (bFst.app ((Paths.of Q).obj i)).hom ((α.app ((Paths.of Q).obj i)).hom w) =
        (w.1, homVertex I Y ι i w.2) := fun w ↦ by
    have hc := congrArg (fun φ : E' ⟶ E ↦ (φ.app ((Paths.of Q).obj i)).hom w)
      (biprod.lift_fst (arrowExtensionPullbackHom ι c)
        (arrowExtensionSnd I K (homArrowMapLeft ι K c)))
    exact hc.trans (arrowExtensionPullbackHom_app_apply ι c i w)
  have hα_snd : ∀ w : vertexSpace k Q K i × vertexSpace k Q I i,
      (bSnd.app ((Paths.of Q).obj i)).hom ((α.app ((Paths.of Q).obj i)).hom w) = w.2 := fun w ↦ by
    have hc := congrArg (fun φ : E' ⟶ I ↦ (φ.app ((Paths.of Q).obj i)).hom w)
      (biprod.lift_snd (arrowExtensionPullbackHom ι c)
        (arrowExtensionSnd I K (homArrowMapLeft ι K c)))
    exact hc.trans (arrowExtensionSnd_app_apply I K (homArrowMapLeft ι K c) i w)
  have hβ_inl : ∀ z₁ : vertexSpace k Q K i × vertexSpace k Q Y i,
      (β.app ((Paths.of Q).obj i)).hom ((bInl.app ((Paths.of Q).obj i)).hom z₁) = z₁.2 :=
    fun z₁ ↦ by
      have hc := congrArg (fun φ : E ⟶ Y ↦ (φ.app ((Paths.of Q).obj i)).hom z₁)
        (biprod.inl_desc (arrowExtensionSnd Y K c) (-ι))
      exact hc.trans (arrowExtensionSnd_app_apply Y K c i z₁)
  have hβ_inr : ∀ z₂ : vertexSpace k Q I i,
      (β.app ((Paths.of Q).obj i)).hom ((bInr.app ((Paths.of Q).obj i)).hom z₂) =
        -homVertex I Y ι i z₂ := fun z₂ ↦ by
    have hc := congrArg (fun φ : I ⟶ Y ↦ (φ.app ((Paths.of Q).obj i)).hom z₂)
      (biprod.inr_desc (arrowExtensionSnd Y K c) (-ι))
    let z₂' : I.obj ((Paths.of Q).obj i) := z₂
    have hneg : ((-ι).app ((Paths.of Q).obj i)).hom z₂' =
        -(ι.app ((Paths.of Q).obj i)).hom z₂' := by
      rw [NatTrans.app_neg, ModuleCat.hom_neg, LinearMap.neg_apply]
    exact hc.trans (hneg.trans (congrArg (-·) (homVertex_apply I Y ι i z₂).symm))
  have hα_inj : Function.Injective (((ShortComplex.mk α β hαβ).map EV).f.hom) := by
    intro x y hxy
    change vertexSpace k Q K i × vertexSpace k Q I i at x y
    have h1 : (x.1, homVertex I Y ι i x.2) = (y.1, homVertex I Y ι i y.2) := by
      rw [← hα_fst x, ← hα_fst y]
      exact congrArg (bFst.app ((Paths.of Q).obj i)).hom hxy
    have h2 : x.2 = y.2 := by
      rw [← hα_snd x, ← hα_snd y]
      exact congrArg (bSnd.app ((Paths.of Q).obj i)).hom hxy
    have h1' : x.1 = y.1 :=
      congrArg (fun p : vertexSpace k Q K i × vertexSpace k Q Y i ↦ p.1) h1
    exact Prod.ext h1' h2
  have hβ_surj : Function.Surjective (((ShortComplex.mk α β hαβ).map EV).g.hom) := by
    intro y
    let zeroK : vertexSpace k Q K i := 0
    exact ⟨(bInl.app ((Paths.of Q).obj i)).hom (zeroK, y), hβ_inl (zeroK, y)⟩
  have hex : Function.Exact (((ShortComplex.mk α β hαβ).map EV).f.hom)
      (((ShortComplex.mk α β hαβ).map EV).g.hom) := by
    intro z
    constructor
    · intro hz
      let z₁ : vertexSpace k Q K i × vertexSpace k Q Y i :=
        (bFst.app ((Paths.of Q).obj i)).hom z
      let z₂ : vertexSpace k Q I i := (bSnd.app ((Paths.of Q).obj i)).hom z
      have htot : (bInl.app ((Paths.of Q).obj i)).hom z₁ +
          (bInr.app ((Paths.of Q).obj i)).hom z₂ = z := by
        have ht := congrArg (fun φ : E ⊞ I ⟶ E ⊞ I ↦ (φ.app ((Paths.of Q).obj i)).hom z)
          (biprod.total (X := E) (Y := I))
        simpa only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_add,
          ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.id_apply, z₁, z₂, bInl, bInr, bFst, bSnd] using ht
      have hβz : z₁.2 + -homVertex I Y ι i z₂ = 0 := by
        have h1 := congrArg (β.app ((Paths.of Q).obj i)).hom htot
        rw [map_add, hβ_inl z₁, hβ_inr z₂] at h1
        exact h1.trans hz
      have hz12 : z₁.2 = homVertex I Y ι i z₂ := eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      let w : vertexSpace k Q K i × vertexSpace k Q I i := (z₁.1, z₂)
      refine ⟨w, ?_⟩
      change (α.app ((Paths.of Q).obj i)).hom w = z
      rw [← htot]
      have hfst : (bFst.app ((Paths.of Q).obj i)).hom ((α.app ((Paths.of Q).obj i)).hom w) = z₁ :=
        (hα_fst w).trans (Prod.ext rfl hz12.symm)
      have hsnd : (bSnd.app ((Paths.of Q).obj i)).hom ((α.app ((Paths.of Q).obj i)).hom w) = z₂ :=
        hα_snd w
      have ht' := congrArg (fun φ : E ⊞ I ⟶ E ⊞ I ↦
          (φ.app ((Paths.of Q).obj i)).hom ((α.app ((Paths.of Q).obj i)).hom w))
        (biprod.total (X := E) (Y := I))
      simpa only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_add,
        ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.id_apply, bInl, bInr, bFst, bSnd, hfst, hsnd] using ht'.symm
    · rintro ⟨w, rfl⟩
      exact congrArg (fun φ : E' ⟶ Y ↦ (φ.app ((Paths.of Q).obj i)).hom w) hαβ
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      ((ShortComplex.mk α β hαβ).map EV)).mpr hex)
    ((ModuleCat.mono_iff_injective _).mpr hα_inj)
    ((ModuleCat.epi_iff_surjective _).mpr hβ_surj)

/-- Helper: if `A ⊞ B ≅ X ⊞ Y` with `X, Y` indecomposable and `B` nonzero (all finite-dimensional
over a finite quiver), then `dimVector X ≤ dimVector B` or `dimVector Y ≤ dimVector B`. -/
private lemma exists_dimVector_le_of_biprod_iso [Finite Q]
    {A B X Y : QuiverRep.{u, v, w, t} k Q}
    (hA : IsFinDim k Q A) (hB : IsFinDim k Q B)
    (hX : Indecomposable X) (hY : Indecomposable Y) (hBne : ¬ IsZero B)
    (e : A ⊞ B ≅ X ⊞ Y) :
    (∀ i, dimVector X i ≤ dimVector B i) ∨ (∀ i, dimVector Y i ≤ dimVector B i) := by
  obtain ⟨m, P, hP, hPfd, ⟨eA⟩⟩ := exists_indecomposable_iso_biproduct A hA
  obtain ⟨n, R, hR, hRfd, ⟨eB⟩⟩ := exists_indecomposable_iso_biproduct B hB
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    apply hBne
    have hZ : IsZero (⨁ R) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ Fin.elim0 i)
    exact hZ.of_iso eB
  let PR : Fin m ⊕ Fin n → QuiverRep.{u, v, w, t} k Q := Sum.elim P R
  let XY : Bool → QuiverRep.{u, v, w, t} k Q := fun b ↦ bif b then X else Y
  have hPR : ∀ s, Indecomposable (PR s) := fun s ↦ by cases s <;> simp [PR, hP, hR]
  have hXY : ∀ b, Indecomposable (XY b) := fun b ↦ by cases b <;> simp [XY, hX, hY]
  let fPR : (⨁ PR) ⟶ A ⊞ B :=
    biproduct.desc fun s ↦ match s with
      | .inl i => biproduct.ι P i ≫ eA.inv ≫ biprod.inl
      | .inr j => biproduct.ι R j ≫ eB.inv ≫ biprod.inr
  let gA : (⨁ P) ⟶ ⨁ PR := biproduct.desc fun i ↦ biproduct.ι PR (Sum.inl i)
  let gB : (⨁ R) ⟶ ⨁ PR := biproduct.desc fun j ↦ biproduct.ι PR (Sum.inr j)
  let gPR : A ⊞ B ⟶ ⨁ PR := biprod.desc (eA.hom ≫ gA) (eB.hom ≫ gB)
  have hfPR_inl : ∀ i : Fin m, biproduct.ι PR (Sum.inl i) ≫ fPR =
      biproduct.ι P i ≫ eA.inv ≫ biprod.inl := fun i ↦ biproduct.ι_desc _ (Sum.inl i)
  have hfPR_inr : ∀ j : Fin n, biproduct.ι PR (Sum.inr j) ≫ fPR =
      biproduct.ι R j ≫ eB.inv ≫ biprod.inr := fun j ↦ biproduct.ι_desc _ (Sum.inr j)
  let eSum : (⨁ PR) ≅ A ⊞ B :=
    { hom := fPR
      inv := gPR
      hom_inv_id := by
        apply biproduct.hom_ext'
        rintro (i | j)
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
            apply biproduct.hom_ext'; intro i
            rw [← Category.assoc]
            exact (congrArg (· ≫ fPR)
              (biproduct.ι_desc (fun i ↦ biproduct.ι PR (Sum.inl i)) i)).trans (hfPR_inl i)
          rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, Category.assoc, hgA,
            eA.hom_inv_id_assoc]
        · have hgB : gB ≫ fPR = eB.inv ≫ biprod.inr := by
            apply biproduct.hom_ext'; intro j
            rw [← Category.assoc]
            exact (congrArg (· ≫ fPR)
              (biproduct.ι_desc (fun j ↦ biproduct.ι PR (Sum.inr j)) j)).trans (hfPR_inr j)
          rw [Category.comp_id, ← Category.assoc, biprod.inr_desc, Category.assoc, hgB,
            eB.hom_inv_id_assoc] }
  let fBool : X ⊞ Y ⟶ ⨁ XY := biprod.desc (biproduct.ι XY true) (biproduct.ι XY false)
  let gBool : (⨁ XY) ⟶ X ⊞ Y := biproduct.desc fun b ↦ match b with
    | true => biprod.inl
    | false => biprod.inr
  let eBool : X ⊞ Y ≅ ⨁ XY :=
    { hom := fBool
      inv := gBool
      hom_inv_id := by
        apply biprod.hom_ext'
        · rw [Category.comp_id, ← Category.assoc, biprod.inl_desc]
          exact biproduct.ι_desc _ true
        · rw [Category.comp_id, ← Category.assoc, biprod.inr_desc]
          exact biproduct.ι_desc _ false
      inv_hom_id := by
        apply biproduct.hom_ext'
        rintro (_ | _)
        · rw [Category.comp_id, ← Category.assoc]
          exact (congrArg (· ≫ fBool) (biproduct.ι_desc _ false)).trans (biprod.inr_desc _ _)
        · rw [Category.comp_id, ← Category.assoc]
          exact (congrArg (· ≫ fBool) (biproduct.ι_desc _ true)).trans (biprod.inl_desc _ _) }
  have hfdPR : IsFinDim k Q (⨁ PR) :=
    isFinDim_biproduct PR fun s ↦ by
      cases s with
      | inl i => exact hPfd i
      | inr j => exact hRfd j
  obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso hfdPR (eSum ≪≫ e ≪≫ eBool) hPR hXY
  let j₀ : Fin n := ⟨0, hn⟩
  obtain ⟨e₀⟩ := hσ (Sum.inr j₀)
  have hle : ∀ i, dimVector (R j₀) i ≤ dimVector B i := fun i ↦ by
    have hsplit : SplitMono (biproduct.ι R j₀) :=
      ⟨biproduct.π R j₀, biproduct.ι_π_self R j₀⟩
    have hm : Mono (biproduct.ι R j₀ ≫ eB.inv) := mono_comp _ _
    have hinj : Function.Injective ((biproduct.ι R j₀ ≫ eB.inv).app ((Paths.of Q).obj i)).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    let _ : FiniteDimensional k (B.obj ((Paths.of Q).obj i)) := isFinDim_iff.mp hB i
    simpa only [dimVector_apply] using LinearMap.finrank_le_finrank_of_injective hinj
  cases h : σ (Sum.inr j₀) with
  | true =>
    left; intro i
    have hd : dimVector (R j₀) i = dimVector X i :=
      congrFun (dimVector_eq_of_iso (e₀ ≪≫ eqToIso (by simp [XY, h]))) i
    rw [← hd]; exact hle i
  | false =>
    right; intro i
    have hd : dimVector (R j₀) i = dimVector Y i :=
      congrFun (dimVector_eq_of_iso (e₀ ≪≫ eqToIso (by simp [XY, h]))) i
    rw [← hd]; exact hle i

/-- **Happel–Ringel Lemma (1982, Lemma 4.1)**: if `X, Y` are pointwise finite-dimensional
indecomposable representations of a quiver with finitely many vertices satisfying `ExtZero Y X`
(`Ext¹(Y, X) = 0`), then every nonzero morphism `f : X ⟶ Y` is either a monomorphism or an
epimorphism. -/
theorem mono_or_epi_of_extZero [Finite Q] {X Y : QuiverRep.{u, v, w, t} k Q}
    (hXfd : IsFinDim k Q X) (hYfd : IsFinDim k Q Y)
    (hX : Indecomposable X) (hY : Indecomposable Y)
    (hext : ExtZero Y X) {f : X ⟶ Y} (hf : f ≠ 0) :
    Mono f ∨ Epi f := by
  let I : QuiverRep.{u, v, w, t} k Q := image f
  let p : X ⟶ I := factorThruImage f
  let ι : I ⟶ Y := image.ι f
  have hfac : p ≫ ι = f := image.fac f
  have hIfd : IsFinDim k Q I := hYfd.of_mono ι
  have hIne : ¬ IsZero I := fun hI0 ↦ hf (by
    rw [← hfac]
    have hp0 : p = 0 := hI0.eq_of_tgt p 0
    rw [hp0, zero_comp])
  let K : QuiverRep.{u, v, w, t} k Q := kernel p
  let kι : K ⟶ X := kernel.ι p
  have hS : (ShortComplex.mk kι p (kernel.condition p)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
      inferInstance inferInstance
  obtain ⟨cI, eI, -, -⟩ := exists_arrowExtension_iso_fixing_ends hS
  obtain ⟨eY, heY⟩ := extSpaceMapLeft_surjective_of_mono ι K (Submodule.Quotient.mk cI)
  induction eY using Submodule.Quotient.induction_on with
  | H cY =>
    rw [extSpaceMapLeft_mk] at heY
    obtain ⟨ePull, h1, h2⟩ := (exists_arrowExtension_hom_fixing_ends_iff I K _ cI).mpr heY
    have : IsIso ePull :=
      isIso_of_arrowExtension_fixing_ends (arrowExtensionComplex_shortExact I K cI) _ ePull h1 h2
    have eE'X : arrowExtension I K (homArrowMapLeft ι K cY) ≅ X := asIso ePull ≪≫ eI
    obtain ⟨hαβ, hMV⟩ := shortExact_pullback_mayerVietoris ι cY
    have hext' : ExtZero Y (arrowExtension I K (homArrowMapLeft ι K cY)) :=
      (extZero_congr (Iso.refl Y) eE'X.symm).mp hext
    obtain ⟨sp⟩ := hext'.nonempty_splitting hMV rfl rfl
    have eSplit : arrowExtension Y K cY ⊞ I ≅ X ⊞ Y :=
      sp.isoBinaryBiproduct ≪≫ biprod.mapIso eE'X (Iso.refl Y)
    have hKfd : IsFinDim k Q K := hXfd.of_mono kι
    have hEfd : IsFinDim k Q (arrowExtension Y K cY) :=
      (IsFinDim.isExtensionClosed k Q).1
        ((ExactStructure.abelian_conflation _).mpr (arrowExtensionComplex_shortExact Y K cY))
        hKfd hYfd
    rcases exists_dimVector_le_of_biprod_iso hEfd hIfd hX hY hIne eSplit with hXI | hYI
    · left
      have hKzero : IsZero K := by
        refine isZero_of_dimVector_eq_zero (fun i ↦ isFinDim_iff.mp hKfd i) ?_
        funext i
        have hadd := congrFun (dimVector_add_of_shortExact hS
          (fun j ↦ isFinDim_iff.mp hKfd j) (fun j ↦ isFinDim_iff.mp hIfd j)) i
        have hle := hXI i
        simp only [Pi.add_apply, Pi.zero_apply] at hadd ⊢
        omega
      have hp_mono : Mono p := by
        have hker : kernel.ι p = 0 := hKzero.eq_of_src _ _
        exact Abelian.mono_of_kernel_ι_eq_zero p hker
      rw [← hfac]
      exact mono_comp p ι
    · right
      let C : QuiverRep.{u, v, w, t} k Q := cokernel ι
      have hSC : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι))
          inferInstance inferInstance
      have hCfd : IsFinDim k Q C := hYfd.of_epi (cokernel.π ι)
      have hCzero : IsZero C := by
        refine isZero_of_dimVector_eq_zero (fun i ↦ isFinDim_iff.mp hCfd i) ?_
        funext i
        have hadd := congrFun (dimVector_add_of_shortExact hSC
          (fun j ↦ isFinDim_iff.mp hIfd j) (fun j ↦ isFinDim_iff.mp hCfd j)) i
        have hle := hYI i
        change dimVector Y i = dimVector I i + dimVector C i at hadd
        simp only [Pi.zero_apply]
        omega
      have hι_epi : Epi ι := by
        have hcok : cokernel.π ι = 0 := hCzero.eq_of_tgt _ _
        exact Abelian.epi_of_cokernel_π_eq_zero ι hcok
      rw [← hfac]
      exact epi_comp p ι

end HappelRingel

/-! ### 2. Exceptional Representations, Exceptional Pairs, and Exceptional Sequences -/

section Exceptional
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- A quiver representation `M` is **exceptional** if it is pointwise finite-dimensional,
indecomposable, and rigid (`ExtZero M M`, i.e. `Ext¹(M, M) = 0`). -/
def IsExceptional (M : QuiverRep.{u, v, w, t} k Q) : Prop :=
  IsFinDim k Q M ∧ Indecomposable M ∧ ExtZero M M

/-- Definitional unfolding of `TauCeti.QuiverRep.IsExceptional`. -/
theorem isExceptional_def (M : QuiverRep.{u, v, w, t} k Q) :
    IsExceptional M = (IsFinDim k Q M ∧ Indecomposable M ∧ ExtZero M M) := (rfl)

/-- Equivalence unfolding `TauCeti.QuiverRep.IsExceptional`. -/
@[grind =] theorem isExceptional_iff (M : QuiverRep.{u, v, w, t} k Q) :
    IsExceptional M ↔ IsFinDim k Q M ∧ Indecomposable M ∧ ExtZero M M := Iff.rfl

theorem IsExceptional.isFinDim {M : QuiverRep.{u, v, w, t} k Q} (h : IsExceptional M) :
    IsFinDim k Q M := h.1

theorem IsExceptional.indecomposable {M : QuiverRep.{u, v, w, t} k Q} (h : IsExceptional M) :
    Indecomposable M := h.2.1

theorem IsExceptional.extZero {M : QuiverRep.{u, v, w, t} k Q} (h : IsExceptional M) :
    ExtZero M M := h.2.2

theorem IsExceptional.not_isZero {M : QuiverRep.{u, v, w, t} k Q} (h : IsExceptional M) :
    ¬ IsZero M := h.indecomposable.1

/-- Isomorphism invariance of `TauCeti.QuiverRep.IsExceptional`. -/
theorem IsExceptional.of_iso {M N : QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptional M) (e : M ≅ N) : IsExceptional N :=
  ⟨h.1.of_iso e, h.2.1.of_iso e, (extZero_congr e e).mp h.2.2⟩

theorem isExceptional_congr {M N : QuiverRep.{u, v, w, t} k Q} (e : M ≅ N) :
    IsExceptional M ↔ IsExceptional N :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every nonzero endomorphism of an exceptional representation over a quiver with finitely many
vertices is an isomorphism. -/
theorem IsExceptional.isIso_of_ne_zero [Finite Q] {M : QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptional M) {f : M ⟶ M} (hf : f ≠ 0) : IsIso f := by
  rcases mono_or_epi_of_extZero h.isFinDim h.isFinDim h.indecomposable h.indecomposable
      h.extZero hf with hmono | hepi
  · refine (NatTrans.isIso_iff_isIso_app f).mpr fun a ↦ ?_
    let _ : FiniteDimensional k (M.obj a) := isFinDim_iff.mp h.isFinDim a
    have hinj : Function.Injective (f.app a).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    exact (ConcreteCategory.isIso_iff_bijective (f.app a)).mpr
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · refine (NatTrans.isIso_iff_isIso_app f).mpr fun a ↦ ?_
    let _ : FiniteDimensional k (M.obj a) := isFinDim_iff.mp h.isFinDim a
    have hsurj : Function.Surjective (f.app a).hom :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    exact (ConcreteCategory.isIso_iff_bijective (f.app a)).mpr
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- The endomorphism ring `End M` of an exceptional representation over a quiver with finitely many
vertices is a division ring. -/
@[instance_reducible] noncomputable def IsExceptional.divisionRingEnd [Finite Q]
    {M : QuiverRep.{u, v, w, t} k Q} (h : IsExceptional M) : DivisionRing (End M) := by
  classical
  have hid : (1 : End M) ≠ 0 := fun h10 ↦
    h.not_isZero ((IsZero.iff_id_eq_zero M).mpr (congrArg End.asHom h10))
  have _ : Nontrivial (End M) := ⟨⟨1, 0, hid⟩⟩
  exact DivisionRing.ofIsUnitOrEqZero fun f ↦
    or_iff_not_imp_right.mpr fun hf ↦
      (CategoryTheory.isUnit_iff_isIso f).mpr
        (h.isIso_of_ne_zero fun h0 ↦ hf (End.ext h0))

/-- Over an algebraically closed field `k`, every exceptional representation `M` satisfies
`Module.finrank k (End M) = 1`. -/
theorem IsExceptional.finrank_end_eq_one [Finite Q] [IsAlgClosed k]
    {M : QuiverRep.{u, v, w, t} k Q} (h : IsExceptional M) :
    Module.finrank k (End M) = 1 := by
  have _ : FiniteDimensional k (M ⟶ M) := finiteDimensional_hom h.isFinDim h.isFinDim
  have _ : FiniteDimensional k (End M) :=
    (CategoryTheory.End.linearEquiv (R := k) (X := M)).symm.finiteDimensional
  let _ : DivisionRing (End M) := h.divisionRingEnd
  have _ : Algebra.IsAlgebraic k (End M) := Algebra.IsAlgebraic.of_finite k (End M)
  exact (LinearEquiv.ofBijective (Algebra.linearMap k (End M))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.finrank_eq.trans (Module.finrank_self k)

/-- Over an algebraically closed field `k`, every exceptional representation `M` satisfies
`Module.finrank k (M ⟶ M) = 1`. -/
theorem IsExceptional.finrank_hom_self_eq_one [Finite Q] [IsAlgClosed k]
    {M : QuiverRep.{u, v, w, t} k Q} (h : IsExceptional M) :
    Module.finrank k (M ⟶ M) = 1 :=
  ((CategoryTheory.End.linearEquiv (R := k) (X := M)).symm.finrank_eq).trans h.finrank_end_eq_one

/-- Over an algebraically closed field `k` and a finite quiver `Q`, every exceptional
representation `M` has `eulerForm Q (dim M) (dim M) = 1` (equivalently `titsForm Q (dim M) = 1`). -/
theorem IsExceptional.eulerForm_self_eq_one [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [IsAlgClosed k] {M : QuiverRep.{u, v, w, t} k Q} (h : IsExceptional M) :
    eulerForm Q (fun i ↦ (dimVector M i : ℤ)) (fun i ↦ (dimVector M i : ℤ)) = 1 := by
  have h1 := eulerForm_eq_finrank_hom_sub_finrank_ext h.isFinDim h.isFinDim
  have hsub : Subsingleton (extSpace M M) := (extZero_iff_subsingleton M M).mp h.extZero
  rw [h1, h.finrank_hom_self_eq_one, Module.finrank_zero_of_subsingleton]
  norm_num

/-- An ordered pair `(X, Y)` of quiver representations is an **exceptional pair** if both `X` and
`Y` are exceptional and `Hom(Y, X) = 0`, `Ext¹(Y, X) = 0`. -/
def IsExceptionalPair (X Y : QuiverRep.{u, v, w, t} k Q) : Prop :=
  IsExceptional X ∧ IsExceptional Y ∧ (∀ f : Y ⟶ X, f = 0) ∧ ExtZero Y X

/-- Definitional unfolding of `TauCeti.QuiverRep.IsExceptionalPair`. -/
theorem isExceptionalPair_def (X Y : QuiverRep.{u, v, w, t} k Q) :
    IsExceptionalPair X Y =
      (IsExceptional X ∧ IsExceptional Y ∧ (∀ f : Y ⟶ X, f = 0) ∧ ExtZero Y X) := (rfl)

/-- Equivalence unfolding `TauCeti.QuiverRep.IsExceptionalPair`. -/
@[grind =] theorem isExceptionalPair_iff (X Y : QuiverRep.{u, v, w, t} k Q) :
    IsExceptionalPair X Y ↔
      IsExceptional X ∧ IsExceptional Y ∧ (∀ f : Y ⟶ X, f = 0) ∧ ExtZero Y X := Iff.rfl

/-- The first component of an exceptional pair `(X, Y)` is exceptional. -/
theorem IsExceptionalPair.left {X Y : QuiverRep.{u, v, w, t} k Q} (h : IsExceptionalPair X Y) :
    IsExceptional X := h.1

/-- The second component of an exceptional pair `(X, Y)` is exceptional. -/
theorem IsExceptionalPair.right {X Y : QuiverRep.{u, v, w, t} k Q} (h : IsExceptionalPair X Y) :
    IsExceptional Y := h.2.1

/-- Every backward morphism `Y ⟶ X` in an exceptional pair `(X, Y)` vanishes. -/
theorem IsExceptionalPair.hom_eq_zero {X Y : QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptionalPair X Y) (f : Y ⟶ X) : f = 0 := h.2.2.1 f

/-- The backward extension group `Ext¹(Y, X)` of an exceptional pair `(X, Y)` vanishes. -/
theorem IsExceptionalPair.extZero_right_left {X Y : QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptionalPair X Y) : ExtZero Y X := h.2.2.2

/-- Isomorphism invariance of `IsExceptionalPair`. -/
theorem IsExceptionalPair.of_iso {X X' Y Y' : QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptionalPair X Y) (eX : X ≅ X') (eY : Y ≅ Y') : IsExceptionalPair X' Y' := by
  refine ⟨h.1.of_iso eX, h.2.1.of_iso eY, fun f ↦ ?_, (extZero_congr eY eX).mp h.2.2.2⟩
  have h0 : eY.hom ≫ f ≫ eX.inv = 0 := h.2.2.1 _
  calc f = eY.inv ≫ (eY.hom ≫ f ≫ eX.inv) ≫ eX.hom := by simp
    _ = 0 := by rw [h0, zero_comp, comp_zero]

/-- Irreflexivity: no representation forms an exceptional pair with itself. -/
theorem not_isExceptionalPair_self (X : QuiverRep.{u, v, w, t} k Q) :
    ¬ IsExceptionalPair X X := fun h ↦
  h.1.not_isZero ((IsZero.iff_id_eq_zero X).mpr (h.2.2.1 (𝟙 X)))

/-- **Ringel's Dichotomy (1994, Lemma 1 / Crawley-Boevey 1993, Lemma 3)**: for any exceptional pair
`(X, Y)` over a quiver with finitely many vertices, at most one of `Hom(X, Y)` and `Ext¹(X, Y)` is
nonzero. -/
theorem IsExceptionalPair.hom_zero_or_extZero [Finite Q] {X Y : QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptionalPair X Y) :
    (∀ f : X ⟶ Y, f = 0) ∨ ExtZero X Y := by
  by_cases hhom : ∀ f : X ⟶ Y, f = 0
  · exact Or.inl hhom
  · right
    push Not at hhom
    obtain ⟨f, hf⟩ := hhom
    rcases mono_or_epi_of_extZero h.1.isFinDim h.2.1.isFinDim h.1.indecomposable
        h.2.1.indecomposable h.2.2.2 hf with hmono | hepi
    · exact h.2.1.extZero.of_mono_left f
    · exact h.1.extZero.of_epi_right f

/-- A finite sequence `X : Fin r → QuiverRep k Q` is an **exceptional sequence** if each `X i` is
exceptional and `Hom(X i, X j) = 0`, `Ext¹(X i, X j) = 0` for all `j < i`. -/
def IsExceptionalSeq {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) : Prop :=
  (∀ i : Fin r, IsExceptional (X i)) ∧
    ∀ i j : Fin r, j < i → (∀ f : X i ⟶ X j, f = 0) ∧ ExtZero (X i) (X j)

/-- Definitional unfolding of `TauCeti.QuiverRep.IsExceptionalSeq`. -/
theorem isExceptionalSeq_def {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) :
    IsExceptionalSeq X =
      ((∀ i : Fin r, IsExceptional (X i)) ∧
        ∀ i j : Fin r, j < i → (∀ f : X i ⟶ X j, f = 0) ∧ ExtZero (X i) (X j)) := (rfl)

/-- Equivalence unfolding `TauCeti.QuiverRep.IsExceptionalSeq`. -/
@[grind =] theorem isExceptionalSeq_iff {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) :
    IsExceptionalSeq X ↔
      (∀ i : Fin r, IsExceptional (X i)) ∧
        ∀ i j : Fin r, j < i → (∀ f : X i ⟶ X j, f = 0) ∧ ExtZero (X i) (X j) := Iff.rfl

/-- Each entry of an exceptional sequence is exceptional. -/
theorem IsExceptionalSeq.isExceptional {r : ℕ} {X : Fin r → QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptionalSeq X) (i : Fin r) : IsExceptional (X i) := h.1 i

/-- Backward morphisms `X i ⟶ X j` (`j < i`) in an exceptional sequence vanish. -/
theorem IsExceptionalSeq.hom_eq_zero {r : ℕ} {X : Fin r → QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptionalSeq X) {i j : Fin r} (hij : j < i) (f : X i ⟶ X j) : f = 0 :=
  (h.2 i j hij).1 f

/-- Backward extensions `Ext¹(X i, X j)` (`j < i`) in an exceptional sequence vanish. -/
theorem IsExceptionalSeq.extZero {r : ℕ} {X : Fin r → QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptionalSeq X) {i j : Fin r} (hij : j < i) : ExtZero (X i) (X j) :=
  (h.2 i j hij).2

/-- A two-term sequence `![X, Y]` is an exceptional sequence iff `(X, Y)` is an exceptional pair. -/
@[simp, grind =] theorem isExceptionalSeq_pair_iff (X Y : QuiverRep.{u, v, w, t} k Q) :
    IsExceptionalSeq ![X, Y] ↔ IsExceptionalPair X Y := by
  rw [isExceptionalSeq_iff, isExceptionalPair_iff]
  refine ⟨fun ⟨hd, ho⟩ ↦ ⟨hd 0, hd 1, (ho 1 0 (by decide)).1, (ho 1 0 (by decide)).2⟩,
    fun ⟨hX, hY, hhom, hext⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩⟩
  · interval_cases i <;> assumption
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = 1 := by change j < i at hij; omega
    exact ⟨hhom, hext⟩

/-- Any two ordered entries `j < i` of an exceptional sequence form an exceptional pair. -/
theorem IsExceptionalSeq.pair {r : ℕ} {X : Fin r → QuiverRep.{u, v, w, t} k Q}
    (h : IsExceptionalSeq X) {i j : Fin r} (hij : j < i) :
    IsExceptionalPair (X j) (X i) :=
  ⟨h.1 j, h.1 i, (h.2 i j hij).1, (h.2 i j hij).2⟩

end Exceptional

/-! ### 3. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Positive Non-Vacuity Witness**: the vertex simple representation `S_{tgt}` on the
nontrivial Kronecker quiver `Quiver.Kronecker (Fin 2)` over `ℚ` is exceptional. -/
theorem isExceptional_simpleRep_kronecker_tgt_rat :
    IsExceptional (simpleRep ℚ (Quiver.Kronecker (Fin 2)) .tgt) := by
  let S := simpleRep ℚ (Quiver.Kronecker (Fin 2)) .tgt
  have hfd : IsFinDim ℚ (Quiver.Kronecker (Fin 2)) S := isFinDim_iff.mpr fun v ↦ by
    cases v with
    | src =>
      have : IsZero (S.obj .src) := isZero_simpleRep_obj (by decide)
      let _ : Subsingleton (S.obj .src) := ModuleCat.subsingleton_of_isZero this
      infer_instance
    | tgt =>
      change FiniteDimensional ℚ ((simpleRep ℚ (Quiver.Kronecker (Fin 2)) .tgt).obj .tgt)
      rw [simpleRep_obj_self]
      exact inferInstanceAs (FiniteDimensional ℚ ℚ)
  have hind : Indecomposable S := indecomposable_of_simple S
  have hext : ExtZero S S := by
    rw [extZero_iff]
    intro c
    refine ⟨0, ?_⟩
    ext i j a x
    cases i <;> cases j
    · exact PEmpty.elim a
    · have hzero : IsZero (S.obj .src) := isZero_simpleRep_obj (by decide)
      let _ : Subsingleton (S.obj .src) := ModuleCat.subsingleton_of_isZero hzero
      have hx : x = 0 := Subsingleton.elim (α := S.obj .src) x 0
      simp [hx]
    · exact PEmpty.elim a
    · exact PEmpty.elim a
  exact ⟨hfd, hind, hext⟩

/-- **Negative Non-Vacuity Witness**: the self-biproduct of `S_{tgt}` on `Quiver.Kronecker (Fin 2)`
over `ℚ` is nonzero and pointwise finite-dimensional, yet is not exceptional. -/
theorem not_isExceptional_biprod_simpleRep_kronecker_tgt_rat :
    ¬ IsExceptional (simpleRep ℚ (Quiver.Kronecker (Fin 2)) .tgt ⊞
      simpleRep ℚ (Quiver.Kronecker (Fin 2)) .tgt) := fun h ↦
  (h.indecomposable.2 _ _ (Iso.refl _)).elim
    isExceptional_simpleRep_kronecker_tgt_rat.not_isZero
    isExceptional_simpleRep_kronecker_tgt_rat.not_isZero

end NonVacuityWitnesses

end TauCeti.QuiverRep
